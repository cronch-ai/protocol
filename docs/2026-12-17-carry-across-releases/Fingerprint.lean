/-
For every theorem in the imported modules: which of the changed built-ins its statement's closure
uses, which its proof's closure uses, and a content fingerprint of its statement that ignores
Lean names (as Cronch objects do), so two releases can be compared.
One row per constant: name, module, whether it is a theorem, the changed
built-ins its statement reaches (a bit mask over `changed`), the same for statement and proof,
the fingerprint, and its direct dependencies.
Usage: lean --run Fingerprint.lean <out.tsv> <Module> ...  (`lake env` first for Mathlib)
-/
import Lean
open Lean

def changed : Array Name := #[``Nat.gcd, ``Nat.land, ``Nat.lor, ``Nat.xor, ``String, ``String.ofList,
  `String.ofByteArray, ``String.rec, ``autoParam]

structure S where
  smask : Std.HashMap Name UInt32 := {}   -- statement closure (theorems followed by type only)
  pmask : Std.HashMap Name UInt32 := {}   -- full closure (theorems followed by proof too)
  fp    : Std.HashMap Name UInt64 := {}
  busy  : NameSet := {}

abbrev M := ReaderT Environment (StateRefT S IO)

def bit (n : Name) : UInt32 := match changed.findIdx? (· == n) with
  | some i => (1 : UInt32) <<< i.toUInt32 | none => 0

def strBit : UInt32 := bit ``String.ofList

def exprMask (e : Expr) (f : Name → M UInt32) : M UInt32 := do
  let mut m := 0
  for c in e.getUsedConstants do m := m ||| (← f c)
  if (e.find? fun x => x matches .lit (.strVal _)).isSome then m := m ||| strBit
  return m

/-- Constructor types as the translator writes them: annotations stripped. -/
partial def strip (e : Expr) : Expr := e.replace fun x =>
  match x.getAppFn, x.getAppNumArgs with
  | .const ``autoParam _, 2 | .const ``optParam _, 2 => some (strip x.appFn!.appArg!)
  | .const ``outParam _, 1 | .const ``semiOutParam _, 1 => some (strip x.appArg!)
  | _, _ => none

/-- The constants whose content a constant's own object holds or links. -/
def deps (ci : ConstantInfo) (env : Environment) (proofs : Bool) : Array Expr :=
  match ci with
  | .thmInfo v => if proofs then #[v.type, v.value] else #[v.type]
  | .defnInfo v => #[v.type, v.value]
  | .opaqueInfo v => #[v.type, v.value]
  | .inductInfo v => v.all.toArray.flatMap fun t => match env.find? t with
      | some (.inductInfo w) => #[w.type] ++ w.ctors.toArray.filterMap fun c => (env.find? c).map (strip ·.type)
      | _ => #[]
  | .ctorInfo v => #[strip v.type, .const v.induct []]
  | .recInfo v => #[strip v.type] ++ v.rules.toArray.map (·.rhs) ++ v.all.toArray.map (.const · [])
  | ci => #[ci.type]

partial def mask (proofs : Bool) (n : Name) : M UInt32 := do
  let s ← get
  if let some m := (if proofs then s.pmask else s.smask)[n]? then return m
  if s.busy.contains n then return bit n
  let env ← read
  let some ci := env.find? n | return 0
  modify fun s => { s with busy := s.busy.insert n }
  let mut m := bit n
  for e in deps ci env proofs do m := m ||| (← exprMask e (mask proofs))
  modify fun s => { s with busy := s.busy.erase n }
  if proofs then modify fun s => { s with pmask := s.pmask.insert n m }
  else modify fun s => { s with smask := s.smask.insert n m }
  return m

def h (x : UInt64) (s : String) : UInt64 := mixHash x (hash s)

partial def lvlFp (ps : List Name) : Level → UInt64
  | .zero => 1 | .succ l => mixHash 2 (lvlFp ps l)
  | .max a b => mixHash 3 (mixHash (lvlFp ps a) (lvlFp ps b))
  | .imax a b => mixHash 4 (mixHash (lvlFp ps a) (lvlFp ps b))
  | .param p => mixHash 5 (ps.idxOf p).toUInt64 | .mvar _ => 6

mutual
partial def exprFp (ps : List Name) (e : Expr) : StateT (Std.HashMap UInt64 UInt64) M UInt64 := do
  -- Expr.hash is structural (names included), a cheap cache key for shared subterms
  let k := mixHash (hash e) (hash e.approxDepth)
  if let some v := (← get)[k]? then return v
  let v ← match e with
    | .bvar i => pure (mixHash 10 i.toUInt64)
    | .sort l => pure (mixHash 11 (lvlFp ps l))
    | .const c us => do pure (mixHash 12 (us.foldl (fun a u => mixHash a (lvlFp ps u)) (← constFp c)))
    | .app f a => do pure (mixHash 13 (mixHash (← exprFp ps f) (← exprFp ps a)))
    | .lam _ t b _ => do pure (mixHash 14 (mixHash (← exprFp ps t) (← exprFp ps b)))
    | .forallE _ t b _ => do pure (mixHash 15 (mixHash (← exprFp ps t) (← exprFp ps b)))
    | .letE _ t v b _ => do pure (mixHash 16 (mixHash (← exprFp ps t) (mixHash (← exprFp ps v) (← exprFp ps b))))
    | .lit (.natVal n) => pure (h 17 (toString n))
    | .lit (.strVal s) => do pure (mixHash (h 18 s) (← constFp ``String.ofList))
    | .proj t i x => do pure (mixHash 19 (mixHash (← constFp t) (mixHash i.toUInt64 (← exprFp ps x))))
    | .mdata _ x => exprFp ps x
    | _ => pure 20
  modify (·.insert k v)
  return v

/-- A constant by content, not by name (built-ins too: their objects are content-addressed). A
theorem is cited by its statement. An inductive's member is (block, position). -/
partial def constFp (n : Name) : M UInt64 := do
  if let some v := (← get).fp[n]? then return v
  if (← get).busy.contains n then return h 99 n.toString  -- self reference in a block
  let env ← read
  let some ci := env.find? n | return h 98 n.toString
  modify fun s => { s with busy := s.busy.insert n }
  let ps := ci.levelParams
  let ex (e : Expr) : M UInt64 := (exprFp ps e).run' {}
  let blockFp (all : List Name) : M UInt64 := do
    -- self references inside the block hash by position
    let mut acc : UInt64 := 30
    for t in all do
      modify fun s => { s with fp := s.fp.insert t (mixHash 31 (all.idxOf t).toUInt64) }
    for t in all do
      if let some (.inductInfo w) := env.find? t then
        acc := mixHash acc (← ex (strip w.type))
        for c in w.ctors do
          if let some cc := env.find? c then acc := mixHash acc (← ex (strip cc.type))
    for t in all do modify fun s => { s with fp := s.fp.erase t }
    return acc
  let v ← match ci with
    | .thmInfo v => do pure (mixHash 40 (← ex v.type))
    | .axiomInfo v => do pure (mixHash 41 (← ex v.type))
    | .defnInfo v => do
        let hint := match v.hints with | .opaque => 0 | .abbrev => 1 | .regular k => 2 + k.toUInt64
        pure (mixHash 42 (mixHash hint (mixHash (← ex v.type) (← ex v.value))))
    | .opaqueInfo v => do pure (mixHash 43 (mixHash (← ex v.type) (← ex v.value)))
    | .inductInfo v => do pure (mixHash 44 (mixHash (← blockFp v.all) (v.all.idxOf n).toUInt64))
    | .ctorInfo v => do pure (mixHash 45 (mixHash (← constFp v.induct) v.cidx.toUInt64))
    | .recInfo v => do pure (mixHash 46 (mixHash (← constFp v.all.head!) (h 0 (toString n.components.getLast!))))
    | .quotInfo _ => pure (h 47 n.toString)
  modify fun s => { s with busy := s.busy.erase n, fp := s.fp.insert n v }
  return v
end

def main (args : List String) : IO Unit := do
  let out :: mods := args | throw (IO.userError "usage")
  initSearchPath (← findSysroot)
  let env ← importModules (mods.toArray.map fun m => { module := m.toName }) {} (loadExts := false)
  let h ← IO.FS.Handle.mk out .write
  let act : M Unit := do
    for (n, ci) in env.constants.toList do
      if ci.isUnsafe then continue
      let some mod := env.getModuleIdxFor? n | continue
      let s ← mask false n
      let p ← mask true n
      let f ← constFp n
      let ds := (deps ci env false).foldl (fun acc e => acc ++ e.getUsedConstants) #[]
      h.putStrLn s!"{n}\t{env.header.moduleNames[mod.toNat]!}\t{ci matches .thmInfo _}\t{s}\t{p}\t{f}\t{",".intercalate (ds.toList.eraseDups.map toString)}"
  act.run env |>.run' {}
