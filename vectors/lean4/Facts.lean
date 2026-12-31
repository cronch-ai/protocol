/-
Declarations of Lean 4.38, whose kernel is told facts of a type and knows a string's bytes
(spec/languages/lean4-facts.md). With 4.38.0-rc2, `builtins-3.ndjson` is the export of the names
that `lean4BuiltinNames("3.2.0")` gives, from an empty module, and:

lean -o Facts.olean Facts.lean
LEAN_PATH=. leanexport Facts -- P.triv below_self eta uses bytes literal > facts.ndjson
-/

/-- Lean generates `P.below` for the recursion in `P.triv`, and sets its facts by hand. -/
inductive P : Prop where
  | z : P
  | s : P → P

theorem P.triv : P → True
  | .z => trivial
  | .s h => P.triv h
termination_by structural h => h

theorem below_self (h : P) (b : P.below (motive := fun _ => True) h) : P.below (motive := fun _ => True) h := b

theorem eta (p : Nat × Nat) : p = ⟨p.1, p.2⟩ := rfl

/-! One declaration of each other kind, and a theorem that uses them all. -/
def two : Nat := 2
opaque hidden : Nat
axiom given : Nat

theorem uses : (two, hidden, given, Quot.mk (fun _ _ : Nat => True) 0) =
    (two, hidden, given, Quot.mk (fun _ _ : Nat => True) 0) := rfl

/-! The kernel finds a string's bytes by the names of `ByteArray` and `UInt8.ofNat`. -/
theorem bytes : "ab".toByteArray.size = 2 := by decide

/-- Its proof has a byte array literal. -/
theorem literal : "abc".toUTF8.size = 3 := by simp
