import Lean
open Lean Meta

/-! `lean tools/lean4/Fields.lean` prints what each field of an exported declaration holds, as Lean's own structures type it.
A number in an export is a count if its field is a `Nat`, and otherwise a position in one of the
export's tables: of names (`Name`), levels (`Level`) or expressions (`Expr`). It is Appendix A of
spec/languages/lean4-facts.md for its release, which check_release.py compares it with. -/

/-- An export's kinds of record, and the structures whose fields they have. -/
def records : List (String × List Name) := [
  ("axiom", [``ConstantVal, ``AxiomVal]),
  ("def", [``ConstantVal, ``DefinitionVal]),
  ("opaque", [``ConstantVal, ``OpaqueVal]),
  ("quot", [``ConstantVal, ``QuotVal]),
  ("types", [``ConstantVal, ``InductiveVal]),
  ("ctors", [``ConstantVal, ``ConstructorVal]),
  ("recs", [``ConstantVal, ``RecursorVal])]

/-- `Nat`, `Name`, `Level`, `Expr` or `Bool`, or that of the elements of a list, an array or an option. -/
partial def kind (type : Expr) : String :=
  match type.getAppFn.constName?, type.getAppArgs with
  | some n, #[a] => if n ∈ [``List, ``Array, ``Option] then kind a else "Other"
  | some n, _ => if n ∈ [``Nat, ``Name, ``Level, ``Expr, ``Bool, ``String] then n.getString! else "Other"
  | none, _ => "Other"

run_meta
  let env ← getEnv
  for (record, structures) in records do
    for s in structures do
      for f in getStructureFields env s do
        let some p := getProjFnForField? env s f | continue
        if f == `toConstantVal then continue
        let k ← forallTelescope (← getConstInfo p).type fun _ b => return kind b
        IO.println s!"{record}.{f} {k}"
