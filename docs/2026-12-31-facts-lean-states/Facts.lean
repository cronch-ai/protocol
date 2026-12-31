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
