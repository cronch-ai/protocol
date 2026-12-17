/-
The root `WellFounded.fixF` changed between Lean 4.35.0 and 4.37.0. 4.35.0's term, carried into
4.37.0 as an ordinary definition, is `fixF_A` below (copied from 4.35.0's environment). One bridge
says the two agree; every definition by well-founded recursion that differs only there then agrees
by rewriting.
-/
universe u v

/-- 4.35.0's `WellFounded.fixF`, as 4.35.0 declares it. -/
def fixF_A {α : Sort u} {r : α → α → Prop} {C : α → Sort v}
    (F : ∀ x, (∀ y, r y x → C y) → C x) (x : α) (a : Acc r x) : C x :=
  Acc.rec (motive := fun x _ => C x) (fun x₁ _ ih => F x₁ ih) a

/-- The bridge: one goal, proved once. -/
theorem fixF_bridge : @fixF_A.{u, v} = @WellFounded.fixF.{u, v} := by
  funext α r C F x a
  induction a with
  | intro x h ih => rw [WellFounded.fixF_eq]; exact congrArg (F x) (funext fun y => funext fun p => ih y p)

/-- 4.35.0's `WellFounded.fix`, which `fixF` changed under: same term, old `fixF`. -/
def fix_A {α : Sort u} {C : α → Sort v} {r : α → α → Prop} (hwf : WellFounded r)
    (F : ∀ x, (∀ y, r y x → C y) → C x) (x : α) : C x :=
  fixF_A F x (hwf.apply x)

/-- Agreement one level up is rewriting, no search. -/
theorem fix_bridge : @fix_A.{u, v} = @WellFounded.fix.{u, v} := by
  funext α C r hwf F x; unfold fix_A WellFounded.fix; rw [fixF_bridge]

/-- A statement carried from 4.35.0 mentions `fix_A`; the same statement in 4.37.0 mentions `fix`.
The carried proof closes the first; the bridge turns it into the second. -/
example (P : ((Nat → Nat) → Prop)) (F : ∀ x : Nat, (∀ y, y < x → Nat) → Nat)
    (carried : P (fix_A (C := fun _ => Nat) Nat.lt_wfRel.wf F)) :
    P (WellFounded.fix (C := fun _ => Nat) Nat.lt_wfRel.wf F) := by
  rw [← fix_bridge]; exact carried
