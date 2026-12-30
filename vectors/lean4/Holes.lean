-- The toy repo's theorems, a split of `double_even` that leaves one step, and that step stated
-- on its own. Each `sorry` translates to a hole. With Lean 4.35.0:
--   lean -o Holes.olean Holes.lean
--   LEAN_PATH=.:<toolchain>/lib/lean leanexport Holes -- double double_two double_even four_even four_even' two_even double_even_split two_mul_step double_program split_hyp keep_hyp split_let keep_let two_steps keep_two_steps --export-mdata > holes.ndjson

def double (n : Nat) : Nat := n + n
theorem double_two : double 2 = 4 := rfl
theorem double_even (n : Nat) : double n % 2 = 0 := sorry
theorem four_even : 4 % 2 = 0 := double_two ▸ double_even 2
theorem four_even' : 4 % 2 = 0 := four_even
theorem two_even : 2 % 2 = 0 := rfl
theorem double_even_split (n : Nat) : double n % 2 = 0 :=
  have h : n + n = 2 * n := sorry
  show (n + n) % 2 = 0 from h ▸ Nat.mul_mod_right 2 n
theorem two_mul_step : ∀ n : Nat, n + n = 2 * n := fun n => (Nat.two_mul n).symm
-- A pure program and its evidence, with the evidence left as the same step as the split's.
theorem double_program : ∃ f : Nat → Nat, ∀ n, f n = 2 * n :=
  ⟨double, fun n => (sorry : n + n = 2 * n)⟩
-- A hypothesis the conclusion doesn't use is kept: the hole is `∀ p q : Prop, p → q → p`, which
-- `keep_hyp` states on its own. Without `hp` it would be `∀ p q : Prop, p`, which is false.
theorem split_hyp (p q : Prop) (hp : p) (hq : q) : p ∧ q := ⟨sorry, hq⟩
theorem keep_hyp : ∀ p q : Prop, p → q → p := fun _ _ hp _ => hp
-- A `let` is kept with its value: the hole is `keep_let`'s statement, not `∀ n m : Nat, m = n + 1`.
theorem split_let (n : Nat) : n + 1 = n + 1 := let m := n + 1; (sorry : m = n + 1)
theorem keep_let : ∀ n : Nat, let m := n + 1; m = n + 1 := fun _ => rfl
-- A `have` is a hypothesis, not a `let`: the second `sorry`'s hole is `keep_two_steps`'s
-- statement, without the first `sorry` as `hp`'s value. Lean's exporter marks a `have` only with
-- `--export-mdata`.
theorem two_steps (p q : Prop) (h : p ∧ q) : q ∧ p := by
  have hp : p := sorry
  have hq : q := sorry
  exact ⟨hq, hp⟩
theorem keep_two_steps : ∀ p q : Prop, p ∧ q → p → q := fun _ _ h _ => h.2
