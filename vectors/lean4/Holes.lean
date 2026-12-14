-- The toy repo's theorems, a split of `double_even` that leaves one step, and that step stated
-- on its own. Each `sorry` translates to a hole. With Lean 4.35.0:
--   lean -o Holes.olean Holes.lean
--   LEAN_PATH=.:<toolchain>/lib/lean leanexport Holes -- double double_two double_even four_even four_even' two_even double_even_split two_mul_step double_program > holes.ndjson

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
