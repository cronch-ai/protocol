-- `sorry` marks a goal with no proof; `rfl` a proof. Only the CIDs matter here.
theorem lt_is_le : @LT.{0} = @LE.{0} := sorry
theorem lt_is_lt : @LT.{0} = @LT.{0} := rfl
theorem add_is_mul : @HAdd.{0,0,0} = @HMul.{0,0,0} := sorry
theorem two_lt_three : (2 : Nat) < 3 := sorry
theorem two_le_three : (2 : Nat) ≤ 3 := sorry

structure Point where
  x : Nat
  y : Nat
structure Pair where
  a : Nat
  b : Nat
theorem point_is_pair : Point = Pair := sorry
theorem point_comm (p : Point) : p.x + p.y = p.y + p.x := sorry
theorem pair_comm (p : Pair) : p.a + p.b = p.b + p.a := sorry
