-- Types, constructors and opaques that differ only in their names. `LT` and `LE`, `Point` and
-- `Pair`, `secretA` and `secretB` are different constants to Lean's kernel, so the proof of each
-- `_is_` theorem by `rfl` proves only its own goal. `one` and `uno` are definitions, which the
-- kernel unfolds, so they are one object. With Lean 4.35.0:
--   lean -o Names.olean Names.lean
--   LEAN_PATH=.:<toolchain>/lib/lean leanexport Names -- lt_is_le lt_is_lt point_comm pair_comm a_is_b a_is_a one_is_uno > names.ndjson

theorem lt_is_le : @LT.{0} = @LE.{0} := sorry
theorem lt_is_lt : @LT.{0} = @LT.{0} := rfl

structure Point where
  x : Nat
  y : Nat
structure Pair where
  a : Nat
  b : Nat
theorem point_comm (p : Point) : p.x + p.y = p.y + p.x := Nat.add_comm _ _
theorem pair_comm (p : Pair) : p.a + p.b = p.b + p.a := Nat.add_comm _ _

opaque secretA : Nat
opaque secretB : Nat
theorem a_is_b : secretA = secretB := sorry
theorem a_is_a : secretA = secretA := rfl

def one : Nat := 1
def uno : Nat := 1
theorem one_is_uno : one = uno := rfl
