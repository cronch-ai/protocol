opaque secretA : Nat
opaque secretB : Nat
theorem a_is_b : secretA = secretB := sorry
theorem a_is_a : secretA = secretA := rfl

def one : Nat := 1
def uno : Nat := 1
theorem one_is_uno : one = uno := rfl
