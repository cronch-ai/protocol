-- The theorems whose exports the lean4 vectors translate and compose. With Lean 4.35.0:
--   lean -o Tests.olean Tests.lean
--   LEAN_PATH=.:<toolchain>/lib/lean leanexport Tests -- p1 p3 p4 p6 p7 p8 p9 t id_not id_arrow id_ne id_gt id_lt id_ge id_le id_n id_m id_u id_v > tests.ndjson
--   LEAN_PATH=.:<toolchain>/lib/lean leanexport Tests -- Nat Nat.zero Nat.succ Nat.add Nat.sub Nat.mul Nat.pow Nat.gcd Nat.div Nat.mod Nat.beq Nat.ble Nat.land Nat.lor Nat.xor Nat.shiftLeft Nat.shiftRight String String.ofList Char Char.ofNat List List.nil List.cons Bool Bool.true eagerReduce Eq Quot Quot.mk Quot.lift Quot.ind outParam semiOutParam optParam autoParam propext Quot.sound Classical.choice Not Ne GT.gt LT.lt GE.ge LE.le False > builtins.ndjson

theorem p1 : 2^10 = 1024 := by decide
theorem p3 : List.length [1,2,3] = 3 := rfl
theorem p4 (a : Nat) : Quot.mk (fun _ _ : Nat => True) a = Quot.mk (fun _ _ : Nat => True) a := rfl
theorem p6 : #[1,2].size = 2 := rfl
theorem p7 (p q : Prop) (hp : p) (hq : q) : p ∧ q := ⟨hp, hq⟩
theorem p8 : ∀ n : Nat, n + 0 = n := fun _ => rfl
theorem p9 : (fun x : Nat => x) = id := rfl
theorem t (a b : Nat) : a + b = b + a := Nat.add_comm a b

-- Pairs of statements that share an identity.
theorem id_not : ¬ (1 = 2) := by decide
theorem id_arrow : (1 = 2) → False := by decide
theorem id_ne : (1 : Nat) ≠ 2 := by decide
theorem id_gt : (3 : Nat) > 2 := by decide
theorem id_lt : (2 : Nat) < 3 := by decide
theorem id_ge : (3 : Nat) ≥ 2 := by decide
theorem id_le : (2 : Nat) ≤ 3 := by decide
theorem id_n (n : Nat) : n = n := rfl
theorem id_m (m : Nat) : m = m := rfl
theorem id_u.{u} (α : Sort u) (a : α) : a = a := rfl
theorem id_v.{v} (β : Sort v) (b : β) : b = b := rfl
