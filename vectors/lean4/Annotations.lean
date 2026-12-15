-- Blocks whose recursors Lean's kernel derives with `optParam`, `autoParam`, `outParam` and
-- `semiOutParam` stripped from the types of the variables it binds. `Flat` has the reference of
-- `optParam`, so composition names it `optParam`, and must write the recursors that Lean's kernel
-- derives under that name. With Lean 4.35.0:
--   lean -o Annotations.olean Annotations.lean
--   LEAN_PATH=.:<toolchain>/lib/lean leanexport Annotations -- flat_rel flat_tree opt_fields nested > annotations.ndjson

universe u
def Flat {α : Sort u} (b : α) := α
-- Lean.Order.FlatOrder.rel, by another name.
inductive Flat.rel {α : Sort u} {b : α} : (x y : Flat b) → Prop where
  | bot {x : Flat b} : rel b x
  | refl {x : Flat b} : rel x x
-- An index, a recursive field under a binder, and a field whose own binder keeps its annotation.
inductive Tree {α : Type u} (b : α) : Flat b → Type u where
  | leaf (x : Flat b) : Tree b x
  | node {x : Flat b} (f : Flat b → Tree b x) (g : (y : Flat b) → optParam (Flat b) y → Nat) : Tree b x
-- Annotations that Lean wrote itself: a parameter and default values.
structure Opt (α : outParam (Type u)) where
  x : Nat := 3
  y : Flat (3 : Nat) := (4 : Nat)
-- A nested occurrence, whose `Flat` is not the type of a bound variable.
inductive Nested (b : Nat) where
  | mk (xs : List (Flat b)) (ys : List (Nested b)) : Nested b
theorem flat_rel : @Flat.rel.rec = @Flat.rel.rec := rfl
theorem flat_tree : @Tree.rec = @Tree.rec := rfl
theorem opt_fields : @Opt.rec = @Opt.rec := rfl
theorem nested : @Nested.rec_1 = @Nested.rec_1 := rfl
