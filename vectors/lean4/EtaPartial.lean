-- A theorem that Lean 4.37.0-rc1's kernel accepts and 4.35.0's rejects: 4.37 adds eta for a
-- structure constructor that is only partly applied. `lean4@2`'s vectors compose it. With Lean
-- 4.37.0-rc1:
--   lean -o EtaPartial.olean EtaPartial.lean
--   LEAN_PATH=.:<toolchain>/lib/lean leanexport EtaPartial -- eta_partial > eta-partial.ndjson
-- builtins-2.ndjson is Tests.lean's built-in export (its header), made with 4.37.0-rc1.

structure P (α : Type) where

theorem eta_partial (g : (α : Type) → P α) : g = @P.mk := rfl
