module
/- English edition source: Handbook/C42_Meta/S02_Expr.lean. -/
public import Mathlib

@[expose] public section

namespace Handbook.C42

open Lean Meta

-- BOOK: begin expr-inspect
-- Build and display the internal representation (Expr) of a term
-- inside MetaM
#eval show MetaM Unit from do
  let e ← mkAppM ``Nat.add #[mkNatLit 1, mkNatLit 2]
  IO.println (← ppExpr e)  -- Output: Nat.add 1 2
-- BOOK: end expr-inspect

-- BOOK: begin expr-kind
-- An Expr is a tree; we inspect which constructor it is
#eval show MetaM Unit from do
  let e ← mkAppM ``Nat.succ #[mkNatLit 0]
  match e with
  | .app f a =>
      IO.println s!"app: f={← ppExpr f}, a={← ppExpr a}"
  | .const n _ => IO.println s!"const: {n}"
  | _ => IO.println "Others"
-- BOOK: end expr-kind

-- BOOK: begin expr-whnf
-- whnf reduces to weak head normal form, computing just enough
#eval show MetaM Unit from do
  let e ← mkAppM ``Nat.add #[mkNatLit 2, mkNatLit 3]
  IO.println (← ppExpr e)      -- Output: Nat.add 2 3
  let v ← whnf e
  IO.println (← ppExpr v)      -- Output: 5
-- BOOK: end expr-whnf

-- BOOK: begin defeq-state
#eval show MetaM Unit from do
  let a ← mkFreshExprMVar (mkConst ``Nat)
  let e ← mkAppM ``Nat.add #[a, mkNatLit 0]
  IO.println (e == a)
  IO.println (← isDefEq e a)
  IO.println (← isDefEq e (mkNatLit 7))
  IO.println (← ppExpr (← instantiateMVars a))
-- BOOK: end defeq-state

end Handbook.C42
