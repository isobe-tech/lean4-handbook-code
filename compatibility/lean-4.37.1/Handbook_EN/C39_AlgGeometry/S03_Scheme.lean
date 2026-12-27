module
/- Chapter 39: Introduction to algebraic geometry
   39.4 Sheaves and schemes -/
public import Mathlib

@[expose] public section

namespace Handbook.C39

-- BOOK: begin sheaf
-- Open sets form a poset. A presheaf restricts along inclusions.
-- A sheaf also glues compatible local sections uniquely.
#check @TopologicalSpace.Opens
-- BOOK: end sheaf

-- BOOK: begin localization
-- Localization: the ring in which f is made invertible.
-- This is the ring the structure sheaf puts on D(f).
#check @Localization.Away
-- localizing ℤ at 2 gives ℤ[1/2], the rationals whose denominators
-- are powers of 2
example : CommRing (Localization.Away (2 : ℤ)) := by
  infer_instance
-- BOOK: end localization

-- BOOK: begin scheme
-- Inspect the type of schemes and the affine scheme functor.
#check @AlgebraicGeometry.Scheme
-- the Spec functor: an affine scheme out of a commutative ring
#check @AlgebraicGeometry.Spec
-- BOOK: end scheme

-- BOOK: begin restriction
example : ¬Function.Injective (fun f : Bool → ℤ => f false) := by
  intro hinj
  have h : (fun _ : Bool => (0 : ℤ)) =
      (fun b : Bool => if b then 1 else 0) := hinj rfl
  have e := congrFun h true
  norm_num at e
-- BOOK: end restriction

-- BOOK: begin point-group
noncomputable example {K : Type} [Field K] [DecidableEq K]
    (W : WeierstrassCurve.Affine K) : AddCommGroup W.Point :=
  inferInstance

example {K : Type} [Field K] [DecidableEq K]
    {W : WeierstrassCurve.Affine K} (P Q : W.Point) :
    (P + Q) - Q = P :=
  add_sub_cancel_right P Q
-- BOOK: end point-group

end Handbook.C39
