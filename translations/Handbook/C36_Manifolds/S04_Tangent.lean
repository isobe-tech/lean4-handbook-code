/- Chapter 36: Manifolds
   36.4 Tangent spaces and differentiation on manifolds -/
import Mathlib

open Manifold

namespace Handbook.C36

-- BOOK: begin tangent-space
-- The tangent space: a vector space attached at each point
#check @TangentSpace
-- the tangent bundle: all the tangent spaces bundled into a manifold
#check @TangentBundle
-- BOOK: end tangent-space

-- BOOK: begin mfderiv
-- The manifold version of the Fréchet derivative from Chapter 24.
#check @mfderiv
-- With the standard real models it agrees with fderiv.
example (f : ℝ → ℝ) (x : ℝ) :
    mfderiv (modelWithCornersSelf ℝ ℝ) (modelWithCornersSelf ℝ ℝ)
      f x = fderiv ℝ f x := by
  rw [mfderiv_eq_fderiv]
-- BOOK: end mfderiv

-- BOOK: begin riemannian-basics
-- Riemannian metrics on tangent bundles and the associated length
-- and extended distance of paths.
#check @Bundle.ContMDiffRiemannianMetric
#check @Manifold.pathELength
#check @Manifold.riemannianEDist
-- BOOK: end riemannian-basics

end Handbook.C36
