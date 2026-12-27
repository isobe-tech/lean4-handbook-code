module
/- English edition source: Handbook/C36_Manifolds/S01_Charts.lean. -/
public import Mathlib

@[expose] public section

namespace Handbook.C36

open Manifold
open scoped ContDiff

-- BOOK: begin charted-space
-- A charted space: locally homeomorphic to a model space
#check @ChartedSpace

-- ℝ is a charted space over itself (one chart, the identity)
example : ChartedSpace ℝ ℝ := by infer_instance

-- A chart is attached to each point; its values give a homeomorphism
-- with an open set
example (x : ℝ) : OpenPartialHomeomorph ℝ ℝ := chartAt ℝ x
-- BOOK: end charted-space

-- BOOK: begin chart-inverse
-- A chart is invertible because it is a homeomorphism;
-- composing two charts is a change of coordinates
example (x : ℝ) : OpenPartialHomeomorph ℝ ℝ := (chartAt ℝ x).symm

-- The circle S¹ is a charted space, but one chart does not cover it;
-- several are needed
noncomputable example :
    ChartedSpace (EuclideanSpace ℝ (Fin 1))
      (Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1) := by
  infer_instance
-- BOOK: end chart-inverse

-- BOOK: begin circle-overlap
example (x y : ℝ) (hc : x ^ 2 + y ^ 2 = 1)
    (hn : 1 - y ≠ 0) (hs : 1 + y ≠ 0) :
    x / (1 - y) * (x / (1 + y)) = 1 := by
  field_simp
  nlinarith

example (t : ℝ) (ht : t ≠ 0) :
    ContDiffAt ℝ ∞ (fun s : ℝ => s⁻¹) t :=
  contDiffAt_inv ℝ ht
-- BOOK: end circle-overlap

end Handbook.C36
