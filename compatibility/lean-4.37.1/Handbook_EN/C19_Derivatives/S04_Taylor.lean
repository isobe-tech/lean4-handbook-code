module
/- English edition source: Handbook/C19_Derivatives/S04_Taylor.lean. -/
public import Mathlib

@[expose] public section

namespace Handbook.C19

-- BOOK: begin taylor-lagrange
-- Taylor’s theorem (Lagrange remainder).
-- The c in the remainder is like the c in the MVT: its value is not
-- known
#check @taylor_mean_remainder_lagrange

-- Polynomial part, giving the approximation through degree n
#check @taylorWithinEval
-- BOOK: end taylor-lagrange

-- BOOK: begin lhopital
-- l’Hôpital’s rule replaces a 0/0 limit by the ratio of derivatives
#check @HasDerivAt.lhopital_zero_nhds
#check @HasDerivAt.lhopital_zero_nhdsNE

-- A separate form is provided for limits at infinity
#check @deriv.lhopital_zero_atTop
-- BOOK: end lhopital

-- BOOK: begin contdiff
-- Classes C^n and C^∞. A type-class argument expresses how often
-- differentiation is possible.
#check @ContDiff

-- Higher derivatives
#check @iteratedDeriv
-- BOOK: end contdiff

-- BOOK: begin diff-cont
-- Differentiability implies continuity; the converse fails (|x| is a
-- counterexample)
example (f : ℝ → ℝ) (x : ℝ) (h : DifferentiableAt ℝ f x) :
    ContinuousAt f x :=
  h.continuousAt
-- BOOK: end diff-cont

-- BOOK: begin lhopital-sine
open Filter Topology in
example : Tendsto (fun x : ℝ => Real.sin x / x)
    (𝓝[≠] 0) (𝓝 1) := by
  apply HasDerivAt.lhopital_zero_nhds
    (f := Real.sin) (f' := Real.cos)
    (g := fun x => x) (g' := fun _ => 1)
  · exact Eventually.of_forall Real.hasDerivAt_sin
  · exact Eventually.of_forall fun x => hasDerivAt_id' x
  · exact Eventually.of_forall fun _ => one_ne_zero
  · simpa using Real.continuous_sin.tendsto 0
  · exact tendsto_id
  · simpa using Real.continuous_cos.tendsto 0
-- BOOK: end lhopital-sine

end Handbook.C19
