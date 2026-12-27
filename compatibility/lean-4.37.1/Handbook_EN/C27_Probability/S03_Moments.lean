module
/- English edition source: Handbook/C27_Probability/S03_Moments.lean. -/
public import Mathlib

@[expose] public section

namespace Handbook.C27

open MeasureTheory ProbabilityTheory

-- BOOK: begin expect-def
-- The expected value is the integral itself: the Lebesgue integral
-- of Chapter 33 used as it stands
example {Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω) (X : Ω → ℝ) :
    μ[X] = ∫ ω, X ω ∂μ :=
  rfl
-- BOOK: end expect-def

-- BOOK: begin variance-def
-- The variance is the expected value of the square of the deviation
-- from the mean
example {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} {X : Ω → ℝ}
    (hX : AEMeasurable X μ) :
    Var[X; μ] = ∫ ω, (X ω - μ[X]) ^ 2 ∂μ :=
  variance_eq_integral hX

-- The variance is nonnegative (it is the integral of a square)
example {Ω : Type} [MeasurableSpace Ω] (X : Ω → ℝ) (μ : Measure Ω) :
    0 ≤ Var[X; μ] :=
  variance_nonneg X μ
-- BOOK: end variance-def

-- BOOK: begin variance-scale
-- Scaling by c multiplies the variance by c² (the standard
-- deviation by |c|)
#check @ProbabilityTheory.variance_const_mul

-- the computational formula Var[X] = E[X²] − E[X]²
#check @ProbabilityTheory.variance_eq_sub
-- BOOK: end variance-scale

-- BOOK: begin chebyshev
example {Ω : Type} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ]
    {X : Ω → ℝ} (hX : MemLp X 2 μ) {c : ℝ} (hc : 0 < c) :
    μ {ω | c ≤ |X ω - ∫ t, X t ∂μ|} ≤
      ENNReal.ofReal (variance X μ / c ^ 2) :=
  meas_ge_le_variance_div_sq hX hc
-- BOOK: end chebyshev

-- BOOK: begin strong-law
-- The theorem only needs pairwise independence.
#check @ProbabilityTheory.strong_law_ae
-- BOOK: end strong-law

-- BOOK: begin central-limit
open Filter in
example {Ω Ω' : Type} [MeasurableSpace Ω] [MeasurableSpace Ω']
    {P : Measure Ω} [IsProbabilityMeasure P]
    {Q : Measure Ω'} [IsProbabilityMeasure Q]
    {X : ℕ → Ω → ℝ} {Y : Ω' → ℝ}
    (hY : HasLaw Y (gaussianReal 0 Var[X 0; P].toNNReal) Q)
    (hX : MemLp (X 0) 2 P) (hi : iIndepFun X P)
    (hd : ∀ i, IdentDistrib (X i) (X 0) P P) :
    TendstoInDistribution
      (fun (n : ℕ) ω => (Real.sqrt n)⁻¹ *
        (∑ k ∈ Finset.range n, X k ω - n * P[X 0]))
      atTop Y (fun _ => P) Q :=
  tendstoInDistribution_inv_sqrt_mul_sum_sub hY hX hi hd
-- BOOK: end central-limit

end Handbook.C27
