module
/- English edition source: Handbook/C25_ODE/S03_Unique.lean. -/
public import Mathlib

@[expose] public section

open Set

namespace Handbook.C25

-- BOOK: begin unique-exist
-- The hypotheses of Picard--Lindelöf are bundled into a structure
#check @IsPicardLindelof

-- Existence: under those hypotheses a solution can be constructed
#check @IsPicardLindelof.exists_eq_forall_mem_Icc_hasDerivWithinAt
-- BOOK: end unique-exist

-- BOOK: begin unique-main
-- Uniqueness: if v is Lipschitz, two solutions with the same initial
-- value agree on the interval
example {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (v : ℝ → E → E) (K : NNReal) (f g : ℝ → E) (a b : ℝ)
    (hv : ∀ t, LipschitzWith K (v t))
    (hf : ContinuousOn f (Icc a b))
    (hf' : ∀ t ∈ Ico a b, HasDerivWithinAt f (v t (f t)) (Ici t) t)
    (hg : ContinuousOn g (Icc a b))
    (hg' : ∀ t ∈ Ico a b, HasDerivWithinAt g (v t (g t)) (Ici t) t)
    (ha : f a = g a) : EqOn f g (Icc a b) :=
  ODE_solution_unique hv hf hf' hg hg' ha
-- BOOK: end unique-main

-- BOOK: begin unique-gronwall
-- Apply the estimate to the difference of solutions.
#check @gronwallBound
#check @norm_le_gronwallBound_of_norm_deriv_right_le
-- BOOK: end unique-gronwall

-- BOOK: begin unique-dist
-- The estimate allows exponential growth of the initial error.
#check @dist_le_of_trajectories_ODE
-- BOOK: end unique-dist

-- BOOK: begin unique-branch
noncomputable def drift (x : ℝ) : ℝ := 2 * Real.sqrt |x|

theorem resting (t : ℝ) :
    HasDerivAt (fun _ : ℝ => (0 : ℝ)) (drift 0) t := by
  simpa [drift] using (hasDerivAt_const t (0 : ℝ))

theorem moving (t : ℝ) (ht : 0 ≤ t) :
    HasDerivAt (fun s : ℝ => s^2) (drift (t^2)) t := by
  simpa [drift, abs_of_nonneg (sq_nonneg t), Real.sqrt_sq ht]
    using (hasDerivAt_pow 2 t)
-- BOOK: end unique-branch

-- BOOK: begin unique-no-lipschitz
example (K : NNReal) : ¬ LipschitzWith K drift := by
  intro h
  have agree : EqOn (fun _ : ℝ => (0 : ℝ))
      (fun t : ℝ => t^2) (Icc 0 1) := by
    apply ODE_solution_unique (v := fun _ => drift) (K := K)
    · exact fun _ => h
    · exact continuousOn_const
    · exact fun t _ => (resting t).hasDerivWithinAt
    · fun_prop
    · exact fun t ht => (moving t ht.1).hasDerivWithinAt
    · norm_num
  have bad := agree (right_mem_Icc.mpr zero_le_one)
  norm_num at bad
-- BOOK: end unique-no-lipschitz

-- BOOK: begin spiral-sign
example (x y c : ℝ) :
    2*x * (-y + c*x*(x^2 + y^2)) +
    2*y * ( x + c*y*(x^2 + y^2)) =
    2*c * (x^2 + y^2)^2 := by ring
-- BOOK: end spiral-sign

end Handbook.C25
