module
/- English edition source: Handbook/C24_Multivar/S05_Extrema.lean. -/
public import Mathlib

@[expose] public section

namespace Handbook.C24

-- BOOK: begin extrema-min
-- The origin is a local minimum of f(x,y) = x² + y²
example : IsLocalMin (fun p : ℝ × ℝ => p.1 ^ 2 + p.2 ^ 2) 0 :=
  Filter.Eventually.of_forall fun p => by simp; positivity
-- BOOK: end extrema-min

-- BOOK: begin extrema-fermat
-- The total derivative vanishes at an interior extremum
#check @IsLocalMin.fderiv_eq_zero
#check @IsLocalMax.fderiv_eq_zero

-- The convenient form: given the existence of the total derivative,
-- it is 0
example (f : ℝ × ℝ → ℝ) (f' : ℝ × ℝ →L[ℝ] ℝ) (x : ℝ × ℝ)
    (hmax : IsLocalMax f x) (hf : HasFDerivAt f f' x) : f' = 0 :=
  hmax.hasFDerivAt_eq_zero hf
-- BOOK: end extrema-fermat

-- BOOK: begin extrema-hessian
-- The second total derivative; the Hessian is its matrix as a
-- bilinear map
#check @iteratedFDeriv

-- Symmetry: mixed partials may be taken in either order
-- (Schwarz's theorem)
#check @second_derivative_symmetric
-- BOOK: end extrema-hessian

-- BOOK: begin extrema-convex
-- For a convex function a local minimum is a global one
#check @ConvexOn

-- it is at most the value at every other point
example (f : ℝ × ℝ → ℝ) (a : ℝ × ℝ) (hmin : IsLocalMin f a)
    (hconv : ConvexOn ℝ Set.univ f) : ∀ x, f a ≤ f x :=
  IsMinOn.of_isLocalMin_of_convex_univ hmin hconv
-- BOOK: end extrema-convex

-- BOOK: begin extrema-lagrange
-- Constrained extrema: the method of Lagrange multipliers.
-- The two derivatives satisfy a nontrivial linear relation.
#check @IsLocalExtrOn.exists_multipliers_of_hasStrictFDerivAt_1d
-- BOOK: end extrema-lagrange

-- BOOK: begin singular-level
example : IsMinOn (fun x : ℝ => x) {x | x^2 = 0} 0 := by
  intro x hx
  have e : x = 0 := by simpa using hx
  exact le_of_eq e.symm

example : HasDerivAt (fun x : ℝ => x^2) 0 0 := by
  simpa using (hasDerivAt_pow 2 (0 : ℝ))

example : HasDerivAt (fun x : ℝ => x) 1 0 := hasDerivAt_id' 0

example : ¬ ∃ c : ℝ, 1 = c * 0 := by simp
-- BOOK: end singular-level

end Handbook.C24
