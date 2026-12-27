module
/- English edition source: Handbook/C26_Complex/S02_Holo.lean. -/
public import Mathlib

@[expose] public section

namespace Handbook.C26

-- BOOK: begin holo-example
-- A polynomial is holomorphic on the whole plane (an entire function)
example : Differentiable ℂ (fun z : ℂ => z ^ 2 + 2 * z + 1) := by
  fun_prop

-- Holomorphy is differentiability over ℂ; the point is that the
-- scalar field ℂ is specified
#check @DifferentiableAt
-- BOOK: end holo-example

-- BOOK: begin holo-real
-- The same map, now viewed over ℝ.
example {f : ℂ → ℂ} {z : ℂ} (h : DifferentiableAt ℂ f z) :
    DifferentiableAt ℝ f z :=
  h.real_of_complex

-- A different operation: restrict to ℝ and take real parts.
example {f : ℂ → ℂ} {x : ℝ} {c : ℂ} (h : HasDerivAt f c (x : ℂ)) :
    HasDerivAt (fun t : ℝ => (f t).re) c.re x :=
  h.real_of_complex

#check @Complex.conjCLE
-- BOOK: end holo-real

-- BOOK: begin holo-rigid
-- Rigidity: differentiable once means the derivative is holomorphic
-- too, unlike C¹ to C² for real functions
example (f : ℂ → ℂ) (h : Differentiable ℂ f) :
    Differentiable ℂ (deriv f) :=
  h.deriv
-- BOOK: end holo-rigid

end Handbook.C26
