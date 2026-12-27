module
/- English edition source: Handbook/C26_Complex/S03_Series.lean. -/
public import Mathlib

@[expose] public section

namespace Handbook.C26

open Complex

-- BOOK: begin exp-decompose
-- Decompose e^z into real and imaginary parts: the real part gives
-- the magnitude, the imaginary part the rotation
#check @Complex.exp_eq_exp_re_mul_sin_add_cos

-- The modulus is decided by the real part alone: ‖e^z‖ = e^(Re z)
example (z : ℂ) : ‖exp z‖ = Real.exp z.re :=
  Complex.norm_exp z
-- BOOK: end exp-decompose

-- BOOK: begin exp-nonzero
-- e^z is never 0 (as for the real exponential)
example (z : ℂ) : exp z ≠ 0 :=
  Complex.exp_ne_zero z

-- Unlike the real exponential it is not injective: it has period 2πi
example : Function.Periodic exp (2 * Real.pi * I) :=
  Complex.exp_periodic
-- BOOK: end exp-nonzero

-- BOOK: begin log-branch
-- Principal values use arguments in (−π, π].
#check @Complex.log
#check @Complex.arg_mem_Ioc

-- Exponentiating the principal value recovers z for z ≠ 0.
example (z : ℂ) (hz : z ≠ 0) : exp (log z) = z :=
  Complex.exp_log hz
-- BOOK: end log-branch

-- BOOK: begin log-product
example : log ((-1 : ℂ) * (-1)) ≠ log (-1) + log (-1) := by
  intro h
  have hi := congrArg Complex.im h
  simp [Complex.log_neg_one] at hi
  linarith [Real.pi_pos]
-- BOOK: end log-product

end Handbook.C26
