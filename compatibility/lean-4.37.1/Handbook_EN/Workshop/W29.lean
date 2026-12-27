module
public import Mathlib

@[expose] public section

namespace Handbook.Workshop.W29

-- BOOK: begin w29-solve
theorem shortOrders {G : Type*} [Group G]
    (h : ∀ x : G, x * x = 1) (x y : G) : x * y = y * x := by
  have self (z : G) : z⁻¹ = z := by
    calc
      z⁻¹ = z⁻¹ * (z * z) := by rw [h, mul_one]
      _ = z := by rw [← mul_assoc, inv_mul_cancel, one_mul]
  calc
    x * y = (x * y)⁻¹ := (self _).symm
    _ = y⁻¹ * x⁻¹ := mul_inv_rev _ _
    _ = y * x := by rw [self y, self x]
-- BOOK: end w29-solve

end Handbook.Workshop.W29
