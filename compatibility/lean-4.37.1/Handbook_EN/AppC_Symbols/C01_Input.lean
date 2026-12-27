module
/- Check complete expressions after expanding editor abbreviations. -/
public import Mathlib

@[expose] public section

namespace Handbook.AppC

-- BOOK: begin c-lookalikes
#check (fun x : ℝ => ‖x‖)
#check (fun x : ℤ => |x|)
#check (fun a b : ℤ => a ∣ b)
#check (fun s t : Set ℕ => s ⊂ t)

example : ¬ (3 : ℤ) ∣ 7 := by norm_num
example : (2 : ℚ)⁻¹ = 1 / 2 := by norm_num
-- BOOK: end c-lookalikes

-- BOOK: begin c-context
open scoped Topology Uniformity Finset
open MeasureTheory

#check 𝓝 (0 : ℝ)
#check 𝓤 ℝ
#check (fun s : Finset ℕ => #s)
#check (fun x : ℝ => ⌊x⌋₊)
#check (fun x : ℝ => x⁺)
#check (∫ x in (0 : ℝ)..1, x ^ 2)
#check (fun 𝔭 : Ideal ℤ => 𝔭.IsPrime)
-- BOOK: end c-context

-- BOOK: begin c-opposite
open CategoryTheory
#check (fun C : Type => Cᵒᵖ)
-- BOOK: end c-opposite

end Handbook.AppC
