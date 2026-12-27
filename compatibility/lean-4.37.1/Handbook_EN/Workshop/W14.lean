module
public import Mathlib

@[expose] public section

namespace Handbook.Workshop.W14

-- BOOK: begin w14-solve
theorem payable (n : ℕ) (hn : 18 ≤ n) :
    ∃ a b : ℕ, 4 * a + 7 * b = n := by
  let b := (3 * n) % 4
  refine ⟨(n - 7 * b) / 4, b, ?_⟩
  dsimp [b]
  omega

theorem lastGap : ¬ ∃ a b : ℕ, 4 * a + 7 * b = 17 := by
  rintro ⟨a, b, h⟩
  omega
-- BOOK: end w14-solve

end Handbook.Workshop.W14
