module
public import Mathlib

@[expose] public section

namespace Handbook.Workshop.W43

-- BOOK: begin w43-solve
def transfer (a b k : ℕ) := (a - k, b + k)

theorem preserved_iff (a b k : ℕ) :
    (transfer a b k).1 + (transfer a b k).2 = a + b ↔ k ≤ a := by
  unfold transfer
  dsimp
  omega

theorem safe_transfer (a b k : ℕ) (hk : k ≤ a) :
    (transfer a b k).1 + (transfer a b k).2 = a + b :=
  (preserved_iff a b k).mpr hk

example : transfer 2 5 3 = (0, 8) := by decide
#print axioms safe_transfer
-- BOOK: end w43-solve

theorem capped_transfer (a b k : ℕ) :
    (transfer a b (min a k)).1 + (transfer a b (min a k)).2 =
      a + b :=
  safe_transfer a b (min a k) (min_le_left a k)

end Handbook.Workshop.W43
