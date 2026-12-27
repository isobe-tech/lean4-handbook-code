module
public import Mathlib

@[expose] public section

namespace Handbook.Workshop.W01

-- BOOK: begin w01-solve
def benches (n : ℕ) : ℕ := (n + 2) / 3

theorem enough (n b : ℕ) :
    benches n ≤ b ↔ n ≤ 3 * b := by
  unfold benches
  omega

theorem seatsAll (n : ℕ) : n ≤ 3 * benches n :=
  (enough n (benches n)).mp le_rfl

theorem tooFew : ¬ (4 ≤ 3 * (4 / 3 : ℕ)) := by
  decide
-- BOOK: end w01-solve

end Handbook.Workshop.W01
