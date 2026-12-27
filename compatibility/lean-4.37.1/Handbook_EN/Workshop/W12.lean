module
public import Mathlib

@[expose] public section

namespace Handbook.Workshop.W12

-- BOOK: begin w12-solve
theorem preserved (u : ℕ → ℕ)
    (step : ∀ n, u (n + 2) = u n + u (n + 1)) (n : ℕ) :
    Nat.gcd (u n) (u (n + 1)) = Nat.gcd (u 0) (u 1) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change Nat.gcd (u (n + 1)) (u (n + 2)) = _
    rw [step, Nat.gcd_add_self_right, Nat.gcd_comm]
    exact ih

theorem adjacent (n : ℕ) :
    Nat.gcd (Nat.fib n) (Nat.fib (n + 1)) = 1 := by
  rw [preserved Nat.fib @Nat.fib_add_two]
  decide
-- BOOK: end w12-solve

end Handbook.Workshop.W12
