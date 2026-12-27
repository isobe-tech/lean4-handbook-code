module
public import Mathlib

@[expose] public section

namespace Handbook.Workshop.W08

-- BOOK: begin w08-solve
def double (n : ℕ) := 2 * n
def down (n : ℕ) := n / 2
def up (n : ℕ) := (n + 1) / 2

theorem twoDecoders :
    Function.LeftInverse down double ∧
    Function.LeftInverse up double ∧ down ≠ up := by
  refine ⟨fun n => ?_, fun n => ?_, ?_⟩
  · unfold down double
    omega
  · unfold up double
    omega
  · intro h
    have bad := congrFun h 1
    norm_num [down, up] at bad
-- BOOK: end w08-solve

end Handbook.Workshop.W08
