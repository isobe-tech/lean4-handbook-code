-- Begin de Morgan example.
theorem not_or_to_not_and
    (P Q : Prop) :
    (¬ P ∨ ¬ Q) → ¬ (P ∧ Q) := by
  intro h hPQ
  rcases h with hP | hQ
  · exact hP hPQ.1
  · exact hQ hPQ.2
-- End de Morgan example.

-- Begin linear equation example.
example (x : Int) :
    3 * x + 5 = 11 ↔ x = 2 := by
  constructor
  · intro h
    omega
  · intro h
    omega
-- End linear equation example.
