private theorem _sq_nonneg (x : Int) : 0 <= x * x := by
  rcases Int.le_total 0 x with h | h
  · exact Int.mul_nonneg h h
  · exact Int.mul_nonneg_of_nonpos_of_nonpos h h

theorem weighted_cauchy_schwarz_w2_15 (a b c d : Int) :
    (2 * a * c + 15 * b * d) * (2 * a * c + 15 * b * d) <=
    (2 * a * a + 15 * b * b) * (2 * c * c + 15 * d * d) := by
  have hsq : 0 <= 30 * ((a * d - b * c) * (a * d - b * c)) :=
    Int.mul_nonneg (by decide) (_sq_nonneg _)
  have hid : (2 * a * a + 15 * b * b) * (2 * c * c + 15 * d * d) -
      (2 * a * c + 15 * b * d) * (2 * a * c + 15 * b * d) =
      30 * ((a * d - b * c) * (a * d - b * c)) := by
    grind
  omega
