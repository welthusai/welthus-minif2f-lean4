private theorem _sq_nonneg (x : Int) : 0 <= x * x := by
  rcases Int.le_total 0 x with h | h
  · exact Int.mul_nonneg h h
  · exact Int.mul_nonneg_of_nonpos_of_nonpos h h

theorem weighted_cauchy_schwarz_w15_9 (a b c d : Int) :
    (15 * a * c + 9 * b * d) * (15 * a * c + 9 * b * d) <=
    (15 * a * a + 9 * b * b) * (15 * c * c + 9 * d * d) := by
  have hsq : 0 <= 135 * ((a * d - b * c) * (a * d - b * c)) :=
    Int.mul_nonneg (by decide) (_sq_nonneg _)
  have hid : (15 * a * a + 9 * b * b) * (15 * c * c + 9 * d * d) -
      (15 * a * c + 9 * b * d) * (15 * a * c + 9 * b * d) =
      135 * ((a * d - b * c) * (a * d - b * c)) := by
    grind
  omega
