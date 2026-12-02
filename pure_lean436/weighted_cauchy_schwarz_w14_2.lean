private theorem _sq_nonneg (x : Int) : 0 <= x * x := by
  rcases Int.le_total 0 x with h | h
  · exact Int.mul_nonneg h h
  · exact Int.mul_nonneg_of_nonpos_of_nonpos h h

theorem weighted_cauchy_schwarz_w14_2 (a b c d : Int) :
    (14 * a * c + 2 * b * d) * (14 * a * c + 2 * b * d) <=
    (14 * a * a + 2 * b * b) * (14 * c * c + 2 * d * d) := by
  have hsq : 0 <= 28 * ((a * d - b * c) * (a * d - b * c)) :=
    Int.mul_nonneg (by decide) (_sq_nonneg _)
  have hid : (14 * a * a + 2 * b * b) * (14 * c * c + 2 * d * d) -
      (14 * a * c + 2 * b * d) * (14 * a * c + 2 * b * d) =
      28 * ((a * d - b * c) * (a * d - b * c)) := by
    grind
  omega
