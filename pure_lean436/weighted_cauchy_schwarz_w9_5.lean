private theorem _sq_nonneg (x : Int) : 0 <= x * x := by
  rcases Int.le_total 0 x with h | h
  · exact Int.mul_nonneg h h
  · exact Int.mul_nonneg_of_nonpos_of_nonpos h h

theorem weighted_cauchy_schwarz_w9_5 (a b c d : Int) :
    (9 * a * c + 5 * b * d) * (9 * a * c + 5 * b * d) <=
    (9 * a * a + 5 * b * b) * (9 * c * c + 5 * d * d) := by
  have hsq : 0 <= 45 * ((a * d - b * c) * (a * d - b * c)) :=
    Int.mul_nonneg (by decide) (_sq_nonneg _)
  have hid : (9 * a * a + 5 * b * b) * (9 * c * c + 5 * d * d) -
      (9 * a * c + 5 * b * d) * (9 * a * c + 5 * b * d) =
      45 * ((a * d - b * c) * (a * d - b * c)) := by
    grind
  omega
