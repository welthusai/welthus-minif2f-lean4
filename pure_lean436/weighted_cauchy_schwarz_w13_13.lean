private theorem _sq_nonneg (x : Int) : 0 <= x * x := by
  rcases Int.le_total 0 x with h | h
  · exact Int.mul_nonneg h h
  · exact Int.mul_nonneg_of_nonpos_of_nonpos h h

theorem weighted_cauchy_schwarz_w13_13 (a b c d : Int) :
    (13 * a * c + 13 * b * d) * (13 * a * c + 13 * b * d) <=
    (13 * a * a + 13 * b * b) * (13 * c * c + 13 * d * d) := by
  have hsq : 0 <= 169 * ((a * d - b * c) * (a * d - b * c)) :=
    Int.mul_nonneg (by decide) (_sq_nonneg _)
  have hid : (13 * a * a + 13 * b * b) * (13 * c * c + 13 * d * d) -
      (13 * a * c + 13 * b * d) * (13 * a * c + 13 * b * d) =
      169 * ((a * d - b * c) * (a * d - b * c)) := by
    grind
  omega
