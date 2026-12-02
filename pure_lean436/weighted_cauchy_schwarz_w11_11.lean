private theorem _sq_nonneg (x : Int) : 0 <= x * x := by
  rcases Int.le_total 0 x with h | h
  · exact Int.mul_nonneg h h
  · exact Int.mul_nonneg_of_nonpos_of_nonpos h h

theorem weighted_cauchy_schwarz_w11_11 (a b c d : Int) :
    (11 * a * c + 11 * b * d) * (11 * a * c + 11 * b * d) <=
    (11 * a * a + 11 * b * b) * (11 * c * c + 11 * d * d) := by
  have hsq : 0 <= 121 * ((a * d - b * c) * (a * d - b * c)) :=
    Int.mul_nonneg (by decide) (_sq_nonneg _)
  have hid : (11 * a * a + 11 * b * b) * (11 * c * c + 11 * d * d) -
      (11 * a * c + 11 * b * d) * (11 * a * c + 11 * b * d) =
      121 * ((a * d - b * c) * (a * d - b * c)) := by
    grind
  omega
