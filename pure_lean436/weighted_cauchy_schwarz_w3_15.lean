private theorem _sq_nonneg (x : Int) : 0 <= x * x := by
  rcases Int.le_total 0 x with h | h
  · exact Int.mul_nonneg h h
  · exact Int.mul_nonneg_of_nonpos_of_nonpos h h

theorem weighted_cauchy_schwarz_w3_15 (a b c d : Int) :
    (3 * a * c + 15 * b * d) * (3 * a * c + 15 * b * d) <=
    (3 * a * a + 15 * b * b) * (3 * c * c + 15 * d * d) := by
  have hsq : 0 <= 45 * ((a * d - b * c) * (a * d - b * c)) :=
    Int.mul_nonneg (by decide) (_sq_nonneg _)
  have hid : (3 * a * a + 15 * b * b) * (3 * c * c + 15 * d * d) -
      (3 * a * c + 15 * b * d) * (3 * a * c + 15 * b * d) =
      45 * ((a * d - b * c) * (a * d - b * c)) := by
    grind
  omega
