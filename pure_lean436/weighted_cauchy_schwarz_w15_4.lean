private theorem _sq_nonneg (x : Int) : 0 <= x * x := by
  rcases Int.le_total 0 x with h | h
  · exact Int.mul_nonneg h h
  · exact Int.mul_nonneg_of_nonpos_of_nonpos h h

theorem weighted_cauchy_schwarz_w15_4 (a b c d : Int) :
    (15 * a * c + 4 * b * d) * (15 * a * c + 4 * b * d) <=
    (15 * a * a + 4 * b * b) * (15 * c * c + 4 * d * d) := by
  have hsq : 0 <= 60 * ((a * d - b * c) * (a * d - b * c)) :=
    Int.mul_nonneg (by decide) (_sq_nonneg _)
  have hid : (15 * a * a + 4 * b * b) * (15 * c * c + 4 * d * d) -
      (15 * a * c + 4 * b * d) * (15 * a * c + 4 * b * d) =
      60 * ((a * d - b * c) * (a * d - b * c)) := by
    grind
  omega
