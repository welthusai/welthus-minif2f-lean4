private theorem _sq_nonneg (x : Int) : 0 <= x * x := by
  rcases Int.le_total 0 x with h | h
  · exact Int.mul_nonneg h h
  · exact Int.mul_nonneg_of_nonpos_of_nonpos h h

theorem schur_quadratic_3var_p15_q10 (x y z : Int) :
    10 * (x * y + y * z + z * x) <= 15 * (x * x + y * y + z * z) := by
  have h1 : 0 <= 10 * ((x - y) * (x - y) + (y - z) * (y - z) + (z - x) * (z - x)) := by
    exact Int.mul_nonneg (by decide) (Int.add_nonneg (Int.add_nonneg (_sq_nonneg _) (_sq_nonneg _)) (_sq_nonneg _))
  have h2 : 0 <= 10 * (x * x + y * y + z * z) := by
    exact Int.mul_nonneg (by decide) (Int.add_nonneg (Int.add_nonneg (_sq_nonneg _) (_sq_nonneg _)) (_sq_nonneg _))
  have hid : 2 * (15 * (x * x + y * y + z * z) - 10 * (x * y + y * z + z * x)) =
      10 * ((x - y) * (x - y) + (y - z) * (y - z) + (z - x) * (z - x)) +
      10 * (x * x + y * y + z * z) := by
    grind
  omega
