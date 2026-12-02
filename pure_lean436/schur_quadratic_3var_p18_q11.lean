private theorem _sq_nonneg (x : Int) : 0 <= x * x := by
  rcases Int.le_total 0 x with h | h
  · exact Int.mul_nonneg h h
  · exact Int.mul_nonneg_of_nonpos_of_nonpos h h

theorem schur_quadratic_3var_p18_q11 (x y z : Int) :
    11 * (x * y + y * z + z * x) <= 18 * (x * x + y * y + z * z) := by
  have h1 : 0 <= 11 * ((x - y) * (x - y) + (y - z) * (y - z) + (z - x) * (z - x)) := by
    exact Int.mul_nonneg (by decide) (Int.add_nonneg (Int.add_nonneg (_sq_nonneg _) (_sq_nonneg _)) (_sq_nonneg _))
  have h2 : 0 <= 14 * (x * x + y * y + z * z) := by
    exact Int.mul_nonneg (by decide) (Int.add_nonneg (Int.add_nonneg (_sq_nonneg _) (_sq_nonneg _)) (_sq_nonneg _))
  have hid : 2 * (18 * (x * x + y * y + z * z) - 11 * (x * y + y * z + z * x)) =
      11 * ((x - y) * (x - y) + (y - z) * (y - z) + (z - x) * (z - x)) +
      14 * (x * x + y * y + z * z) := by
    grind
  omega
