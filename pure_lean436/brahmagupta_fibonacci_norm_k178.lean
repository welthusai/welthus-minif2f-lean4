theorem brahmagupta_fibonacci_norm_k178 (a b c d : Int) :
    (a * a + 178 * (b * b)) * (c * c + 178 * (d * d)) =
    (a * c - 178 * (b * d)) * (a * c - 178 * (b * d)) + 178 * ((a * d + b * c) * (a * d + b * c)) := by
  grind
