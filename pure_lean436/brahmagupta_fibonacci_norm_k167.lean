theorem brahmagupta_fibonacci_norm_k167 (a b c d : Int) :
    (a * a + 167 * (b * b)) * (c * c + 167 * (d * d)) =
    (a * c - 167 * (b * d)) * (a * c - 167 * (b * d)) + 167 * ((a * d + b * c) * (a * d + b * c)) := by
  grind
