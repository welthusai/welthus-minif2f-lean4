theorem brahmagupta_fibonacci_norm_k202 (a b c d : Int) :
    (a * a + 202 * (b * b)) * (c * c + 202 * (d * d)) =
    (a * c - 202 * (b * d)) * (a * c - 202 * (b * d)) + 202 * ((a * d + b * c) * (a * d + b * c)) := by
  grind
