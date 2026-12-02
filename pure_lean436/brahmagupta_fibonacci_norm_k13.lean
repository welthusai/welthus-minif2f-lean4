theorem brahmagupta_fibonacci_norm_k13 (a b c d : Int) :
    (a * a + 13 * (b * b)) * (c * c + 13 * (d * d)) =
    (a * c - 13 * (b * d)) * (a * c - 13 * (b * d)) + 13 * ((a * d + b * c) * (a * d + b * c)) := by
  grind
