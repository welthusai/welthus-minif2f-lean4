theorem brahmagupta_fibonacci_norm_k11 (a b c d : Int) :
    (a * a + 11 * (b * b)) * (c * c + 11 * (d * d)) =
    (a * c - 11 * (b * d)) * (a * c - 11 * (b * d)) + 11 * ((a * d + b * c) * (a * d + b * c)) := by
  grind
