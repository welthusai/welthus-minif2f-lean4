theorem brahmagupta_fibonacci_norm_k155 (a b c d : Int) :
    (a * a + 155 * (b * b)) * (c * c + 155 * (d * d)) =
    (a * c - 155 * (b * d)) * (a * c - 155 * (b * d)) + 155 * ((a * d + b * c) * (a * d + b * c)) := by
  grind
