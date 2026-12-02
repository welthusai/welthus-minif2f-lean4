theorem brahmagupta_fibonacci_norm_k169 (a b c d : Int) :
    (a * a + 169 * (b * b)) * (c * c + 169 * (d * d)) =
    (a * c - 169 * (b * d)) * (a * c - 169 * (b * d)) + 169 * ((a * d + b * c) * (a * d + b * c)) := by
  grind
