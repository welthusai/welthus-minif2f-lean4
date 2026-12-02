theorem brahmagupta_fibonacci_norm_k193 (a b c d : Int) :
    (a * a + 193 * (b * b)) * (c * c + 193 * (d * d)) =
    (a * c - 193 * (b * d)) * (a * c - 193 * (b * d)) + 193 * ((a * d + b * c) * (a * d + b * c)) := by
  grind
