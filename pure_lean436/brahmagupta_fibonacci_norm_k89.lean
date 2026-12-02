theorem brahmagupta_fibonacci_norm_k89 (a b c d : Int) :
    (a * a + 89 * (b * b)) * (c * c + 89 * (d * d)) =
    (a * c - 89 * (b * d)) * (a * c - 89 * (b * d)) + 89 * ((a * d + b * c) * (a * d + b * c)) := by
  grind
