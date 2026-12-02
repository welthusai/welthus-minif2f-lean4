theorem brahmagupta_fibonacci_norm_k56 (a b c d : Int) :
    (a * a + 56 * (b * b)) * (c * c + 56 * (d * d)) =
    (a * c - 56 * (b * d)) * (a * c - 56 * (b * d)) + 56 * ((a * d + b * c) * (a * d + b * c)) := by
  grind
