theorem brahmagupta_fibonacci_norm_k20 (a b c d : Int) :
    (a * a + 20 * (b * b)) * (c * c + 20 * (d * d)) =
    (a * c - 20 * (b * d)) * (a * c - 20 * (b * d)) + 20 * ((a * d + b * c) * (a * d + b * c)) := by
  grind
