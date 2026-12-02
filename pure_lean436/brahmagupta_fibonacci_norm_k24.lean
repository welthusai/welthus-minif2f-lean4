theorem brahmagupta_fibonacci_norm_k24 (a b c d : Int) :
    (a * a + 24 * (b * b)) * (c * c + 24 * (d * d)) =
    (a * c - 24 * (b * d)) * (a * c - 24 * (b * d)) + 24 * ((a * d + b * c) * (a * d + b * c)) := by
  grind
