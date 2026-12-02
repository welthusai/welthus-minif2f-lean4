theorem brahmagupta_fibonacci_norm_k71 (a b c d : Int) :
    (a * a + 71 * (b * b)) * (c * c + 71 * (d * d)) =
    (a * c - 71 * (b * d)) * (a * c - 71 * (b * d)) + 71 * ((a * d + b * c) * (a * d + b * c)) := by
  grind
