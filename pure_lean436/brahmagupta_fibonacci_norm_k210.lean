theorem brahmagupta_fibonacci_norm_k210 (a b c d : Int) :
    (a * a + 210 * (b * b)) * (c * c + 210 * (d * d)) =
    (a * c - 210 * (b * d)) * (a * c - 210 * (b * d)) + 210 * ((a * d + b * c) * (a * d + b * c)) := by
  grind
