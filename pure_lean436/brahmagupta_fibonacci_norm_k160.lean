theorem brahmagupta_fibonacci_norm_k160 (a b c d : Int) :
    (a * a + 160 * (b * b)) * (c * c + 160 * (d * d)) =
    (a * c - 160 * (b * d)) * (a * c - 160 * (b * d)) + 160 * ((a * d + b * c) * (a * d + b * c)) := by
  grind
