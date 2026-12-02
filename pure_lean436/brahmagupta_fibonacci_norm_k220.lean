theorem brahmagupta_fibonacci_norm_k220 (a b c d : Int) :
    (a * a + 220 * (b * b)) * (c * c + 220 * (d * d)) =
    (a * c - 220 * (b * d)) * (a * c - 220 * (b * d)) + 220 * ((a * d + b * c) * (a * d + b * c)) := by
  grind
