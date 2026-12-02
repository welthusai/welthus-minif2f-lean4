theorem brahmagupta_fibonacci_norm_k170 (a b c d : Int) :
    (a * a + 170 * (b * b)) * (c * c + 170 * (d * d)) =
    (a * c - 170 * (b * d)) * (a * c - 170 * (b * d)) + 170 * ((a * d + b * c) * (a * d + b * c)) := by
  grind
