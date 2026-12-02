theorem brahmagupta_fibonacci_norm_k166 (a b c d : Int) :
    (a * a + 166 * (b * b)) * (c * c + 166 * (d * d)) =
    (a * c - 166 * (b * d)) * (a * c - 166 * (b * d)) + 166 * ((a * d + b * c) * (a * d + b * c)) := by
  grind
