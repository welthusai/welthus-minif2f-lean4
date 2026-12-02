theorem brahmagupta_fibonacci_norm_k173 (a b c d : Int) :
    (a * a + 173 * (b * b)) * (c * c + 173 * (d * d)) =
    (a * c - 173 * (b * d)) * (a * c - 173 * (b * d)) + 173 * ((a * d + b * c) * (a * d + b * c)) := by
  grind
