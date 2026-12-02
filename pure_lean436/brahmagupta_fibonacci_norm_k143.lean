theorem brahmagupta_fibonacci_norm_k143 (a b c d : Int) :
    (a * a + 143 * (b * b)) * (c * c + 143 * (d * d)) =
    (a * c - 143 * (b * d)) * (a * c - 143 * (b * d)) + 143 * ((a * d + b * c) * (a * d + b * c)) := by
  grind
