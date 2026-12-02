theorem brahmagupta_fibonacci_norm_k148 (a b c d : Int) :
    (a * a + 148 * (b * b)) * (c * c + 148 * (d * d)) =
    (a * c - 148 * (b * d)) * (a * c - 148 * (b * d)) + 148 * ((a * d + b * c) * (a * d + b * c)) := by
  grind
