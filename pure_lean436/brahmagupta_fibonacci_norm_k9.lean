theorem brahmagupta_fibonacci_norm_k9 (a b c d : Int) :
    (a * a + 9 * (b * b)) * (c * c + 9 * (d * d)) =
    (a * c - 9 * (b * d)) * (a * c - 9 * (b * d)) + 9 * ((a * d + b * c) * (a * d + b * c)) := by
  grind
