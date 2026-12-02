theorem brahmagupta_fibonacci_norm_k103 (a b c d : Int) :
    (a * a + 103 * (b * b)) * (c * c + 103 * (d * d)) =
    (a * c - 103 * (b * d)) * (a * c - 103 * (b * d)) + 103 * ((a * d + b * c) * (a * d + b * c)) := by
  grind
