theorem brahmagupta_fibonacci_norm_k7 (a b c d : Int) :
    (a * a + 7 * (b * b)) * (c * c + 7 * (d * d)) =
    (a * c - 7 * (b * d)) * (a * c - 7 * (b * d)) + 7 * ((a * d + b * c) * (a * d + b * c)) := by
  grind
