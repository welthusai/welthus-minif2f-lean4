theorem brahmagupta_fibonacci_norm_k27 (a b c d : Int) :
    (a * a + 27 * (b * b)) * (c * c + 27 * (d * d)) =
    (a * c - 27 * (b * d)) * (a * c - 27 * (b * d)) + 27 * ((a * d + b * c) * (a * d + b * c)) := by
  grind
