theorem brahmagupta_fibonacci_norm_k64 (a b c d : Int) :
    (a * a + 64 * (b * b)) * (c * c + 64 * (d * d)) =
    (a * c - 64 * (b * d)) * (a * c - 64 * (b * d)) + 64 * ((a * d + b * c) * (a * d + b * c)) := by
  grind
