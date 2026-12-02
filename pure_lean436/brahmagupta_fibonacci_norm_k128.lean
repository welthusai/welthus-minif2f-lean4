theorem brahmagupta_fibonacci_norm_k128 (a b c d : Int) :
    (a * a + 128 * (b * b)) * (c * c + 128 * (d * d)) =
    (a * c - 128 * (b * d)) * (a * c - 128 * (b * d)) + 128 * ((a * d + b * c) * (a * d + b * c)) := by
  grind
