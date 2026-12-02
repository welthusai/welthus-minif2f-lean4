theorem brahmagupta_fibonacci_norm_k80 (a b c d : Int) :
    (a * a + 80 * (b * b)) * (c * c + 80 * (d * d)) =
    (a * c - 80 * (b * d)) * (a * c - 80 * (b * d)) + 80 * ((a * d + b * c) * (a * d + b * c)) := by
  grind
