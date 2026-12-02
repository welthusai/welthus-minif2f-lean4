theorem brahmagupta_fibonacci_norm_k16 (a b c d : Int) :
    (a * a + 16 * (b * b)) * (c * c + 16 * (d * d)) =
    (a * c - 16 * (b * d)) * (a * c - 16 * (b * d)) + 16 * ((a * d + b * c) * (a * d + b * c)) := by
  grind
