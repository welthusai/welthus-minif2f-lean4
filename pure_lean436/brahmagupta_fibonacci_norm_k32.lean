theorem brahmagupta_fibonacci_norm_k32 (a b c d : Int) :
    (a * a + 32 * (b * b)) * (c * c + 32 * (d * d)) =
    (a * c - 32 * (b * d)) * (a * c - 32 * (b * d)) + 32 * ((a * d + b * c) * (a * d + b * c)) := by
  grind
