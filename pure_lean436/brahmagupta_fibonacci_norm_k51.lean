theorem brahmagupta_fibonacci_norm_k51 (a b c d : Int) :
    (a * a + 51 * (b * b)) * (c * c + 51 * (d * d)) =
    (a * c - 51 * (b * d)) * (a * c - 51 * (b * d)) + 51 * ((a * d + b * c) * (a * d + b * c)) := by
  grind
