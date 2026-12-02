theorem brahmagupta_fibonacci_norm_k82 (a b c d : Int) :
    (a * a + 82 * (b * b)) * (c * c + 82 * (d * d)) =
    (a * c - 82 * (b * d)) * (a * c - 82 * (b * d)) + 82 * ((a * d + b * c) * (a * d + b * c)) := by
  grind
