theorem brahmagupta_fibonacci_norm_k42 (a b c d : Int) :
    (a * a + 42 * (b * b)) * (c * c + 42 * (d * d)) =
    (a * c - 42 * (b * d)) * (a * c - 42 * (b * d)) + 42 * ((a * d + b * c) * (a * d + b * c)) := by
  grind
