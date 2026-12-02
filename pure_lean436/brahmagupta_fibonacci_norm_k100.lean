theorem brahmagupta_fibonacci_norm_k100 (a b c d : Int) :
    (a * a + 100 * (b * b)) * (c * c + 100 * (d * d)) =
    (a * c - 100 * (b * d)) * (a * c - 100 * (b * d)) + 100 * ((a * d + b * c) * (a * d + b * c)) := by
  grind
