theorem brahmagupta_fibonacci_norm_k19 (a b c d : Int) :
    (a * a + 19 * (b * b)) * (c * c + 19 * (d * d)) =
    (a * c - 19 * (b * d)) * (a * c - 19 * (b * d)) + 19 * ((a * d + b * c) * (a * d + b * c)) := by
  grind
