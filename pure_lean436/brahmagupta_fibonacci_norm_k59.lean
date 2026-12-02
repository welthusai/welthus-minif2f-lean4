theorem brahmagupta_fibonacci_norm_k59 (a b c d : Int) :
    (a * a + 59 * (b * b)) * (c * c + 59 * (d * d)) =
    (a * c - 59 * (b * d)) * (a * c - 59 * (b * d)) + 59 * ((a * d + b * c) * (a * d + b * c)) := by
  grind
