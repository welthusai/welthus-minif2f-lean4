theorem brahmagupta_fibonacci_norm_k34 (a b c d : Int) :
    (a * a + 34 * (b * b)) * (c * c + 34 * (d * d)) =
    (a * c - 34 * (b * d)) * (a * c - 34 * (b * d)) + 34 * ((a * d + b * c) * (a * d + b * c)) := by
  grind
