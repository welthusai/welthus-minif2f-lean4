theorem brahmagupta_fibonacci_norm_k55 (a b c d : Int) :
    (a * a + 55 * (b * b)) * (c * c + 55 * (d * d)) =
    (a * c - 55 * (b * d)) * (a * c - 55 * (b * d)) + 55 * ((a * d + b * c) * (a * d + b * c)) := by
  grind
