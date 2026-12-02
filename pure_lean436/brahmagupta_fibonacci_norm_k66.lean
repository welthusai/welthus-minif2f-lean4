theorem brahmagupta_fibonacci_norm_k66 (a b c d : Int) :
    (a * a + 66 * (b * b)) * (c * c + 66 * (d * d)) =
    (a * c - 66 * (b * d)) * (a * c - 66 * (b * d)) + 66 * ((a * d + b * c) * (a * d + b * c)) := by
  grind
