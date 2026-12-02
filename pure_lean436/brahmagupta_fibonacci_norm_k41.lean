theorem brahmagupta_fibonacci_norm_k41 (a b c d : Int) :
    (a * a + 41 * (b * b)) * (c * c + 41 * (d * d)) =
    (a * c - 41 * (b * d)) * (a * c - 41 * (b * d)) + 41 * ((a * d + b * c) * (a * d + b * c)) := by
  grind
