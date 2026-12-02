theorem brahmagupta_fibonacci_norm_k21 (a b c d : Int) :
    (a * a + 21 * (b * b)) * (c * c + 21 * (d * d)) =
    (a * c - 21 * (b * d)) * (a * c - 21 * (b * d)) + 21 * ((a * d + b * c) * (a * d + b * c)) := by
  grind
