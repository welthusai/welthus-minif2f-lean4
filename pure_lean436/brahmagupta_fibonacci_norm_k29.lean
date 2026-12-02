theorem brahmagupta_fibonacci_norm_k29 (a b c d : Int) :
    (a * a + 29 * (b * b)) * (c * c + 29 * (d * d)) =
    (a * c - 29 * (b * d)) * (a * c - 29 * (b * d)) + 29 * ((a * d + b * c) * (a * d + b * c)) := by
  grind
