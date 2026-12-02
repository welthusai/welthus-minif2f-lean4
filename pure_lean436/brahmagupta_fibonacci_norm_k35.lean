theorem brahmagupta_fibonacci_norm_k35 (a b c d : Int) :
    (a * a + 35 * (b * b)) * (c * c + 35 * (d * d)) =
    (a * c - 35 * (b * d)) * (a * c - 35 * (b * d)) + 35 * ((a * d + b * c) * (a * d + b * c)) := by
  grind
