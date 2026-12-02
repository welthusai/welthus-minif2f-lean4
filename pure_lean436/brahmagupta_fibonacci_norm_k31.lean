theorem brahmagupta_fibonacci_norm_k31 (a b c d : Int) :
    (a * a + 31 * (b * b)) * (c * c + 31 * (d * d)) =
    (a * c - 31 * (b * d)) * (a * c - 31 * (b * d)) + 31 * ((a * d + b * c) * (a * d + b * c)) := by
  grind
