theorem brahmagupta_fibonacci_norm_k63 (a b c d : Int) :
    (a * a + 63 * (b * b)) * (c * c + 63 * (d * d)) =
    (a * c - 63 * (b * d)) * (a * c - 63 * (b * d)) + 63 * ((a * d + b * c) * (a * d + b * c)) := by
  grind
