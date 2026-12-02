theorem brahmagupta_fibonacci_norm_k113 (a b c d : Int) :
    (a * a + 113 * (b * b)) * (c * c + 113 * (d * d)) =
    (a * c - 113 * (b * d)) * (a * c - 113 * (b * d)) + 113 * ((a * d + b * c) * (a * d + b * c)) := by
  grind
