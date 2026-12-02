theorem brahmagupta_fibonacci_norm_k216 (a b c d : Int) :
    (a * a + 216 * (b * b)) * (c * c + 216 * (d * d)) =
    (a * c - 216 * (b * d)) * (a * c - 216 * (b * d)) + 216 * ((a * d + b * c) * (a * d + b * c)) := by
  grind
