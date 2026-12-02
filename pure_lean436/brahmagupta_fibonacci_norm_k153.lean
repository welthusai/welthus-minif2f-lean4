theorem brahmagupta_fibonacci_norm_k153 (a b c d : Int) :
    (a * a + 153 * (b * b)) * (c * c + 153 * (d * d)) =
    (a * c - 153 * (b * d)) * (a * c - 153 * (b * d)) + 153 * ((a * d + b * c) * (a * d + b * c)) := by
  grind
