theorem brahmagupta_fibonacci_norm_k151 (a b c d : Int) :
    (a * a + 151 * (b * b)) * (c * c + 151 * (d * d)) =
    (a * c - 151 * (b * d)) * (a * c - 151 * (b * d)) + 151 * ((a * d + b * c) * (a * d + b * c)) := by
  grind
