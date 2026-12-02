theorem brahmagupta_fibonacci_norm_k142 (a b c d : Int) :
    (a * a + 142 * (b * b)) * (c * c + 142 * (d * d)) =
    (a * c - 142 * (b * d)) * (a * c - 142 * (b * d)) + 142 * ((a * d + b * c) * (a * d + b * c)) := by
  grind
