theorem brahmagupta_fibonacci_norm_k205 (a b c d : Int) :
    (a * a + 205 * (b * b)) * (c * c + 205 * (d * d)) =
    (a * c - 205 * (b * d)) * (a * c - 205 * (b * d)) + 205 * ((a * d + b * c) * (a * d + b * c)) := by
  grind
