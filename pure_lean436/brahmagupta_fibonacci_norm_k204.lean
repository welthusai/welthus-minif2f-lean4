theorem brahmagupta_fibonacci_norm_k204 (a b c d : Int) :
    (a * a + 204 * (b * b)) * (c * c + 204 * (d * d)) =
    (a * c - 204 * (b * d)) * (a * c - 204 * (b * d)) + 204 * ((a * d + b * c) * (a * d + b * c)) := by
  grind
