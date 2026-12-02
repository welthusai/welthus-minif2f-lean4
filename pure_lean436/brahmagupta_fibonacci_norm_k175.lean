theorem brahmagupta_fibonacci_norm_k175 (a b c d : Int) :
    (a * a + 175 * (b * b)) * (c * c + 175 * (d * d)) =
    (a * c - 175 * (b * d)) * (a * c - 175 * (b * d)) + 175 * ((a * d + b * c) * (a * d + b * c)) := by
  grind
