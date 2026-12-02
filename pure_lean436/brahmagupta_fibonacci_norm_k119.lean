theorem brahmagupta_fibonacci_norm_k119 (a b c d : Int) :
    (a * a + 119 * (b * b)) * (c * c + 119 * (d * d)) =
    (a * c - 119 * (b * d)) * (a * c - 119 * (b * d)) + 119 * ((a * d + b * c) * (a * d + b * c)) := by
  grind
