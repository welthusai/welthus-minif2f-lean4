theorem brahmagupta_fibonacci_norm_k106 (a b c d : Int) :
    (a * a + 106 * (b * b)) * (c * c + 106 * (d * d)) =
    (a * c - 106 * (b * d)) * (a * c - 106 * (b * d)) + 106 * ((a * d + b * c) * (a * d + b * c)) := by
  grind
