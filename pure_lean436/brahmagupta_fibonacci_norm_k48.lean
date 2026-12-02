theorem brahmagupta_fibonacci_norm_k48 (a b c d : Int) :
    (a * a + 48 * (b * b)) * (c * c + 48 * (d * d)) =
    (a * c - 48 * (b * d)) * (a * c - 48 * (b * d)) + 48 * ((a * d + b * c) * (a * d + b * c)) := by
  grind
