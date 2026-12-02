theorem brahmagupta_fibonacci_norm_k84 (a b c d : Int) :
    (a * a + 84 * (b * b)) * (c * c + 84 * (d * d)) =
    (a * c - 84 * (b * d)) * (a * c - 84 * (b * d)) + 84 * ((a * d + b * c) * (a * d + b * c)) := by
  grind
