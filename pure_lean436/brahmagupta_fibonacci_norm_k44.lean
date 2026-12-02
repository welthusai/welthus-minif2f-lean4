theorem brahmagupta_fibonacci_norm_k44 (a b c d : Int) :
    (a * a + 44 * (b * b)) * (c * c + 44 * (d * d)) =
    (a * c - 44 * (b * d)) * (a * c - 44 * (b * d)) + 44 * ((a * d + b * c) * (a * d + b * c)) := by
  grind
