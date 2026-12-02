theorem brahmagupta_fibonacci_norm_k46 (a b c d : Int) :
    (a * a + 46 * (b * b)) * (c * c + 46 * (d * d)) =
    (a * c - 46 * (b * d)) * (a * c - 46 * (b * d)) + 46 * ((a * d + b * c) * (a * d + b * c)) := by
  grind
