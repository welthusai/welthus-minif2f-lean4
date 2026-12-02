theorem brahmagupta_fibonacci_norm_k83 (a b c d : Int) :
    (a * a + 83 * (b * b)) * (c * c + 83 * (d * d)) =
    (a * c - 83 * (b * d)) * (a * c - 83 * (b * d)) + 83 * ((a * d + b * c) * (a * d + b * c)) := by
  grind
