theorem brahmagupta_fibonacci_norm_k33 (a b c d : Int) :
    (a * a + 33 * (b * b)) * (c * c + 33 * (d * d)) =
    (a * c - 33 * (b * d)) * (a * c - 33 * (b * d)) + 33 * ((a * d + b * c) * (a * d + b * c)) := by
  grind
