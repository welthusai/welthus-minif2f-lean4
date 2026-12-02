theorem brahmagupta_fibonacci_norm_k79 (a b c d : Int) :
    (a * a + 79 * (b * b)) * (c * c + 79 * (d * d)) =
    (a * c - 79 * (b * d)) * (a * c - 79 * (b * d)) + 79 * ((a * d + b * c) * (a * d + b * c)) := by
  grind
