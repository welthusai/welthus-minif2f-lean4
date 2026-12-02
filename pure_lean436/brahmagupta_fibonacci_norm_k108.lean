theorem brahmagupta_fibonacci_norm_k108 (a b c d : Int) :
    (a * a + 108 * (b * b)) * (c * c + 108 * (d * d)) =
    (a * c - 108 * (b * d)) * (a * c - 108 * (b * d)) + 108 * ((a * d + b * c) * (a * d + b * c)) := by
  grind
