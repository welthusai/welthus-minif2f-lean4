theorem brahmagupta_fibonacci_norm_k88 (a b c d : Int) :
    (a * a + 88 * (b * b)) * (c * c + 88 * (d * d)) =
    (a * c - 88 * (b * d)) * (a * c - 88 * (b * d)) + 88 * ((a * d + b * c) * (a * d + b * c)) := by
  grind
