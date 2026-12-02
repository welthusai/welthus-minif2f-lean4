theorem brahmagupta_fibonacci_norm_k112 (a b c d : Int) :
    (a * a + 112 * (b * b)) * (c * c + 112 * (d * d)) =
    (a * c - 112 * (b * d)) * (a * c - 112 * (b * d)) + 112 * ((a * d + b * c) * (a * d + b * c)) := by
  grind
