theorem brahmagupta_fibonacci_norm_k212 (a b c d : Int) :
    (a * a + 212 * (b * b)) * (c * c + 212 * (d * d)) =
    (a * c - 212 * (b * d)) * (a * c - 212 * (b * d)) + 212 * ((a * d + b * c) * (a * d + b * c)) := by
  grind
