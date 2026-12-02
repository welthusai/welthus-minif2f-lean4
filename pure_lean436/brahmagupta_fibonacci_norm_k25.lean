theorem brahmagupta_fibonacci_norm_k25 (a b c d : Int) :
    (a * a + 25 * (b * b)) * (c * c + 25 * (d * d)) =
    (a * c - 25 * (b * d)) * (a * c - 25 * (b * d)) + 25 * ((a * d + b * c) * (a * d + b * c)) := by
  grind
