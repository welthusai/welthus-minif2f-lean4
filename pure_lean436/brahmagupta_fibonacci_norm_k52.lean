theorem brahmagupta_fibonacci_norm_k52 (a b c d : Int) :
    (a * a + 52 * (b * b)) * (c * c + 52 * (d * d)) =
    (a * c - 52 * (b * d)) * (a * c - 52 * (b * d)) + 52 * ((a * d + b * c) * (a * d + b * c)) := by
  grind
