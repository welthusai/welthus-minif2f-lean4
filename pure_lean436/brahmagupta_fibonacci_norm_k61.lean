theorem brahmagupta_fibonacci_norm_k61 (a b c d : Int) :
    (a * a + 61 * (b * b)) * (c * c + 61 * (d * d)) =
    (a * c - 61 * (b * d)) * (a * c - 61 * (b * d)) + 61 * ((a * d + b * c) * (a * d + b * c)) := by
  grind
