theorem brahmagupta_fibonacci_norm_k45 (a b c d : Int) :
    (a * a + 45 * (b * b)) * (c * c + 45 * (d * d)) =
    (a * c - 45 * (b * d)) * (a * c - 45 * (b * d)) + 45 * ((a * d + b * c) * (a * d + b * c)) := by
  grind
