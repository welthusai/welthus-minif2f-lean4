theorem brahmagupta_fibonacci_norm_k189 (a b c d : Int) :
    (a * a + 189 * (b * b)) * (c * c + 189 * (d * d)) =
    (a * c - 189 * (b * d)) * (a * c - 189 * (b * d)) + 189 * ((a * d + b * c) * (a * d + b * c)) := by
  grind
