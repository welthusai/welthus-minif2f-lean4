theorem brahmagupta_fibonacci_norm_k78 (a b c d : Int) :
    (a * a + 78 * (b * b)) * (c * c + 78 * (d * d)) =
    (a * c - 78 * (b * d)) * (a * c - 78 * (b * d)) + 78 * ((a * d + b * c) * (a * d + b * c)) := by
  grind
