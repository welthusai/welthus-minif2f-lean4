theorem brahmagupta_fibonacci_norm_k73 (a b c d : Int) :
    (a * a + 73 * (b * b)) * (c * c + 73 * (d * d)) =
    (a * c - 73 * (b * d)) * (a * c - 73 * (b * d)) + 73 * ((a * d + b * c) * (a * d + b * c)) := by
  grind
