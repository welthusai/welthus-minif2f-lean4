theorem brahmagupta_fibonacci_norm_k122 (a b c d : Int) :
    (a * a + 122 * (b * b)) * (c * c + 122 * (d * d)) =
    (a * c - 122 * (b * d)) * (a * c - 122 * (b * d)) + 122 * ((a * d + b * c) * (a * d + b * c)) := by
  grind
