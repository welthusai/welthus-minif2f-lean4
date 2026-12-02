theorem brahmagupta_fibonacci_norm_k157 (a b c d : Int) :
    (a * a + 157 * (b * b)) * (c * c + 157 * (d * d)) =
    (a * c - 157 * (b * d)) * (a * c - 157 * (b * d)) + 157 * ((a * d + b * c) * (a * d + b * c)) := by
  grind
