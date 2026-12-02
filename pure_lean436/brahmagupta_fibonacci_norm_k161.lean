theorem brahmagupta_fibonacci_norm_k161 (a b c d : Int) :
    (a * a + 161 * (b * b)) * (c * c + 161 * (d * d)) =
    (a * c - 161 * (b * d)) * (a * c - 161 * (b * d)) + 161 * ((a * d + b * c) * (a * d + b * c)) := by
  grind
