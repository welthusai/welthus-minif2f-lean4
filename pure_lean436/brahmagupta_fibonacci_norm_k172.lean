theorem brahmagupta_fibonacci_norm_k172 (a b c d : Int) :
    (a * a + 172 * (b * b)) * (c * c + 172 * (d * d)) =
    (a * c - 172 * (b * d)) * (a * c - 172 * (b * d)) + 172 * ((a * d + b * c) * (a * d + b * c)) := by
  grind
