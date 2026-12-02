theorem brahmagupta_fibonacci_norm_k174 (a b c d : Int) :
    (a * a + 174 * (b * b)) * (c * c + 174 * (d * d)) =
    (a * c - 174 * (b * d)) * (a * c - 174 * (b * d)) + 174 * ((a * d + b * c) * (a * d + b * c)) := by
  grind
