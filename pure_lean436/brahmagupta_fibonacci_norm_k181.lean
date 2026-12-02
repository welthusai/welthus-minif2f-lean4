theorem brahmagupta_fibonacci_norm_k181 (a b c d : Int) :
    (a * a + 181 * (b * b)) * (c * c + 181 * (d * d)) =
    (a * c - 181 * (b * d)) * (a * c - 181 * (b * d)) + 181 * ((a * d + b * c) * (a * d + b * c)) := by
  grind
