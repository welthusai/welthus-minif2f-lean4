theorem brahmagupta_fibonacci_norm_k182 (a b c d : Int) :
    (a * a + 182 * (b * b)) * (c * c + 182 * (d * d)) =
    (a * c - 182 * (b * d)) * (a * c - 182 * (b * d)) + 182 * ((a * d + b * c) * (a * d + b * c)) := by
  grind
