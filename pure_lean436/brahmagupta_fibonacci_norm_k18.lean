theorem brahmagupta_fibonacci_norm_k18 (a b c d : Int) :
    (a * a + 18 * (b * b)) * (c * c + 18 * (d * d)) =
    (a * c - 18 * (b * d)) * (a * c - 18 * (b * d)) + 18 * ((a * d + b * c) * (a * d + b * c)) := by
  grind
