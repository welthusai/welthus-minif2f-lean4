theorem brahmagupta_fibonacci_norm_k47 (a b c d : Int) :
    (a * a + 47 * (b * b)) * (c * c + 47 * (d * d)) =
    (a * c - 47 * (b * d)) * (a * c - 47 * (b * d)) + 47 * ((a * d + b * c) * (a * d + b * c)) := by
  grind
