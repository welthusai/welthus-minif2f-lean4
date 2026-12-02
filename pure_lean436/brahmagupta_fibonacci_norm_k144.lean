theorem brahmagupta_fibonacci_norm_k144 (a b c d : Int) :
    (a * a + 144 * (b * b)) * (c * c + 144 * (d * d)) =
    (a * c - 144 * (b * d)) * (a * c - 144 * (b * d)) + 144 * ((a * d + b * c) * (a * d + b * c)) := by
  grind
