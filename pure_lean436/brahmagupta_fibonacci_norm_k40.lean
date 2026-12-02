theorem brahmagupta_fibonacci_norm_k40 (a b c d : Int) :
    (a * a + 40 * (b * b)) * (c * c + 40 * (d * d)) =
    (a * c - 40 * (b * d)) * (a * c - 40 * (b * d)) + 40 * ((a * d + b * c) * (a * d + b * c)) := by
  grind
