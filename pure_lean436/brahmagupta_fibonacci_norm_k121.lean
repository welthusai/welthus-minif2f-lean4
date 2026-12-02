theorem brahmagupta_fibonacci_norm_k121 (a b c d : Int) :
    (a * a + 121 * (b * b)) * (c * c + 121 * (d * d)) =
    (a * c - 121 * (b * d)) * (a * c - 121 * (b * d)) + 121 * ((a * d + b * c) * (a * d + b * c)) := by
  grind
