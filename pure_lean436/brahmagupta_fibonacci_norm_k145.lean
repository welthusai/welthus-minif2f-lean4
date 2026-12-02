theorem brahmagupta_fibonacci_norm_k145 (a b c d : Int) :
    (a * a + 145 * (b * b)) * (c * c + 145 * (d * d)) =
    (a * c - 145 * (b * d)) * (a * c - 145 * (b * d)) + 145 * ((a * d + b * c) * (a * d + b * c)) := by
  grind
