theorem brahmagupta_fibonacci_norm_k200 (a b c d : Int) :
    (a * a + 200 * (b * b)) * (c * c + 200 * (d * d)) =
    (a * c - 200 * (b * d)) * (a * c - 200 * (b * d)) + 200 * ((a * d + b * c) * (a * d + b * c)) := by
  grind
