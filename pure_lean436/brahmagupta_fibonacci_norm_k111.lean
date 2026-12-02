theorem brahmagupta_fibonacci_norm_k111 (a b c d : Int) :
    (a * a + 111 * (b * b)) * (c * c + 111 * (d * d)) =
    (a * c - 111 * (b * d)) * (a * c - 111 * (b * d)) + 111 * ((a * d + b * c) * (a * d + b * c)) := by
  grind
