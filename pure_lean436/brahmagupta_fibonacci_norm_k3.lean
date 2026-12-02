theorem brahmagupta_fibonacci_norm_k3 (a b c d : Int) :
    (a * a + 3 * (b * b)) * (c * c + 3 * (d * d)) =
    (a * c - 3 * (b * d)) * (a * c - 3 * (b * d)) + 3 * ((a * d + b * c) * (a * d + b * c)) := by
  grind
