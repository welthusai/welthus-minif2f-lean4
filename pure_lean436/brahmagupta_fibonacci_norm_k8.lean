theorem brahmagupta_fibonacci_norm_k8 (a b c d : Int) :
    (a * a + 8 * (b * b)) * (c * c + 8 * (d * d)) =
    (a * c - 8 * (b * d)) * (a * c - 8 * (b * d)) + 8 * ((a * d + b * c) * (a * d + b * c)) := by
  grind
