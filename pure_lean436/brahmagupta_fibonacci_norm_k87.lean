theorem brahmagupta_fibonacci_norm_k87 (a b c d : Int) :
    (a * a + 87 * (b * b)) * (c * c + 87 * (d * d)) =
    (a * c - 87 * (b * d)) * (a * c - 87 * (b * d)) + 87 * ((a * d + b * c) * (a * d + b * c)) := by
  grind
