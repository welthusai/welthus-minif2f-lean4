theorem brahmagupta_fibonacci_norm_k91 (a b c d : Int) :
    (a * a + 91 * (b * b)) * (c * c + 91 * (d * d)) =
    (a * c - 91 * (b * d)) * (a * c - 91 * (b * d)) + 91 * ((a * d + b * c) * (a * d + b * c)) := by
  grind
