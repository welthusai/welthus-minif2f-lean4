theorem brahmagupta_fibonacci_norm_k163 (a b c d : Int) :
    (a * a + 163 * (b * b)) * (c * c + 163 * (d * d)) =
    (a * c - 163 * (b * d)) * (a * c - 163 * (b * d)) + 163 * ((a * d + b * c) * (a * d + b * c)) := by
  grind
