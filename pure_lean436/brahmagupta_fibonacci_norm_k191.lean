theorem brahmagupta_fibonacci_norm_k191 (a b c d : Int) :
    (a * a + 191 * (b * b)) * (c * c + 191 * (d * d)) =
    (a * c - 191 * (b * d)) * (a * c - 191 * (b * d)) + 191 * ((a * d + b * c) * (a * d + b * c)) := by
  grind
