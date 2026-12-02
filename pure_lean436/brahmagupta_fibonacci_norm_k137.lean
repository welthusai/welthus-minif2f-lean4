theorem brahmagupta_fibonacci_norm_k137 (a b c d : Int) :
    (a * a + 137 * (b * b)) * (c * c + 137 * (d * d)) =
    (a * c - 137 * (b * d)) * (a * c - 137 * (b * d)) + 137 * ((a * d + b * c) * (a * d + b * c)) := by
  grind
