theorem brahmagupta_fibonacci_norm_k184 (a b c d : Int) :
    (a * a + 184 * (b * b)) * (c * c + 184 * (d * d)) =
    (a * c - 184 * (b * d)) * (a * c - 184 * (b * d)) + 184 * ((a * d + b * c) * (a * d + b * c)) := by
  grind
