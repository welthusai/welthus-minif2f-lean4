theorem brahmagupta_fibonacci_norm_k132 (a b c d : Int) :
    (a * a + 132 * (b * b)) * (c * c + 132 * (d * d)) =
    (a * c - 132 * (b * d)) * (a * c - 132 * (b * d)) + 132 * ((a * d + b * c) * (a * d + b * c)) := by
  grind
