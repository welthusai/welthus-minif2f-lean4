theorem brahmagupta_fibonacci_norm_k97 (a b c d : Int) :
    (a * a + 97 * (b * b)) * (c * c + 97 * (d * d)) =
    (a * c - 97 * (b * d)) * (a * c - 97 * (b * d)) + 97 * ((a * d + b * c) * (a * d + b * c)) := by
  grind
