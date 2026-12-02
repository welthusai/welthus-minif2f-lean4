theorem brahmagupta_fibonacci_norm_k37 (a b c d : Int) :
    (a * a + 37 * (b * b)) * (c * c + 37 * (d * d)) =
    (a * c - 37 * (b * d)) * (a * c - 37 * (b * d)) + 37 * ((a * d + b * c) * (a * d + b * c)) := by
  grind
