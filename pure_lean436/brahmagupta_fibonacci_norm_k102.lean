theorem brahmagupta_fibonacci_norm_k102 (a b c d : Int) :
    (a * a + 102 * (b * b)) * (c * c + 102 * (d * d)) =
    (a * c - 102 * (b * d)) * (a * c - 102 * (b * d)) + 102 * ((a * d + b * c) * (a * d + b * c)) := by
  grind
