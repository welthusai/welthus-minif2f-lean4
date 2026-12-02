theorem brahmagupta_fibonacci_norm_k60 (a b c d : Int) :
    (a * a + 60 * (b * b)) * (c * c + 60 * (d * d)) =
    (a * c - 60 * (b * d)) * (a * c - 60 * (b * d)) + 60 * ((a * d + b * c) * (a * d + b * c)) := by
  grind
