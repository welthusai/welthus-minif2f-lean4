theorem brahmagupta_fibonacci_norm_k118 (a b c d : Int) :
    (a * a + 118 * (b * b)) * (c * c + 118 * (d * d)) =
    (a * c - 118 * (b * d)) * (a * c - 118 * (b * d)) + 118 * ((a * d + b * c) * (a * d + b * c)) := by
  grind
