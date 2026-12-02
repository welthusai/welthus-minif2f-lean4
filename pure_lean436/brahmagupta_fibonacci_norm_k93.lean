theorem brahmagupta_fibonacci_norm_k93 (a b c d : Int) :
    (a * a + 93 * (b * b)) * (c * c + 93 * (d * d)) =
    (a * c - 93 * (b * d)) * (a * c - 93 * (b * d)) + 93 * ((a * d + b * c) * (a * d + b * c)) := by
  grind
