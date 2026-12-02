theorem brahmagupta_fibonacci_norm_k201 (a b c d : Int) :
    (a * a + 201 * (b * b)) * (c * c + 201 * (d * d)) =
    (a * c - 201 * (b * d)) * (a * c - 201 * (b * d)) + 201 * ((a * d + b * c) * (a * d + b * c)) := by
  grind
