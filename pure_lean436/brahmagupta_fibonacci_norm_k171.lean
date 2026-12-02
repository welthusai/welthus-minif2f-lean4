theorem brahmagupta_fibonacci_norm_k171 (a b c d : Int) :
    (a * a + 171 * (b * b)) * (c * c + 171 * (d * d)) =
    (a * c - 171 * (b * d)) * (a * c - 171 * (b * d)) + 171 * ((a * d + b * c) * (a * d + b * c)) := by
  grind
