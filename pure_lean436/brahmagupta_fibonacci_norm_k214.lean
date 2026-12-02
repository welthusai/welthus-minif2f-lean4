theorem brahmagupta_fibonacci_norm_k214 (a b c d : Int) :
    (a * a + 214 * (b * b)) * (c * c + 214 * (d * d)) =
    (a * c - 214 * (b * d)) * (a * c - 214 * (b * d)) + 214 * ((a * d + b * c) * (a * d + b * c)) := by
  grind
