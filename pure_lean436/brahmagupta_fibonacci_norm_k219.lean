theorem brahmagupta_fibonacci_norm_k219 (a b c d : Int) :
    (a * a + 219 * (b * b)) * (c * c + 219 * (d * d)) =
    (a * c - 219 * (b * d)) * (a * c - 219 * (b * d)) + 219 * ((a * d + b * c) * (a * d + b * c)) := by
  grind
