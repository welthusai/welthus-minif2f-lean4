theorem brahmagupta_fibonacci_norm_k10 (a b c d : Int) :
    (a * a + 10 * (b * b)) * (c * c + 10 * (d * d)) =
    (a * c - 10 * (b * d)) * (a * c - 10 * (b * d)) + 10 * ((a * d + b * c) * (a * d + b * c)) := by
  grind
