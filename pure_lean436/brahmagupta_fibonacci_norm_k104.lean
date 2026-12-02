theorem brahmagupta_fibonacci_norm_k104 (a b c d : Int) :
    (a * a + 104 * (b * b)) * (c * c + 104 * (d * d)) =
    (a * c - 104 * (b * d)) * (a * c - 104 * (b * d)) + 104 * ((a * d + b * c) * (a * d + b * c)) := by
  grind
