theorem brahmagupta_fibonacci_norm_k195 (a b c d : Int) :
    (a * a + 195 * (b * b)) * (c * c + 195 * (d * d)) =
    (a * c - 195 * (b * d)) * (a * c - 195 * (b * d)) + 195 * ((a * d + b * c) * (a * d + b * c)) := by
  grind
