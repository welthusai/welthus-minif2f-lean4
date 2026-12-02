theorem brahmagupta_fibonacci_norm_k139 (a b c d : Int) :
    (a * a + 139 * (b * b)) * (c * c + 139 * (d * d)) =
    (a * c - 139 * (b * d)) * (a * c - 139 * (b * d)) + 139 * ((a * d + b * c) * (a * d + b * c)) := by
  grind
