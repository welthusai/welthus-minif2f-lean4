theorem brahmagupta_fibonacci_norm_k77 (a b c d : Int) :
    (a * a + 77 * (b * b)) * (c * c + 77 * (d * d)) =
    (a * c - 77 * (b * d)) * (a * c - 77 * (b * d)) + 77 * ((a * d + b * c) * (a * d + b * c)) := by
  grind
