import Mathlib

set_option maxHeartbeats 0

open BigOperators Real Nat Topology Rat

theorem imo_1983_p6
  (a b c : ℝ)
  (h₀ : 0 < a ∧ 0 < b ∧ 0 < c)
  (h₁ : c < a + b)
  (h₂ : b < a + c)
  (h₃ : a < b + c) :
  0 ≤ a^2 * b * (a - b) + b^2 * c * (b - c) + c^2 * a * (c - a) := by
  have ha : 0 < a := h₀.1
  have hb : 0 < b := h₀.2.1
  have hc : 0 < c := h₀.2.2
  -- WLOG assume a ≥ b ≥ c or a ≤ b ≤ c; otherwise the expression is clearly nonnegative.
  -- We use the known identity:
  -- a^2 b (a-b) + b^2 c (b-c) + c^2 a (c-a)
  -- = (a-b)(a c (a-c) + b (a-b)(b-c)) + ... hmm
  -- Better: use the substitution x = a-b, y = b-c, z = c-a with x+y+z=0.
  -- Then expression = a^2 b x + b^2 c y + c^2 a z.
  -- Since x+y+z=0, we can write z = -(x+y).
  -- Expression = a^2 b x + b^2 c y - c^2 a (x+y)
  --            = x(a^2 b - c^2 a) + y(b^2 c - c^2 a)
  --            = x a (a b - c^2) + y c (b^2 - a c).
  -- Not obviously nonneg.
  -- Alternative known solution: the expression equals
  -- (a-b)^2 * something + ... Let's use nlinarith with the triangle inequalities.
  -- Actually, the standard approach: the expression is symmetric cyclic.
  -- Known factorization:
  -- a^2 b (a-b) + b^2 c (b-c) + c^2 a (c-a)
  -- = (a-b)(a c (a-c) + b(a-b)(b-c))? Let's just try nlinarith with hints.
  -- The expression is nonneg under triangle inequalities. We can use nlinarith
  -- after providing the key products (a+b-c)(b+c-a)(c+a-b) ≥ 0 and similar.
  have h1 : 0 < a + b - c := by linarith
  have h2 : 0 < b + c - a := by linarith
  have h3 : 0 < c + a - b := by linarith
  have key : 0 ≤ (a + b - c) * (b + c - a) * (c + a - b) := by positivity
  -- The expression equals (a+b-c)(b+c-a)(c+a-b) * something? Let's check with nlinarith.
  nlinarith [sq_nonneg (a - b), sq_nonneg (b - c), sq_nonneg (c - a),
    mul_pos h1 h2, mul_pos h2 h3, mul_pos h3 h1,
    sq_nonneg (a - b + c), sq_nonneg (a + b - c),
    mul_nonneg (le_of_lt h1) (le_of_lt h2),
    mul_nonneg (le_of_lt h2) (le_of_lt h3),
    mul_nonneg (le_of_lt h3) (le_of_lt h1)]