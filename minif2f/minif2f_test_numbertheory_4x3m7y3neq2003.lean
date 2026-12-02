import Mathlib

set_option maxHeartbeats 0

open BigOperators Real Nat Topology Rat

theorem numbertheory_4x3m7y3neq2003
  (x y : ℤ) :
  4 * x^3 - 7 * y^3 ≠ 2003 := by
  intro h
  have h' : (4 * (x : ZMod 7)^3 - 7 * (y : ZMod 7)^3) = (2003 : ZMod 7) := by
    have : ((4 * x^3 - 7 * y^3 : ℤ) : ZMod 7) = ((2003 : ℤ) : ZMod 7) := by rw [h]
    push_cast at this
    convert this using 2 <;> ring
  have key : ∀ a b : ZMod 7, 4 * a^3 - 7 * b^3 ≠ 2003 := by decide
  exact key (x : ZMod 7) (y : ZMod 7) h'