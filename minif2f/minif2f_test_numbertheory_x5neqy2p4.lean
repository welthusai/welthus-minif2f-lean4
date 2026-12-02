import Mathlib

set_option maxHeartbeats 0

open BigOperators Real Nat Topology Rat

theorem numbertheory_x5neqy2p4
  (x y : ℤ) :
  x^5 ≠ y^2 + 4 := by
  intro h
  have h' : (x : ZMod 11)^5 = (y : ZMod 11)^2 + 4 := by
    have hcast : ((x^5 : ℤ) : ZMod 11) = ((y^2 + 4 : ℤ) : ZMod 11) := by
      exact congrArg (fun z : ℤ => (z : ZMod 11)) h
    push_cast at hcast
    exact hcast
  have h_no : ∀ a b : ZMod 11, a^5 ≠ b^2 + 4 := by
    decide
  exact h_no (x : ZMod 11) (y : ZMod 11) h'