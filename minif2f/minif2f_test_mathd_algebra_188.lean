import Mathlib

set_option maxHeartbeats 0

open BigOperators Real Nat Topology Rat

theorem mathd_algebra_188
  (σ : Equiv ℝ ℝ)
  (h : σ.1 2 = σ.2 2) :
  σ.1 (σ.1 2) = 2 := by
  calc
    σ.1 (σ.1 2) = σ.1 (σ.2 2) := congrArg σ.1 h
    _ = 2 := σ.right_inv 2