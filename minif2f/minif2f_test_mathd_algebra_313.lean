import Mathlib

set_option maxHeartbeats 0

open BigOperators Real Nat Topology Rat

theorem mathd_algebra_313
  (v i z : ℂ)
  (h₀ : v = i * z)
  (h₁ : v = 1 + Complex.I)
  (h₂ : z = 2 - Complex.I) :
  i = 1/5 + 3/5 * Complex.I := by
  have hz : z ≠ 0 := by
    rw [h₂]
    intro h
    have : (2 : ℂ) = Complex.I := by
      have := congrArg (fun x => x + Complex.I) h
      simp at this
      exact this
    have hre := congrArg Complex.re this
    simp at hre
  have : i = v / z := by
    rw [h₀]
    field_simp
  rw [this, h₁, h₂]
  have hden : (2 : ℂ) - Complex.I ≠ 0 := by
    intro h
    have hre := congrArg Complex.re h
    simp at hre
  rw [div_eq_iff hden]
  ring_nf
  simp [Complex.I_mul_I]
  ring