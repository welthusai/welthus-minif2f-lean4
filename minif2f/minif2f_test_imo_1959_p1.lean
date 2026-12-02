import Mathlib

set_option maxHeartbeats 0

open BigOperators Real Nat Topology Rat

theorem imo_1959_p1
  (n : ℕ)
  (h₀ : 0 < n) :
  Nat.gcd (21*n + 4) (14*n + 3) = 1 := by
  let d := Nat.gcd (21*n + 4) (14*n + 3)
  have hda : d ∣ 21*n + 4 := Nat.gcd_dvd_left _ _
  have hdb : d ∣ 14*n + 3 := Nat.gcd_dvd_right _ _
  have h₁ : d ∣ 2 * (21*n + 4) := dvd_mul_of_dvd_right hda 2
  have h₂ : d ∣ 3 * (14*n + 3) := dvd_mul_of_dvd_right hdb 3
  have h₃ : d ∣ 3 * (14*n + 3) - 2 * (21*n + 4) :=
    Nat.dvd_sub' h₂ h₁
  have h₄ : 3 * (14*n + 3) - 2 * (21*n + 4) = 1 := by
    omega
  have h₅ : d ∣ 1 := by
    rwa [h₄] at h₃
  change d = 1
  exact Nat.dvd_one.mp h₅