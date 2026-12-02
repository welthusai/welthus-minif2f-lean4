import Mathlib

set_option maxHeartbeats 0

open BigOperators Real Nat Topology Rat

theorem mathd_numbertheory_5
  (n : ℕ)
  (h₀ : 10 ≤ n)
  (h₁ : ∃ x, x^2 = n)
  (h₂ : ∃ t, t^3 = n) :
  64 ≤ n := by
  obtain ⟨x, hx⟩ := h₁
  obtain ⟨t, ht⟩ := h₂
  by_contra h
  push_neg at h
  have hx_ge : 4 ≤ x := by
    by_contra hxlt
    have hx3 : x ≤ 3 := by omega
    have hpow : x^2 ≤ 3^2 := by gcongr
    norm_num at hpow
    nlinarith [hx, hpow, h₀]
  have hx_le : x ≤ 7 := by
    by_contra hxgt
    have hx8 : 8 ≤ x := by omega
    have hpow : 8^2 ≤ x^2 := by gcongr
    norm_num at hpow
    nlinarith [hx, hpow, h]
  have ht_ge : 3 ≤ t := by
    by_contra htlt
    have ht2 : t ≤ 2 := by omega
    have hpow : t^3 ≤ 2^3 := by gcongr
    norm_num at hpow
    nlinarith [ht, hpow, h₀]
  have ht_le : t ≤ 3 := by
    by_contra htgt
    have ht4 : 4 ≤ t := by omega
    have hpow : 4^3 ≤ t^3 := by gcongr
    norm_num at hpow
    nlinarith [ht, hpow, h]
  have ht_eq : t = 3 := by omega
  subst t
  norm_num at ht
  have hn : n = 27 := by omega
  have hx27 : x^2 = 27 := hx.trans hn
  interval_cases x <;> norm_num at hx27