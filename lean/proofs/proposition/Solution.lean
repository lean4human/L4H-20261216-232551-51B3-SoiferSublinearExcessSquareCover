import Target
import Arithmetic

theorem wishpool_solution : wishpool_target_prop := by
  intro δ hδ
  obtain ⟨t, ht⟩ := exists_nat_gt (max (3 : ℝ) (12 / δ))
  have ht3R : (3 : ℝ) ≤ t := (le_max_left _ _).trans ht.le
  have ht3 : 3 ≤ t := by exact_mod_cast ht3R
  have htP : 0 < (t : ℝ) := by linarith
  have htδ : 6 / (t : ℝ) ≤ δ / 2 := by
    have h := (le_max_right (3 : ℝ) (12 / δ)).trans ht.le
    rw [div_le_iff₀ hδ] at h
    rw [div_le_iff₀ htP]
    nlinarith only [h]
  obtain ⟨N,hN⟩ := exists_nat_gt (max ((t : ℝ)^2) (20 * (t : ℝ)^4 / δ))
  refine ⟨N, ?_⟩
  intro n hn
  have hNn : (N : ℝ) ≤ n := by exact_mod_cast hn
  have hk : (t : ℝ)^2 ≤ n := (le_max_left _ _).trans (hN.le.trans hNn)
  have hcut : t ^ 2 ≤ n := by exact_mod_cast hk
  obtain ⟨m, hm, hb⟩ := SquareCover.fixed_parameter t n ht3 hcut
  refine ⟨m, hm, ?_⟩
  have hh := (le_max_right ((t : ℝ)^2) (20 * (t : ℝ)^4 / δ)).trans (hN.le.trans hNn)
  rw [div_le_iff₀ hδ] at hh
  have hi := mul_le_mul_of_nonneg_right htδ (Nat.cast_nonneg n)
  linarith only [hb, hh, hi]
