import Assemble

namespace SquareCover

theorem fixed_parameter (t n : ℕ) (ht : 3 ≤ t) (hn : t ^ 2 ≤ n) :
    ∃ m, canCover37327 n m ∧
      (m : ℝ) ≤ (n : ℝ) ^ 2 + (6 / (t : ℝ)) * n + 10 * (t : ℝ) ^ 4 := by
  let k := t ^ 2
  let r := n + 1 - k
  let L : ℝ := n + 1 / (t : ℝ)
  let c : ℝ := 1 - 1 / (t : ℝ) ^ 2 + 3 / (t : ℝ) ^ 3
  let s := √(1 - c ^ 2)
  let H := L - (r : ℝ)
  let j := ⌊c * L + s * H⌋₊ + 1
  have htR : (3 : ℝ) ≤ t := by exact_mod_cast ht
  have htP : (0 : ℝ) < t := by linarith
  have htr : (0 : ℝ) ≤ 1 / (t : ℝ) := by positivity
  have ht1 : (1 : ℝ) ≤ t := by linarith
  have htInv : 1 / (t : ℝ) ≤ 1 := (div_le_iff₀ htP).2 (by simpa using ht1)
  have hr : 0 < r := by dsimp [r,k]; omega
  have hcastk : (k : ℝ) = (t : ℝ) ^ 2 := by simp [k]
  have hcastr : (r : ℝ) = (n : ℝ) + 1 - (t : ℝ) ^ 2 := by
    have h : k ≤ n + 1 := Nat.le_succ_of_le hn
    dsimp [r]
    rw [Nat.cast_sub h, Nat.cast_add, hcastk, Nat.cast_one]
  have hcK : c * (t : ℝ) ^ 2 = (t : ℝ) ^ 2 - 1 + 3 / (t : ℝ) := by
    dsimp [c]
    field_simp
  have hc : 0 < c := by
    apply pos_of_mul_pos_left _ (sq_nonneg (t : ℝ))
    rw [hcK]
    nlinarith only [sq_nonneg ((t : ℝ)-3), htR, show 0 ≤ 3 / (t : ℝ) by positivity]
  have hc1 : c ≤ 1 := by
    apply (mul_le_mul_iff_left₀ (show 0 < (t : ℝ) ^ 2 by positivity)).mp
    rw [hcK, one_mul]
    have h : 3 / (t : ℝ) ≤ 1 := (div_le_iff₀ htP).2 (by simpa using htR)
    linarith
  have hs : 0 ≤ s := Real.sqrt_nonneg _
  have hcs : c ^ 2 + s ^ 2 = 1 := by
    dsimp [s]
    rw [Real.sq_sqrt (by nlinarith only [sq_nonneg (1-c), mul_nonneg hc.le (sub_nonneg.mpr hc1),hc1])]
    ring
  have hsK : s < 2 / (t : ℝ) := by
    have h₁ : (1 - c) * (t : ℝ)^2 ≤ 1 := by
      rw [sub_mul, one_mul, hcK]
      have : 0 ≤ 3 / (t : ℝ) := by positivity
      linarith only [this]
    have h₂ : 0 ≤ (1 - c) * (t : ℝ)^2 := mul_nonneg (sub_nonneg.mpr hc1) (sq_nonneg _)
    have h₃ : (s * (t : ℝ)) ^ 2 = ((1 - c) * (t : ℝ)^2) * (1 + c) := by
      linear_combination (t : ℝ)^2 * hcs
    have h₄ := mul_le_mul h₁ (show 1 + c ≤ 2 by linarith) (by linarith : 0 ≤ 1 + c)
      (by norm_num : (0 : ℝ) ≤ 1)
    have h₅ : s * (t : ℝ) < 2 := by
      have h : (s * (t : ℝ)) ^ 2 < (2 : ℝ) ^ 2 := by linarith only [h₃, h₄]
      exact (sq_lt_sq₀ (mul_nonneg hs htP.le) (by norm_num)).mp h
    exact (lt_div_iff₀ htP).2 h₅
  have hH : H = (t : ℝ) ^ 2 - 1 + 1 / (t : ℝ) := by dsimp [H,L]; rw [hcastr]; ring
  have hH0 : 0 ≤ H := by rw [hH]; nlinarith only [sq_nonneg ((t : ℝ)-3), htR, htr]
  have hHk : H ≤ (t : ℝ)^2 := by rw [hH]; linarith only [htInv]
  have hw : H + s < (k : ℝ) * c := by
    rw [hcastk, mul_comm _ c, hcK, hH]
    have hh : 3 / (t : ℝ) = 2 / (t : ℝ) + 1 / (t : ℝ) := by ring
    linarith only [hh, hsK]
  have hj : c * L + s * H < j := by
    dsimp [j]
    push_cast
    exact Nat.lt_floor_add_one _
  obtain ⟨a,b,C,S,hcov⟩ := grid_and_strips hr hc hs hcs hw hj
  refine ⟨r*r + (j*k + j*k), ⟨L, ?_, a,b,C,S,hcov⟩, ?_⟩
  · exact lt_add_of_pos_right _ (by positivity)
  have hjup : (j : ℝ) ≤ c * L + s * H + 1 := by
    have hnon : 0 ≤ c * L + s * H := by
      have hL : 0 ≤ L := by dsimp [L]; positivity
      positivity
    dsimp [j]
    push_cast
    linarith only [Nat.floor_le hnon]
  have hsum : s * H ≤ 2 * (t : ℝ) := by
    calc
      s * H ≤ (2 / (t : ℝ)) * ((t : ℝ)^2) :=
        mul_le_mul hsK.le hHk hH0 (by positivity)
      _ = 2 * (t : ℝ) := by field_simp
  have hsmall : c * (1 / (t : ℝ)) ≤ 1 := by
    calc
      c * (1 / (t : ℝ)) ≤ 1 * (1 / (t : ℝ)) := mul_le_mul_of_nonneg_right hc1 htr
      _ ≤ 1 := by simpa using htInv
  have hj' : (j : ℝ) ≤ c * n + 2 * (t : ℝ) + 2 := by
    dsimp [L] at hjup
    nlinarith only [hjup,hsum,hsmall]
  have hjk := mul_le_mul_of_nonneg_right hj' (sq_nonneg (t : ℝ))
  have hterr : 2 * (2 * (t : ℝ) + 2) * (t : ℝ) ^ 2 ≤ 8 * (t : ℝ) ^ 4 := by
    have ht2 : (t : ℝ) ≤ (t : ℝ)^2 := by nlinarith only [mul_nonneg htP.le (sub_nonneg.mpr ht1)]
    nlinarith only [mul_le_mul_of_nonneg_right ht2 (sq_nonneg (t : ℝ)),
      mul_le_mul_of_nonneg_right (ht1.trans ht2) (sq_nonneg (t : ℝ))]
  have hgrid : (1 - (t : ℝ)^2)^2 ≤ 2 * (t : ℝ)^4 := by
    have ht2 : 1 ≤ (t : ℝ)^2 := by nlinarith only [sq_nonneg ((t : ℝ)-1), ht1]
    nlinarith only [sq_nonneg ((t : ℝ)^2), ht2]
  push_cast
  rw [hcastr, hcastk]
  have hcKn : c * (n : ℝ) * (t : ℝ) ^ 2 =
      (n : ℝ) * (t : ℝ) ^ 2 - n + (3 / (t : ℝ)) * n := by
    calc
      _ = (n : ℝ) * (c * (t : ℝ) ^ 2) := by ring
      _ = _ := by rw [hcK]; ring
  calc
    _ = (n : ℝ) ^ 2 + 2 * n * (1 - (t : ℝ) ^ 2) + (1 - (t : ℝ) ^ 2) ^ 2 +
        2 * (j : ℝ) * (t : ℝ) ^ 2 := by ring
    _ ≤ _ := by
      linear_combination (norm := ring_nf) 2 * hjk + hgrid + hterr + 2 * hcKn
      exact le_rfl

theorem exact : wishpool_target_prop := by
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
  obtain ⟨m, hm, hb⟩ := fixed_parameter t n ht3 hcut
  refine ⟨m, hm, ?_⟩
  have hh := (le_max_right ((t : ℝ)^2) (20 * (t : ℝ)^4 / δ)).trans (hN.le.trans hNn)
  rw [div_le_iff₀ hδ] at hh
  have hi := mul_le_mul_of_nonneg_right htδ (Nat.cast_nonneg n)
  linarith only [hb, hh, hi]

end SquareCover
