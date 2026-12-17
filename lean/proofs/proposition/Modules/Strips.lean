import Mathlib
import Target

-- Alexander Soifer established the sublinear excess estimate in JCTA 113 (2006).
-- DOI 10.1016/j.jcta.2005.08.005. The proof uses a grid and two strips of tilted rows.
-- These Lean modules use an explicit choice of row length and rotation.

namespace SquareCover

/-- A nonnegative coordinate belongs to a closed unit cell of the grid. -/
theorem unit_cell {x : ℝ} (hx : 0 ≤ x) (j : ℕ) (hj : x < j) :
    ∃ i : Fin j, |x - ((i.val : ℝ) + 1 / 2)| ≤ 1 / 2 := by
  let f := ⌊x⌋₊
  refine ⟨⟨f, (Nat.floor_lt hx).mpr hj⟩, abs_le.mpr ⟨?_, ?_⟩⟩
  · linarith only [Nat.floor_le hx]
  · linarith only [Nat.lt_floor_add_one x]

/-- The squares of a rotated row fill the entire rotated rectangle. -/
theorem row {k : ℕ} {a b c s x y : ℝ}
    (hu : |c * (x - a) + s * (y - b)| ≤ 1 / 2)
    (hv : 0 ≤ c * (y - b) - s * (x - a))
    (hvk : c * (y - b) - s * (x - a) < k)
    (hcs : c ^ 2 + s ^ 2 = 1) :
    ∃ j : Fin k, insideUnit37327
      (a - s * ((j.val : ℝ) + 1 / 2))
      (b + c * ((j.val : ℝ) + 1 / 2)) c s x y := by
  obtain ⟨j,hj⟩ := unit_cell hv k hvk
  refine ⟨j, ?_, ?_⟩
  · convert hu using 2
    ring
  · convert hj using 2
    linear_combination -((j.val : ℝ) + 1 / 2) * hcs

noncomputable def tileCenterX (c s H : ℝ) (k i j : ℕ) : ℝ :=
  ((i : ℝ) + 1 / 2 - s * ((H - c * k) / 2)) / c -
    s * ((j : ℝ) + 1 / 2)

/-- Parallel tilted rows cover a strip whenever its height fits their length. -/
theorem strip {c s H L : ℝ} {j k : ℕ} (hc : 0 < c) (hs : 0 ≤ s)
    (hcs : c ^ 2 + s ^ 2 = 1) (hw : H + s < k * c)
    (hJ : c * L + s * H < j)
    {x y : ℝ} (hx0 : 0 ≤ x) (hxL : x ≤ L) (hy0 : 0 ≤ y) (hyH : y ≤ H) :
    ∃ (i : Fin j) (l : Fin k), insideUnit37327
      (tileCenterX c s H k i l)
      ((H - c * k) / 2 + c * ((l.val : ℝ) + 1 / 2)) c s x y := by
  have hq : 0 ≤ c * x + s * y := by positivity
  have hq' : c * x + s * y < j :=
    lt_of_le_of_lt (add_le_add (mul_le_mul_of_nonneg_left hxL hc.le)
      (mul_le_mul_of_nonneg_left hyH hs)) hJ
  obtain ⟨i, hi⟩ := unit_cell hq j hq'
  let b := (H - c * k) / 2
  let a := ((i.val : ℝ) + 1 / 2 - s * b) / c
  have hU : c * (x - a) + s * (y - b) =
      c * x + s * y - ((i.val : ℝ) + 1 / 2) := by
    dsimp [a]
    field_simp
    ring
  let u := c * (x - a) + s * (y - b)
  let v := c * (y - b) - s * (x - a)
  have huv : c * v = y - b - s * u := by
    dsimp [v,u]
    linear_combination (y - b) * hcs
  have hu : |u| ≤ 1 / 2 := by simpa only [u, hU] using hi
  obtain ⟨hul, huh⟩ := abs_le.mp hu
  have hv0 : 0 ≤ v := by
    apply nonneg_of_mul_nonneg_right _ hc
    rw [huv]
    have hprod := mul_le_mul_of_nonneg_left huh hs
    dsimp [b]
    linarith only [hprod, hw, hy0]
  have hvk : v < k := by
    apply (mul_lt_mul_iff_right₀ hc).mp
    rw [huv]
    have hprod := mul_le_mul_of_nonneg_left hul hs
    dsimp [b]
    linarith only [hprod, hw, hyH]
  obtain ⟨l, hl⟩ := row hu hv0 hvk hcs
  exact ⟨i, l, hl⟩

end SquareCover
