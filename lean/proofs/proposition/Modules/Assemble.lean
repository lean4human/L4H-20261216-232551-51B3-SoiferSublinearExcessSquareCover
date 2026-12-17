import Strips

namespace SquareCover

structure Tile where
  a : ℝ
  b : ℝ
  c : ℝ
  s : ℝ

def Tile.covers (T : Tile) (x y : ℝ) : Prop :=
  insideUnit37327 T.a T.b T.c T.s x y

def Tile.transpose (T : Tile) : Tile := ⟨T.b, T.a, T.s, T.c⟩

def Tile.shiftY (T : Tile) (t : ℝ) : Tile := ⟨T.a, T.b + t, T.c, T.s⟩

private theorem Tile.transpose_covers (T : Tile) (x y : ℝ)
    (h : T.covers y x) : T.transpose.covers x y := by
  unfold Tile.covers Tile.transpose insideUnit37327 at *
  dsimp at *
  rwa [add_comm, show T.s * (y - T.a) - T.c * (x - T.b) =
    -(T.c * (x - T.b) - T.s * (y - T.a)) by ring, abs_neg]

private theorem Tile.shiftY_covers (T : Tile) (x y t : ℝ)
    (h : T.covers x (y - t)) : (T.shiftY t).covers x y := by
  unfold Tile.covers Tile.shiftY insideUnit37327 at *
  dsimp at *
  rwa [show y - (T.b + t) = y - t - T.b by ring]

private theorem grid_cell {x : ℝ} (hx : 0 ≤ x) {r : ℕ} (hr : 0 < r)
    (hxr : x ≤ r) : ∃ i : Fin r, |x - ((i.val : ℝ) + 1 / 2)| ≤ 1 / 2 := by
  rcases hxr.lt_or_eq with hlt | heq
  · exact unit_cell hx r hlt
  · refine ⟨⟨r - 1, by omega⟩, ?_⟩
    rw [heq, Nat.cast_sub (by omega : 1 ≤ r)]
    apply abs_le.mpr
    constructor <;> linarith

/-- Cover the lower-left grid and two full strips along the remaining arms. -/
theorem grid_and_strips {r k j : ℕ} {L c s : ℝ} (hr : 0 < r)
    (hc : 0 < c) (hs : 0 ≤ s) (hcs : c ^ 2 + s ^ 2 = 1)
    (hw : L - (r : ℝ) + s < k * c) (hj : c * L + s * (L - r) < j) :
    ∃ a b c' s' : Fin (r * r + (j * k + j * k)) → ℝ,
      cover37327 _ L a b c' s' := by
  let H := L - (r : ℝ)
  let tileGrid : Fin r × Fin r → Tile := fun (i,l) =>
    ⟨(i.val : ℝ) + 1 / 2, (l.val : ℝ) + 1 / 2, 1, 0⟩
  let tileStrip : Fin j × Fin k → Tile := fun (i,l) =>
    ⟨tileCenterX c s H k i l, (H - c * k) / 2 + c * ((l.val : ℝ) + 1 / 2), c, s⟩
  let I := (Fin r × Fin r) ⊕ ((Fin j × Fin k) ⊕ (Fin j × Fin k))
  let tiles : I → Tile := fun i =>
    match i with
    | .inl x => tileGrid x
    | .inr (.inl x) => (tileStrip x).shiftY r
    | .inr (.inr x) => ((tileStrip x).shiftY r).transpose
  let eqv : I ≃ Fin (r * r + (j * k + j * k)) :=
    (Equiv.sumCongr finProdFinEquiv
      ((Equiv.sumCongr finProdFinEquiv finProdFinEquiv).trans finSumFinEquiv)).trans finSumFinEquiv
  have hcover (x y : ℝ) (hx : 0 ≤ x) (hxL : x ≤ L) (hy : 0 ≤ y) (hyL : y ≤ L) :
      ∃ i, (tiles i).covers x y := by
    by_cases hyr : y ≤ r
    · by_cases hxr : x ≤ r
      · obtain ⟨i,hi⟩ := grid_cell hx hr hxr
        obtain ⟨l,hl⟩ := grid_cell hy hr hyr
        exact ⟨.inl (i,l), by simpa [tiles,tileGrid,Tile.covers,insideUnit37327] using And.intro hi hl⟩
      · obtain ⟨i,l,h⟩ := strip hc hs hcs hw hj hy hyL (by linarith : 0 ≤ x - r)
          (by linarith : x - r ≤ H)
        exact ⟨.inr (.inr (i,l)), Tile.transpose_covers _ _ _ (Tile.shiftY_covers _ _ _ _ h)⟩
    · obtain ⟨i,l,h⟩ := strip hc hs hcs hw hj hx hxL (by linarith : 0 ≤ y - r)
        (by linarith : y - r ≤ H)
      exact ⟨.inr (.inl (i,l)), Tile.shiftY_covers _ _ _ _ h⟩
  refine ⟨fun i => (tiles (eqv.symm i)).a, fun i => (tiles (eqv.symm i)).b,
    fun i => (tiles (eqv.symm i)).c, fun i => (tiles (eqv.symm i)).s, ?_, ?_⟩
  · intro i
    obtain ⟨v, rfl⟩ := eqv.surjective i
    change (tiles (eqv.symm (eqv v))).c ^ 2 + (tiles (eqv.symm (eqv v))).s ^ 2 = 1
    rw [eqv.symm_apply_apply]
    rcases v with g | t
    · rcases g with ⟨i, l⟩
      norm_num [tiles,tileGrid]
    · rcases t with ⟨i,l⟩ | ⟨i,l⟩
      · exact hcs
      · change s ^ 2 + c ^ 2 = 1
        simpa only [add_comm] using hcs
  · intro x y hx hxL hy hyL
    obtain ⟨i,hi⟩ := hcover x y hx hxL hy hyL
    refine ⟨eqv i, ?_⟩
    simpa only [eqv.symm_apply_apply, Tile.covers] using hi

end SquareCover
