import Canon.TangleGeneral.Higher.Proofs.Pairs.SeamBirth
import Canon.TangleGeneral.Values.Proofs.Exchange.Folds.MirroredTheory

/-!
# The seam from the mirrored mark

From the mark of the exchange with the first horizontal axis mirrored the seam moves to a mark
which reads the negative squares after mirroring: of the other sign on the square along that axis.
The mirrored mark puts the cubic in the step as the mark of the exchange does: with squares as
it stands, without squares since the cubic on a face of the corner is its own mirror image.

## Main results

* `TangleGeneral.Higher.isSeamPath_mirroredMark`: the seam may move between the mirrored marks.
* `TangleGeneral.Higher.allowsCubic_mirroredMark`, `allowsCubic_mirroredMark_zero`: **it allows
  the cubic.**
-/

open CategoryTheory Simplicial Opposite Set HigherBord
open CobordismLow.Local (pairIndex pairCorner)
open CobordismGeneral.Values (consIndex)
open TangleGeneral.Local (Sub)
open TangleGeneral.Values (axisFlip axisFlip_apply horizontalAxis labelledFace memberTangles
  memberStep exchangeMark mirroredMark mirrorFun cubicGrid cornerCubicHeight ModelTheory SolidGrid
  IsSolidModel)
open scoped unitInterval

noncomputable section

namespace TangleGeneral.Higher

/-- A mark with the horizontal axis of space mirrored in its covectors. -/
def Mark.mirrored {j n : ℕ} (v : Mark (j + 1) n) : Mark (j + 1) n :=
  (fun a ↦ axisFlip j (v.1 a), v.2)

variable {j m c : ℕ} {ε : Fin m → ℝ} (h : IsTailSigns ε c) {v : Mark (j + 1) (m + 1)}

/-- **The seam may move from the mirrored mark of the exchange** to a mark which reads the
negative squares after mirroring. -/
theorem isSeamPath_mirroredMark (hv : ReadsSquares c v.mirrored) :
    IsSeamPath h (mirroredMark j ε) v := by
  intro θ a
  obtain ⟨l, r, hl, hr, hr0, he⟩ := segment_readsSquares h hv θ a
  have hflip : ∀ u : Fin (m + 2) → ℝ,
      ∑ b, (Mark.segment (mirroredMark j ε) v θ).1 (a.castLE (by have := h.le; omega))
          (horizontalAxis j b) * u b =
        ∑ b, (Mark.segment (exchangeMark j ε) v.mirrored θ).1
          (a.castLE (by have := h.le; omega)) (horizontalAxis j b) * axisFlip 0 u b := fun u ↦ by
    refine Finset.sum_congr rfl fun b _ ↦ ?_
    have hb : ((horizontalAxis j b : Fin (j + 1 + (m + 2))) : ℕ) = j ↔ (b : ℕ) = 0 := by
      simp [horizontalAxis]
    simp only [Mark.segment, ContinuousMap.coe_mk, mirroredMark, exchangeMark, Mark.mirrored,
      Pi.add_apply, Pi.smul_apply, smul_eq_mul, Values.graphPoint_horizontalAxis, axisFlip_apply,
      hb]
    split_ifs <;> ring
  by_cases hi : ((squareAxis h a : Fin (m + 1)) : ℕ) = 0
  · refine ⟨l, -r, hl, by rwa [abs_neg], fun e ↦ by rw [hr0 e, neg_zero], fun u hu ↦ ?_⟩
    have e := (he (axisFlip 0 u)).symm.trans ((hflip u).symm.trans hu)
    rw [axisFlip_apply, axisFlip_apply, if_pos (by simpa using hi), if_neg (by simp)] at e
    linarith
  · refine ⟨l, r, hl, hr, hr0, fun u hu ↦ ?_⟩
    have e := (he (axisFlip 0 u)).symm.trans ((hflip u).symm.trans hu)
    rwa [axisFlip_apply, axisFlip_apply, if_neg (by simpa using hi), if_neg (by simp)] at e

/-- **The intervals of the cubic on a face are their own mirror image.** -/
theorem mirror_reindex_cubicGrid {J : (Fin 2 → SimplexCategory)ᵒᵖ} (f : op pairIndex ⟶ J) :
    (cubicGrid.reindex (seamVertices f)).mirror = cubicGrid.reindex (seamVertices f) := by
  have key : ∀ {H H' : SolidGrid ℝ ((consIndex (.mk 1) 2).obj J.unop)},
      H.lo = H'.lo → H.hi = H'.hi → H = H' := by
    rintro ⟨⟩ ⟨⟩ rfl rfl
    rfl
  refine key (funext fun r ↦ funext fun y ↦ funext fun p ↦ ?_)
    (funext fun r ↦ funext fun y ↦ funext fun p ↦ ?_)
  · rcases eq_or_ne r 0 with rfl | hr
    · change Fin 2 at y
      change -cubicGrid.hi 0 y.rev p = cubicGrid.lo 0 y p
      rw [(Values.cubicGrid_apply_zero _ p).2, (Values.cubicGrid_apply_zero _ p).1]
      fin_cases y <;> simp
    · simp [SolidGrid.mirror, hr]
  · rcases eq_or_ne r 0 with rfl | hr
    · change Fin 2 at y
      change -cubicGrid.lo 0 y.rev p = cubicGrid.hi 0 y p
      rw [(Values.cubicGrid_apply_zero _ p).2, (Values.cubicGrid_apply_zero _ p).1]
      fin_cases y <;> simp
    · simp [SolidGrid.mirror, hr]

/-- The height of the cubic is its own mirror image. -/
theorem mirrorFun_cornerCubicHeight : mirrorFun cornerCubicHeight = cornerCubicHeight := by
  funext z
  simp [mirrorFun, cornerCubicHeight, axisFlip_apply]

/-- **With squares the mirrored mark puts the cubic in the step two above the negative squares.** -/
theorem allowsCubic_mirroredMark {j m c : ℕ} {ε : Fin (m + 1) → ℝ} (h : IsTailSigns ε c) :
    AllowsCubic (j := j) h (mirroredMark j ε) := fun f hf ↦ by
  obtain ⟨-, hfm⟩ := ModelTheory.allows_ofTang_mirroredMark (j := j) (ε := ε)
    (S := memberStep j (m + 1) (c + 2)) (𝟙 _) h.abs_eq (monotone_markedPart (Nat.zero_le _))
    (by rw [h.negativeCount_eq])
  exact (Values.isShapeModel_cubic (ModelTheory.AllowsFolds.allowsMorse hfm) f hf).2

/-- **Mirrored values of the cubic are values of the cubic** with the same mark. -/
theorem exists_markedMember_mirror {j c : ℕ} {ε : Fin 0 → ℝ} (h : IsTailSigns ε c)
    {J : (Fin 2 → SimplexCategory)ᵒᵖ} (f : op pairIndex ⟶ J) {T : Sub (memberTangles j 0)}
    (hc : IsSolidModel (cubicGrid.reindex (seamVertices f)).mirror (mirrorFun cornerCubicHeight))
    (ha : ∀ L u, T.Mem ((Values.markedMember ε (mirroredMark j ε) hc h.abs_eq).app L u)) :
    ∃ hc' : IsSolidModel (cubicGrid.reindex (seamVertices f)) cornerCubicHeight,
      (∀ L u, T.Mem ((Values.markedMember ε (mirroredMark j ε) hc' h.abs_eq).app L u)) ∧
        (Values.markedMember ε (mirroredMark j ε) hc h.abs_eq).app (op ⦋0⦌) (fun _ ↦ (0 : ℝ)) =
          (Values.markedMember ε (mirroredMark j ε) hc' h.abs_eq).app (op ⦋0⦌)
            (fun _ ↦ (0 : ℝ)) := by
  revert hc
  rw [mirror_reindex_cubicGrid f, mirrorFun_cornerCubicHeight]
  exact fun hc ha ↦ ⟨hc, ha, rfl⟩

/-- **Without squares too.** -/
theorem allowsCubic_mirroredMark_zero {j c : ℕ} {ε : Fin 0 → ℝ} (h : IsTailSigns ε c) :
    AllowsCubic (j := j) h (mirroredMark j ε) := fun f hf ↦ by
  obtain ⟨-, hfm⟩ := ModelTheory.allows_mirror_ofTang (j := j) (ε := ε)
    (S := memberStep j 0 (c + 2)) (𝟙 _) h.abs_eq (monotone_markedPart (Nat.zero_le _))
    (by rw [h.negativeCount_eq])
  obtain ⟨hc', hmem⟩ :=
    (Values.isShapeModel_cubic (ModelTheory.AllowsFolds.allowsMorse hfm) f hf).2.2
  obtain ⟨hc, hmem', -⟩ := exists_markedMember_mirror h f hc' hmem
  exact ⟨hc, hmem'⟩

end TangleGeneral.Higher
