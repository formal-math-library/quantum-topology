import Canon.TangleGeneral.Higher.Proofs.Pairs.AxisPoints
import Canon.TangleGeneral.Higher.Proofs.Pairs.CubeCells
import Canon.TangleGeneral.Higher.Proofs.Pairs.FlatBirths

/-!
# The maps of the configurations of births

A family of flat birth members below the top axis, with a mark reading the rows, maps the
configuration of a pair into the middle of the step after the index of its axis, with one new
point.  On the long box it agrees with the start of any bend whose family starts at it.

## Main definitions

* `TangleGeneral.Higher.birthMap`: the map of a configuration.
* `TangleGeneral.Higher.birthCells`: **its map into the middle with one new point.**

## Main results

* `TangleGeneral.Higher.cellPathEnd_bendMap`: **the long box is the start of the bend.**
-/

open CategoryTheory MonoidalCategory Simplicial Opposite Set HigherBord HigherTangle
open CobordismLow.Local (upperLeftVertices)
open CobordismGeneral
open CobordismGeneral.Generation (cubeIndex cubePairIndex cubeBox cubeRegion cubeCell_le
  cubeLong_le prefixGrid_cubeBox_last zero_mem_prefixGrid_cubeBox)
open TangleGeneral.Generation (pairIntervals)
open TangleGeneral.Continuous (constMark markedSub markedTangles)
open TangleGeneral.Labels (baseMap)
open TangleGeneral.Values (shape shapeMap corepToRepresentable)

noncomputable section

namespace TangleGeneral.Higher

variable {l : ℕ}

/-- The critical points of the profile of a configuration are one and minus one. -/
theorem eq_or_eq_of_deriv_pairAxisProfile {σ : Fin (l + 1) → ℝ} {X : ℝ}
    (hd : deriv (fun x ↦ pairAxisProfile true (fun _ ↦ 0) (x, σ)) X = 0) : X = 1 ∨ X = -1 := by
  rw [(deriv_pairAxisProfile true (fun _ ↦ 0) σ X).1] at hd
  simp [Generation.chirality] at hd
  exact sq_eq_one_iff.1 (by linarith)

/-- At a critical point the profile of a configuration is not flat. -/
theorem deriv_deriv_pairAxisProfile_ne_zero {σ : Fin (l + 1) → ℝ} {X : ℝ}
    (hd : deriv (fun x ↦ pairAxisProfile true (fun _ ↦ 0) (x, σ)) X = 0) :
    deriv (deriv fun x ↦ pairAxisProfile true (fun _ ↦ 0) (x, σ)) X ≠ 0 := by
  rw [(deriv_pairAxisProfile true (fun _ ↦ 0) σ X).2.1]
  rcases eq_or_eq_of_deriv_pairAxisProfile hd with rfl | rfl <;> simp [Generation.chirality]

/-- The concave critical point of the profile of a configuration. -/
theorem pairAxisProfile_concave (σ : Fin (l + 1) → ℝ) :
    deriv (fun x ↦ pairAxisProfile true (fun _ ↦ 0) (x, σ)) (-1) = 0 ∧
      deriv (deriv fun x ↦ pairAxisProfile true (fun _ ↦ 0) (x, σ)) (-1) < 0 ∧
      pairAxisProfile true (fun _ ↦ 0) (-1, σ) = 1 ∧
      ∀ X, deriv (fun x ↦ pairAxisProfile true (fun _ ↦ 0) (x, σ)) X = 0 →
        deriv (deriv fun x ↦ pairAxisProfile true (fun _ ↦ 0) (x, σ)) X < 0 → X = -1 := by
  have h := pairAxisProfile_start (c := true) (T := fun _ ↦ (0 : ℝ)) (σ := σ) rfl
  simp only [Generation.chirality, ↓reduceIte] at h
  refine ⟨h.1, h.2, by norm_num [pairAxisProfile, Generation.chirality,
    CobordismLow.Sites.pairProfile], fun X hd hd' ↦ ?_⟩
  rw [(deriv_pairAxisProfile true (fun _ ↦ 0) σ X).2.1] at hd'
  rcases eq_or_eq_of_deriv_pairAxisProfile hd with rfl | rfl
  · norm_num [Generation.chirality] at hd'
  · rfl

/-- **The upper left box holds the point over the concave critical point.** -/
theorem axisPoint_mem_upperLeft (j : ℕ) (s : ExtSimplex l) :
    (axisPoint j (-1) 1, s) ∈ boxFamily (pairIntervals
      (show cubeIndex (j + 2) ⟶ cubePairIndex j from
        fun i ↦ SimplexCategory.Hom.mk (cubeBox j upperLeftVertices i).toOrderHom) l) := by
  let D := CobordismLow.Sites.pairGrid PUnit.{1}
  rw [axisPoint_mem_boxFamily_iff]
  refine ⟨fun i hi ↦ zero_mem_prefixGrid_cubeBox D upperLeftVertices j i hi PUnit.unit, ?_, ?_⟩
  · have h₀ := prefixGrid_cubeBox_last D upperLeftVertices j (Fin.last j).castSucc 0 rfl
    exact ⟨((DFunLike.congr_fun (h₀ 0).1 PUnit.unit).trans
        (show D.lo 0 (upperLeftVertices 0 0) PUnit.unit = -4 from rfl)).trans_lt (by norm_num),
      lt_of_lt_of_eq (show (-1 : ℝ) < -1 / 64 by norm_num) ((DFunLike.congr_fun (h₀ 1).2
        PUnit.unit).trans (show D.hi 0 (upperLeftVertices 0 1) PUnit.unit = -1 / 64 from rfl)).symm⟩
  · have h₀ := prefixGrid_cubeBox_last D upperLeftVertices j (Fin.last (j + 1)) 1 rfl
    exact ⟨((DFunLike.congr_fun (h₀ 0).1 PUnit.unit).trans
        (show D.lo 1 (upperLeftVertices 1 0) PUnit.unit = 1 / 16 from rfl)).trans_lt (by norm_num),
      lt_of_lt_of_eq (show (1 : ℝ) < 3 by norm_num) ((DFunLike.congr_fun (h₀ 1).2
        PUnit.unit).trans (show D.hi 1 (upperLeftVertices 1 1) PUnit.unit = 3 from rfl)).symm⟩

variable {k m : ℕ} {S : SSet.{0}} (E : MemberFamily k (m + 1) S) {p : Fin (m + 2)}
  (hE : ∀ {L : SimplexCategoryᵒᵖ} (z : S.obj L),
    (E.member z).IsFlatBirth p (pairAxisProfile true fun _ ↦ 0))
  (v : Mark k (m + 1))

include hE

/-- **The map of a configuration of flat births**, with a mark. -/
def birthMap :
    (shape (cubeRegion (k + m))).toDiagram ⋙ tensorRight S ⟶
      markedTangles (k := k) (n := m + 2) (baseMap 0 k (m + 2)) (Mark k (m + 1)) :=
  E.toTang (J := pairIntervals (𝟙 (cubePairIndex (k + m)))) (fun _ _ ↦ rfl)
      (isPlacedOver_pairIntervals le_rfl E hE) ≫
    constMark k (m + 2) v

section Middle

variable (hp : (p : ℕ) ≤ m) (hv : ReadsRows p v)

include hp hv

variable {R : ∀ {K : (Fin (k + (m + 2)) → SimplexCategory)ᵒᵖ} {L : SimplexCategoryᵒᵖ},
    ((markedTangles (baseMap 0 k (m + 2)) (Mark k (m + 1))).obj K).obj L → Prop}
  (hR : (newMarking (baseMap 0 k (m + 2))
    (filtrationCondition k (m + 1) ((p : ℕ) + 1))).IsCentreCondition R)
  (hRv : ∀ {K : (Fin (k + (m + 2)) → SimplexCategory)ᵒᵖ} {L : SimplexCategoryᵒᵖ}
    (z : (((shape (cubeRegion (k + m))).toDiagram ⋙ tensorRight S).obj K).obj L),
    R (((birthMap E hE v).app K).app L z))

/-- **The map of a configuration into the middle with one new point.** -/
def birthCells :
    (shape (cubeRegion (k + m))).toDiagram ⋙ tensorRight S ⟶
      (oneNewSub (baseMap 0 k (m + 2)) (middleCondition k (m + 1) ((p : ℕ) + 1)) hR).toDiagram :=
  Local.Sub.lift (birthMap E hE v) _ fun z ↦
    (hE z.2).mem_oneNewSub (contDiff_pairAxisProfile true contDiff_const)
      (ContinuousMap.const _ v) _ (isPairPlaced_pairIntervals z.1.1.unop z.1.2)
      (fun s ↦ (hE z.2).readsBasis_of_readsRows hp hv s)
      (fun _ _ hd ↦ deriv_deriv_pairAxisProfile_ne_zero hd) (X₀ := -1) (h₀ := 1)
      (fun s ↦ pairAxisProfile_concave s.1) (fun _ _ hb ↦ hb) hR (hRv z)

end Middle

variable (F : MemberFamily k (m + 1) (S ⊗ Δ[1]))
  (hF : ∀ {L : SimplexCategoryᵒᵖ} (y : (S ⊗ Δ[1] : SSet.{0}).obj L),
    (F.member y).IsFlatBirth p (pairAxisProfile true (bendTime y)))

include hF

/-- **The long box is the start of the bend**, when its family starts at that of the
configuration. -/
theorem cellPathEnd_bendMap (hstart : ∀ {L : SimplexCategoryᵒᵖ} (u : S.obj L),
      (F.member ((SSet.ι₀ : S ⟶ S ⊗ Δ[1]).app L u)).SameOn (E.member u)) :
    cellPathEnd (cubeIndex (k + m + 2)) SSet.ι₀ ≫ bendMap F hF v =
      Functor.whiskerRight (longCell (k + m) ≫ shapeMap (cubeLong_le (k + m))) (tensorRight S) ≫
        birthMap E hE v := by
  ext K L ⟨g, u⟩
  exact congrArg (((constMark k (m + 2) v).app K).app L)
    ((hstart u).tangle_eq (funext fun _ ↦ rfl) _ _)

end TangleGeneral.Higher
