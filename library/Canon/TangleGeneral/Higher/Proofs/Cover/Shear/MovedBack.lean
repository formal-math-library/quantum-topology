import Canon.TangleGeneral.Higher.Proofs.Cover.Shear.MovedGood

/-!
# Shifting back shifted tangles

At a shifted point the differential of the inverse shift is the inverse shear, so it gives back
the mark before the shift.  So the differentials of the inverse shift bring the marked points of a
shifted tangle into given slope classes exactly when the tangle before lies in their meet.

## Main results

* `TangleGeneral.Higher.IsShift.coordShearMatrix_shiftBack`: the inverse shear.
* `TangleGeneral.Higher.IsShift.forall_isShearGood_shiftBack_iff`: **the meets seen from the
  shifted tangle.**
-/

open CategoryTheory Opposite Set Filter Matrix Canon.Bordism HigherBord
open TangleGeneral.Continuous
open TangleGeneral.Labels (LabelledSimplex pathStart)

attribute [local instance] RealGrassmannian.topology

noncomputable section

namespace TangleGeneral.Higher

variable {k n j : ℕ} {c : Fin (k + n)}

namespace IsShift

section Point

variable {l : ℕ} {K : Fin (k + (n + 1)) → ℕ} {I : ∀ i, IntSimplex (K i) l}
  {W : (Fin (k + (n + 1)) → ℝ) × ExtSimplex l → ℝ} (hW : IsShift I c.castSucc W)
include hW

/-- **The inverse shift shears inversely** at the shifted point. -/
theorem coordShearMatrix_shiftBack (s : ExtSimplex l) (y : Fin (k + (n + 1)) → ℝ) :
    coordShearMatrix c
        (shiftCovector (shiftBack c.castSucc W) s (shiftPoint c.castSucc W s y)) =
      (coordShearMatrix c (shiftCovector W s y))⁻¹ :=
  Matrix.ext_of_mulVec_single fun _ ↦
    (hW.isShift_shiftBack.fderiv_shiftPoint_apply s _ _).symm.trans
      (fderiv_inverse_eq (hW.contDiff_shiftPoint s) (hW.isShift_shiftBack.contDiff_shiftPoint s)
        (hW.shiftPoint_shiftBack s)
        (isUnit_coordShearMatrix (hW.neg_one_lt_shiftCovector s y))
        (hW.fderiv_shiftPoint_apply s y) _)

/-- It gives back the mark. -/
theorem pushMatrix_shiftBack (s : ExtSimplex l) (y : Fin (k + (n + 1)) → ℝ) (w : Mark k n) :
    (w.pushMatrix (coordShearMatrix c (shiftCovector W s y))).pushMatrix (coordShearMatrix c
        (shiftCovector (shiftBack c.castSucc W) s (shiftPoint c.castSucc W s y))) = w := by
  rw [hW.coordShearMatrix_shiftBack]
  exact Mark.pushMatrix_inv (isUnit_coordShearMatrix (hW.neg_one_lt_shiftCovector s y)) w

/-- **The meets seen from a shifted point.** -/
theorem forall_isShearGood_shiftBack_point_iff {g : ℕ → Matrix (Fin (k + n)) (Fin (k + n)) ℝ}
    {v : Finset ℕ} (U : Set (Canon.Bordism.Ambient (k + (n + 1))))
    (e : Canon.Bordism.Ambient (k + (n + 1))) (w : Mark k n) (s : ExtSimplex l) :
    (∀ i ∈ v, IsShearGood (g i) j c
        (shiftCovector (shiftBack c.castSucc W) s (shiftPoint c.castSucc W s e.2))
        (changeTimes (shiftPoint c.castSucc W s) '' U)
        (changeTimes (shiftPoint c.castSucc W s) e)
        (w.pushMatrix (coordShearMatrix c (shiftCovector W s e.2)))) ↔
      (slopeMeet k n g j v).Good U e w := by
  refine (hW.isShift_shiftBack.good_joinMeet_shiftPoint_iff s
    (e := changeTimes (shiftPoint c.castSucc W s) e)).symm.trans ?_
  have h : ∀ e, changeTimes (shiftPoint c.castSucc (shiftBack c.castSucc W) s)
      (changeTimes (shiftPoint c.castSucc W s) e) = e :=
    fun e ↦ Prod.ext rfl (hW.shiftPoint_shiftBack s e.2)
  have hU := ((Set.image_image ..).trans (Set.image_congr fun x _ ↦ h x)).trans U.image_id'
  exact iff_of_eq (congr (congr (congrArg (slopeMeet k n g j v).Good hU) (h e))
    (hW.pushMatrix_shiftBack s e.2 w))

end Point

variable {X : Type} [TopologicalSpace X] {π : C(X, Plane k (n + 1))}
  {K : (Fin (k + (n + 1)) → SimplexCategory)ᵒᵖ} {L : SimplexCategoryᵒᵖ}
  (σ τ : LabelledSimplex (r := 0) (pathStart (markProj π (Mark k n))) (fun i ↦ (K.unop i).len)
    L.unop.len)
  {W : (Fin (k + (n + 1)) → ℝ) × ExtSimplex L.unop.len → ℝ} (hW : IsShift σ.I c.castSucc W)
  (hU : ∀ s, (simplexMembers τ s).base.union =
    changeTimes (shiftPoint c.castSucc W s) '' (simplexMembers σ s).base.union)
  (hl : ∀ s e z, (simplexMembers σ s).label e = some z → ∃ z',
    (simplexMembers τ s).label (changeTimes (shiftPoint c.castSucc W s) e) = some z' ∧
      z'.1.1.2 = z.1.1.2.pushMatrix (coordShearMatrix c (shiftCovector W s e.2)))
include hW hU hl

/-- **The meets seen from the shifted tangle**: the inverse shift brings its marked points into
the classes exactly when the tangle before lies in their meet. -/
theorem forall_isShearGood_shiftBack_iff {g : ℕ → Matrix (Fin (k + n)) (Fin (k + n)) ℝ}
    {v : Finset ℕ} :
    (∀ s e' z', (simplexMembers τ s).label e' = some z' → ∀ i ∈ v,
        IsShearGood (g i) j c (shiftCovector (shiftBack c.castSucc W) s e'.2)
          (simplexMembers τ s).base.union e' z'.1.1.2) ↔
      (markedSub (slopeMeet k n g j v) π).Mem (K := K) (l := L) σ := by
  refine ⟨fun h s e z hz ↦ ?_, fun h s e' z' hz' ↦ ?_⟩
  · obtain ⟨z', hz', hv⟩ := hl s e z hz
    have := h s _ _ hz'
    rw [hU, hv] at this
    exact (hW.forall_isShearGood_shiftBack_point_iff _ e _ s).1 this
  · have he' : e' ∈ (simplexMembers τ s).base.union :=
      (isTangFamily_simplexMembers τ).mem_union hz'
    rw [hU] at he'
    obtain ⟨e, he, rfl⟩ := he'
    have hz := label_simplexMembers_of_mem σ he
    obtain ⟨z'', hz'', hv⟩ := hl s e _ hz
    obtain rfl := Option.some_injective _ (hz'.symm.trans hz'')
    rw [hU, hv]
    exact (hW.forall_isShearGood_shiftBack_point_iff _ e _ s).2 (h s e _ hz)

end IsShift

end TangleGeneral.Higher
