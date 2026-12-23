import Canon.Lemmas.Tangle.Higher.VerticalFibre
import Canon.TangleGeneral.Higher.Proofs.Cap.Local
import Canon.TangleGeneral.Higher.Proofs.Cap.Persistence
import Canon.TangleGeneral.Higher.Proofs.Cap.StableMinima
import Canon.TangleGeneral.Higher.Proofs.Cap.Turns
import Canon.TangleGeneral.Higher.Proofs.Models.Regular
import Canon.TangleGeneral.Higher.Proofs.Slots.Reading

/-!
# The step of the caps and its reading

Among marked tangles of the first step the class with one lowest horizontal point in each member
contains those without horizontal points and is a centred step over them.
Over the base plane the framing at a horizontal point is a turn of planes, continuous in the
point and natural, and reads the new families of the step.

## Main definitions

* `TangleGeneral.Higher.capTurnValue k n`: the turns at the horizontal points.

## Main results

* `TangleGeneral.Higher.isCentredStep_oneMinimumSub`: the centred step.
-/

open CategoryTheory Simplicial Opposite Set Canon.Bordism HigherBord HigherTangle
open TangleGeneral.Continuous (Plane markedTangles markedSub markProj markedSub_mono markedCutModel
  isFamily_markedCutModel_iff isMarkedFamily_iff simplexMembers isTangFamily_simplexMembers
  forgetMarks)
open TangleGeneral.Labels (LabelledSimplex Labelled pathStart baseMap)
open TangleGeneral.Generation (IsHorizontalIn IsExtremumIn)
open TangleGeneral.Local (Sub IsLocal)

attribute [local instance] RealGrassmannian.topology

noncomputable section

namespace TangleGeneral.Higher

variable {k n : ℕ} {X : Type} [TopologicalSpace X] {π : C(X, Plane k (n + 1))}

/-- The tangles without horizontal points are in the class of one lowest horizontal point. -/
theorem unmarked_le_oneMinimumSub :
    (horizontalMarking (pathStart (markProj π (Mark k n)))).unmarked ≤ oneMinimumSub π := by
  intro J m z hz
  refine ⟨?_, fun s e he ↦ absurd he.1 fun hh ↦ ?_⟩
  · have h0 : (markedSub (filtrationCondition k n 0) π).Mem z := by
      rw [markedSub_filtrationCondition_zero]
      exact hz
    exact markedSub_mono (fun h ↦ filtrationCondition_mono h) z h0
  · obtain ⟨he0, hmem, hhor⟩ := (isHorizontalIn_stableTuple_iff (k := k + n)
      (z : LabelledSimplex (r := 0) (pathStart (markProj π (Mark k n))) (fun i ↦ (J.unop i).len)
        m.unop.len).toPBordSimplex s).1 hh
    exact hz _ s ⟨hmem, hhor⟩

/-- **The class of one lowest horizontal point is a centred step.** -/
theorem isCentredStep_oneMinimumSub (π : C(X, Plane k (n + 1))) :
    IsCentredStep (horizontalMarking (pathStart (markProj π (Mark k n)))) (oneMinimumSub π) := by
  refine isCentredStep_of_le_markedSub oneMinimumSub_le unmarked_le_oneMinimumSub
    fun {J m} z hz y y' s hy hy' ↦ ?_
  let z' : LabelledSimplex (r := 0) (pathStart (markProj π (Mark k n))) (fun i ↦ (J.unop i).len)
    m.unop.len := z
  have hv : (markedCutModel (filtrationCondition k n 1) π).IsFamily (simplexMembers z') :=
    isFamily_markedCutModel_iff.2 (isMarkedFamily_iff.2 ⟨isTangFamily_simplexMembers z', hz.1⟩)
  exact isPoint_unique_of_hasOneExtremum z (hz.2 s)
    (fun e he ↦ isExtremumIn_one_of_step_one hv he) hy hy'

/-- A point with horizontal vertical space as a horizontal point of framed tangles. -/
def horizontalPointOf {l : ℕ} {K : Fin (k + (n + 1)) → ℕ} (σ : TangSimplex 0 k (n + 1) K l)
    (y : Fin (k + (n + 1)) → ℝ) (s : ExtSimplex l)
    (h : (((0 : Fin 0 → ℝ), y, s) : Total 0 (k + (n + 1)) l) ∈ σ.M ∧
      ∀ v ∈ verticalSpace σ.M ((0 : Fin 0 → ℝ), y, s), v.2 (Fin.last (k + n)) = 0) :
    HorizontalPoint σ :=
  ⟨⟨(euclid 0 (k + (n + 1)) ((0 : Fin 0 → ℝ), y), s), euclid_mem_fibre h.1⟩, fun v hv ↦ by
    rw [σ.tangentSpace_fibre_eq h.1] at hv
    obtain ⟨u, hu, rfl⟩ := hv
    exact h.2 u hu⟩

variable (k n) in
/-- The marked tangle forgotten to a framed one. -/
def framedOf {J : (Fin (k + (n + 1)) → SimplexCategory)ᵒᵖ} {m : SimplexCategoryᵒᵖ}
    (z : ((markedTangles (baseMap 0 k (n + 1)) (Mark k n)).obj J).obj m) :
    TangSimplex 0 k (n + 1) (fun i ↦ (J.unop i).len) m.unop.len :=
  ((forgetMarks k (n + 1) (Mark k n)).app J).app m z

variable (k n) in
/-- **The turns at the horizontal points** of marked tangles over the base plane. -/
def capTurnValue : (horizontalMarking (pathStart (markProj (baseMap 0 k (n + 1)) (Mark k n)))
    ).PointValue (CapTurn k n) where
  value z := (capTurnAt (framedOf k n z)).comp
    ⟨fun p ↦ horizontalPointOf (framedOf k n z) p.1.1 p.1.2 p.2,
      (Continuous.subtype_mk (((euclid 0 (k + (n + 1))).continuous.comp
        (continuous_const.prodMk (continuous_fst.comp continuous_subtype_val))).prodMk
          (continuous_snd.comp continuous_subtype_val)) _).subtype_mk _⟩
  value_map _ _ _ _ _ := rfl
  value_app _ _ _ _ _ _ := rfl

end TangleGeneral.Higher
