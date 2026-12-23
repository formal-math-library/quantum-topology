import Canon.TangleGeneral.FramedFunctions.Proofs.TangFamily
import Canon.TangleGeneral.FramedFunctions.Proofs.FrameLabels
import Canon.TangleGeneral.Labels.Proofs.LabelModel
import Canon.TangleGeneral.Local.Proofs.Subdiagram

/-!
# Tangles with completed data in every dimension

The labels with a change of frames are read at every point of a tangle of dimension `n + 1` as a
frame of the tangent space with a label, and the last time as a function with critical data in
that frame.  A condition on the data depends only on the member near the point, so the families
with all data allowed form a subdiagram of the cut model of labelled tangles.  It carries the
completed data, which deform every family; the filtration by the index is taken on marks.

## Main definitions

* `TangleGeneral.Higher.frameModel k n L`: the labelled tangles with frames and labels in `L`.
* `TangleGeneral.Higher.dataSub k Q`: the families with all data allowed by `Q`.

## Main results

* `TangleGeneral.Higher.isWeakEquivalence_dataSub_ι`: deformations into a condition give weak
  equivalences at every level.
-/

open CategoryTheory Set Filter Canon.Bordism HigherBord CobordismGeneral
open TangleGeneral.Labels (PathSpace labelModel regridLabels)
open TangleGeneral.Excision (timesInside isOpen_timesInside)
open scoped Topology

noncomputable section

namespace TangleGeneral.FramedFunctions

variable {e n : ℕ} {L : Type} {Q : CriticalData (n + 1) L → Prop}

/-- Allowed data only depend on the set near the point. -/
theorem HasDataAt.congr_nhds {S S' : Set (Canon.Bordism.Ambient (n + 1))}
    {x : Canon.Bordism.Ambient (n + 1)} {v : (Fin (n + 1) → Canon.Bordism.Ambient (n + 1)) × L}
    (h : ∀ᶠ y in 𝓝 x, y ∈ S' → y ∈ S) (hd : HasDataAt Q S x v) : HasDataAt Q S' x v :=
  fun c hc hcrit ↦ hd c { hc with
    eventually_mem := by
      filter_upwards [hc.continuousAt.tendsto.eventually (hc.apply_zero.symm ▸ h),
        hc.eventually_mem] with ξ hξ hξ'
      exact hξ hξ' } hcrit

variable [TopologicalSpace L] {U U' : Set (Canon.Bordism.Ambient (e + (n + 1)))}
  {p : Canon.Bordism.Ambient (e + (n + 1))} {z : PathSpace (frameLabelPlane e n L)}

/-- The labels with allowed data only depend on the member near the point. -/
theorem HasFrameDataAt.congr_nhds (h : ∀ᶠ y in 𝓝 p, y ∈ U' → y ∈ U)
    (hd : HasFrameDataAt Q U p z) : HasFrameDataAt Q U' p z := by
  refine HasDataAt.congr_nhds ?_ hd
  let T := prependTimesEquiv e (n + 1)
  filter_upwards [(T.symm.continuous.tendsto' (T p) p (T.symm_apply_apply p)).eventually h]
    with y hy
  rintro ⟨x, hx, rfl⟩
  rw [T.symm_apply_apply] at hy
  exact ⟨x, hy hx, rfl⟩

/-- New intervals keep the members with all data allowed. -/
theorem IsGoodMember.regridLabels {K K' : Fin (e + (n + 1)) → ℕ}
    {μ : Continuous.TangMember (frameLabelPlane e n L) K}
    (h : IsGoodMember (HasFrameDataAt Q) μ) (lo hi : ∀ i, Fin (K' i + 1) → ℝ) :
    IsGoodMember (HasFrameDataAt Q) (regridLabels lo hi μ) := by
  intro p hp z hz
  change p ∈ (Excision.regridMember lo hi μ.base).union at hp
  rw [Labels.union_regridMember] at hp
  rw [Labels.label_regridLabels_of_mem _ hp.2] at hz
  refine (h p hp.1 z hz).congr_nhds ?_
  show ∀ᶠ y in 𝓝 p, y ∈ (Excision.regridMember lo hi μ.base).union → y ∈ μ.base.union
  rw [Labels.union_regridMember]
  exact .of_forall fun _ hy ↦ hy.1

end TangleGeneral.FramedFunctions

namespace TangleGeneral.Higher

open TangleGeneral.FramedFunctions TangleGeneral.Continuous

variable {k n : ℕ} {L : Type} [TopologicalSpace L] {Q : CriticalData (n + 1) L → Prop}

/-- The labelled tangles of dimension `n + 1` with frames and labels in `L`, as a diagram. -/
abbrev frameModel (k n : ℕ) (L : Type) [TopologicalSpace L] : Local.Diagram (k + (n + 1)) :=
  (labelModel (frameLabelPlane k n L)).diagram

/-- The families of labelled tangles in which all critical points have allowed data. -/
def dataSub (k : ℕ) (Q : CriticalData (n + 1) L → Prop) : Local.Sub (frameModel k n L) :=
  Local.Sub.ofMem
    (fun {d l} (v : ((labelModel (frameLabelPlane k n L)).level fun i ↦ (d.unop i).len).obj l) ↦
      ∀ s, IsGoodMember (HasFrameDataAt Q) (v.1 s))
    (fun _ _ h _ ↦ h _) fun {_ _} _ {_} _ h s ↦ (h s).regridLabels _ _

/-- Where families deform into a condition, the families with allowed data include at every level
by a weak equivalence. -/
theorem isWeakEquivalence_dataSub_ι (hQ : HasTrackedDeformations k Q)
    (d : (Fin (k + (n + 1)) → SimplexCategory)ᵒᵖ) :
    Canon.IsWeakEquivalence ((dataSub k Q).ι.app d) :=
  isWeakEquivalence_goodMembers_ι (K := fun i ↦ (d.unop i).len) (frameLabelReading Q) hQ

end TangleGeneral.Higher
