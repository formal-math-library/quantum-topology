import Mathlib.Data.Set.Card
import Mathlib.Topology.Compactness.Compact
import Mathlib.Topology.IsLocalHomeomorph
import Mathlib.Topology.Separation.Hausdorff

/-!
# Counting the sheets of an open set with compact closure

Over a point that is no image of the frontier of an open set with compact closure, a local
homeomorphism has finitely many points of the open set, and as many over each point nearby.

## Main results

* `IsLocalHomeomorph.finite_fiber_inter`
* `IsLocalHomeomorph.eventually_ncard_fiber_eq`
-/

noncomputable section

open Set Topology Filter

namespace IsLocalHomeomorph

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] [T2Space X] [T2Space Y]
  {p : X → Y}

omit [T2Space X] in
/-- A local homeomorphism has finitely many points of a compact set over each point. -/
theorem finite_fiber_inter (hp : IsLocalHomeomorph p) {K : Set X} (hK : IsCompact K) (y : Y) :
    (p ⁻¹' {y} ∩ K).Finite := by
  refine (hK.inter_left ((isClosed_singleton).preimage hp.continuous)).finite ?_
  refine isDiscrete_iff_forall_exists_isOpen.2 fun x hx => ?_
  obtain ⟨e, hxe, rfl⟩ := hp x
  refine ⟨e.source, e.open_source, Subset.antisymm (fun z hz => ?_) ?_⟩
  · exact e.injOn hz.1 hxe (hz.2.1.trans hx.1.symm)
  · exact singleton_subset_iff.2 ⟨hxe, hx⟩

/-- Over a point off the image of the frontier of an open set with compact closure, the number of
points of the set is locally constant. -/
theorem eventually_ncard_fiber_eq (hp : IsLocalHomeomorph p) {D : Set X} (hD : IsOpen D)
    (hc : IsCompact (closure D)) {y : Y} (hy : ∀ x ∈ closure D, p x = y → x ∈ D) :
    ∀ᶠ z in 𝓝 y, (p ⁻¹' {z} ∩ D).ncard = (p ⁻¹' {y} ∩ D).ncard := by
  classical
  have hF : (p ⁻¹' {y} ∩ D).Finite :=
    (hp.finite_fiber_inter hc y).subset (inter_subset_inter_right _ subset_closure)
  obtain ⟨U, hU, hdisj⟩ := hF.t2_separation
  have hW : ∀ x, ∃ V, IsOpen V ∧ x ∈ V ∧ InjOn p V ∧
      (x ∈ p ⁻¹' {y} ∩ D → V ⊆ U x ∩ D) := fun x => by
    obtain ⟨e, hxe, rfl⟩ := hp x
    by_cases hx : x ∈ e ⁻¹' {y} ∩ D
    · exact ⟨e.source ∩ (U x ∩ D), e.open_source.inter ((hU x).2.inter hD),
        ⟨hxe, (hU x).1, hx.2⟩, e.injOn.mono inter_subset_left, fun _ => inter_subset_right⟩
    · exact ⟨e.source, e.open_source, hxe, e.injOn, fun h => absurd h hx⟩
  choose V hV hxV hVi hVU using hW
  set R := closure D \ ⋃ x ∈ p ⁻¹' {y} ∩ D, V x
  have hR : IsCompact R :=
    hc.diff (isOpen_biUnion fun x _ => hV x)
  have hyR : y ∉ p '' R := fun ⟨x, hx, hxy⟩ =>
    hx.2 (mem_biUnion (show x ∈ p ⁻¹' {y} ∩ D from ⟨hxy, hy x hx.1 hxy⟩) (hxV x))
  have hev : ∀ᶠ z in 𝓝 y, z ∉ p '' R ∧ ∀ x ∈ p ⁻¹' {y} ∩ D, z ∈ p '' V x := by
    refine ((hR.image hp.continuous).isClosed.isOpen_compl.eventually_mem hyR).and
      ((hF.eventually_all).2 fun x hx => ?_)
    exact (hp.isOpenMap _ (hV x)).eventually_mem ⟨x, hxV x, hx.1⟩
  filter_upwards [hev] with z ⟨hzR, hz⟩
  choose g hgV hgz using hz
  symm
  refine Set.ncard_congr g (fun x hx => ⟨hgz x hx, (hVU x hx (hgV x hx)).2⟩) ?_ ?_
  · intro a b ha hb hab
    by_contra hne
    exact (hdisj ha hb hne).ne_of_mem (hVU a ha (hgV a ha)).1 (hVU b hb (hgV b hb)).1 hab
  · rintro w ⟨hwz, hwD⟩
    have hw : w ∈ ⋃ x ∈ p ⁻¹' {y} ∩ D, V x :=
      not_not.1 fun h => hzR ⟨w, ⟨subset_closure hwD, h⟩, hwz⟩
    obtain ⟨x, hx, hwx⟩ := mem_iUnion₂.1 hw
    exact ⟨x, hx, hVi x (hgV x hx) hwx ((hgz x hx).trans hwz.symm)⟩

end IsLocalHomeomorph

end
