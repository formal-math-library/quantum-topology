import Canon.TangleGeneral.Continuous.Proofs.Member

/-!
# Moving the points of the labels of members

A map over the planes moves the labels of members of families of tangles and keeps families.  For
a piece of the label space it identifies the families labelled there with those labelled in the
space all whose labels lie over the piece.

## Main definitions

* `TangleGeneral.Labels.mapPoint f hf μ`: a member with the points of its labels moved.

## Main results

* `TangleGeneral.Labels.isTangFamily_mapPoint`: families stay families.
* `TangleGeneral.Labels.exists_eq_mapPoint_val`: families with labels over a piece come from it.
-/

open Set HigherBord HigherTangle
open TangleGeneral.Continuous
open CobordismLow (totalSet)

attribute [local instance] RealGrassmannian.topology

noncomputable section

namespace TangleGeneral.Labels

variable {k n : ℕ} {K : Fin (k + n) → ℕ} {P : Type} [TopologicalSpace P] {X Y : Type}
  [TopologicalSpace X] [TopologicalSpace Y] {π : C(X, Plane k n)} {π' : C(Y, Plane k n)}

/-- A member with the points of its labels moved. -/
def mapPoint (f : C(Y, X)) (hf : ∀ y, π (f y) = π' y) (μ : TangMember π' K) : TangMember π K :=
  ⟨μ.base, fun e ↦ (μ.label e).map (pathMap f hf)⟩

/-- Moving the points of the labels keeps families. -/
theorem isTangFamily_mapPoint (f : C(Y, X)) (hf : ∀ y, π (f y) = π' y) {v : P → TangMember π' K}
    (hv : IsTangFamily v) : IsTangFamily fun s ↦ mapPoint f hf (v s) := by
  obtain ⟨w, hw, hwv⟩ := hv.exists_label
  exact ⟨hv.isMemberFamily, hv.fst_eq_zero,
    fun s e he ↦ congrArg (Option.map _) (hv.label_eq_none s e he),
    ⟨fun p ↦ pathMap f hf (w p), (pathMap f hf).continuous.comp hw,
      fun p ↦ ⟨congrArg (Option.map _) (hwv p).1, (hwv p).2⟩⟩⟩

/-- The moved labels lie over the image. -/
theorem mem_range_of_mem_label_mapPoint {f : C(Y, X)} {hf : ∀ y, π (f y) = π' y}
    {μ : TangMember π' K} {e : Canon.Bordism.Ambient (k + n)} {z : PathSpace π}
    (hz : (mapPoint f hf μ).label e = some z) : z.1.1 ∈ range f := by
  obtain ⟨z', -, rfl⟩ := Option.map_eq_some_iff.1 hz
  exact ⟨z'.1.1, rfl⟩

/-- A family all of whose labels lie over a piece comes from a family labelled in the piece. -/
theorem exists_eq_mapPoint_val {U : Set X} {v : P → TangMember π K} (hv : IsTangFamily v)
    (hU : ∀ s e z, (v s).label e = some z → z.1.1 ∈ U) :
    ∃ v' : P → TangMember (π.restrict U) K, IsTangFamily v' ∧
      ∀ s, mapPoint ⟨Subtype.val, continuous_subtype_val⟩ (fun _ ↦ rfl) (v' s) = v s := by
  obtain ⟨w, hw, hwv⟩ := hv.exists_label
  let w' : totalSet (fun s ↦ (v s).base) → PathSpace (π.restrict U) := fun p ↦
    ⟨(⟨(w p).1.1, hU _ _ _ (hwv p).1⟩, (w p).1.2), (w p).2⟩
  have hw' : Continuous w' :=
    (((continuous_fst.comp (continuous_subtype_val.comp hw)).subtype_mk _).prodMk
      (continuous_snd.comp (continuous_subtype_val.comp hw))).subtype_mk _
  refine ⟨withLabel (fun s ↦ (v s).base) w',
    isTangFamily_withLabel hv.isMemberFamily hv.fst_eq_zero hw' fun p ↦ (hwv p).2,
    fun s ↦ TangMember.ext rfl (funext fun e ↦ ?_)⟩
  by_cases he : e ∈ (v s).base.union
  · exact (congrArg (Option.map _) (dif_pos he)).trans (hwv ⟨(e, s), he⟩).1.symm
  · exact (congrArg (Option.map _) (dif_neg he)).trans (hv.label_eq_none s e he).symm

end TangleGeneral.Labels
