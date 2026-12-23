import Canon.TangleGeneral.Continuous.Proofs.Marked.CutModel
import Canon.TangleGeneral.Excision.Proofs.SmallBase
import Canon.TangleGeneral.Generation.Proofs.StepLocal.BentPoints
import Canon.TangleGeneral.Generation.Proofs.StepLocal.Models

/-!
# Bent members

A marked member is bent when all its points are bent for their covectors and one horizontal
covector, at most one is an inflection of the slope, for each sign at most one is level, and a level
inflection makes the height injective.  This does not mention the intervals and new intervals
keep it.  So the families all whose members are
bent, or all whose members have only extrema, form a hereditary subdiagram of every model of
marked members.

## Main definitions

* `TangleGeneral.Generation.memberSlice μ`: the times of the points of a member without heights.
* `TangleGeneral.Generation.IsBentMember μ`, `HasBentProfile a μ`: bent, or with only extrema.
* `TangleGeneral.Generation.bentOrExtremaSub π G`: the families with one profile in all members.

## Main results

* `TangleGeneral.Generation.IsBentMember.regrid`, `isHereditary_bentOrExtremaSub`.
-/

open Set Filter Canon.Bordism HigherBord
open TangleGeneral.Continuous
open TangleGeneral.Excision (CutModel regridMember timesInside isOpen_timesInside)
open TangleGeneral.Labels (regridLabels label_regridLabels_of_mem)
open scoped Topology

attribute [local instance] RealGrassmannian.topology

noncomputable section

namespace TangleGeneral.Generation

variable {k : ℕ} {K K' : Fin (k + 1) → ℕ} {X : Type} [TopologicalSpace X] {π : C(X, Plane k 1)}

/-- The times of the points of a member which have no height. -/
def memberSlice (μ : FamilyMember (k + 1) 1 K) : Set (Fin (k + 1) → ℝ) :=
  {y | ((0 : ℕ → ℝ), y) ∈ μ.part 0}

/-- All points of the member are bent for one horizontal covector and those of their labels, at
most one is an inflection, for each sign at most one is level, and where one is both the height is
injective. -/
def IsBentMember (μ : TangMember (markProj π (Fin (k + 1) → ℝ)) K) : Prop :=
  ∃ ξ : Fin k → ℝ,
    (∀ y ∈ memberSlice μ.base,
      ∃ z, μ.label (0, y) = some z ∧ IsBentAt (memberSlice μ.base) y z.1.1.2 ξ) ∧
    {y ∈ memberSlice μ.base | IsInflectionAt (memberSlice μ.base) y}.Subsingleton ∧
    (∀ ε : ℝ, ε ≠ 0 →
      {y ∈ memberSlice μ.base | IsLevelAt ε (memberSlice μ.base) y}.Subsingleton) ∧
    ∀ y ∈ memberSlice μ.base, IsInflectionAt (memberSlice μ.base) y →
      IsLevelAt 1 (memberSlice μ.base) y →
        InjOn (fun z : Fin (k + 1) → ℝ ↦ z (Fin.last k)) (memberSlice μ.base)

/-- In a new box near one of its times the member is the old one. -/
theorem eventually_mem_memberSlice_regrid {lo hi : ∀ i, Fin (K' i + 1) → ℝ}
    {μ : FamilyMember (k + 1) 1 K} {y : Fin (k + 1) → ℝ}
    (hy : ((0 : ℕ → ℝ), y) ∈ timesInside lo hi) :
    ∀ᶠ z in 𝓝 y, z ∈ memberSlice μ → z ∈ memberSlice (regridMember lo hi μ) :=
  ((continuous_const.prodMk continuous_id).continuousAt.eventually
    ((isOpen_timesInside lo hi).mem_nhds hy)).mono fun _ hz hzμ ↦ ⟨hzμ, hz⟩

/-- New intervals keep bent members. -/
theorem IsBentMember.regrid {μ : TangMember (markProj π (Fin (k + 1) → ℝ)) K}
    (h : IsBentMember μ) (lo hi : ∀ i, Fin (K' i + 1) → ℝ) :
    IsBentMember (regridLabels lo hi μ) := by
  obtain ⟨ξ, hbent, hinf, hlev, hinj⟩ := h
  refine ⟨ξ, fun y hy ↦ ?_, fun y hy y' hy' ↦ ?_, fun ε hε y hy y' hy' ↦ ?_,
    fun y hy hi hl ↦ ?_⟩
  · obtain ⟨z, hz, hzb⟩ := hbent y hy.1
    exact ⟨z, (label_regridLabels_of_mem μ hy.2).trans hz,
      hzb.congr_nhds (Eventually.of_forall fun _ hz ↦ hz.1)⟩
  · exact hinf ⟨hy.1.1, hy.2.congr_nhds (eventually_mem_memberSlice_regrid hy.1.2)⟩
      ⟨hy'.1.1, hy'.2.congr_nhds (eventually_mem_memberSlice_regrid hy'.1.2)⟩
  · exact hlev ε hε ⟨hy.1.1, hy.2.congr_nhds (eventually_mem_memberSlice_regrid hy.1.2)⟩
      ⟨hy'.1.1, hy'.2.congr_nhds (eventually_mem_memberSlice_regrid hy'.1.2)⟩
  · exact (hinj y hy.1 (hi.congr_nhds (eventually_mem_memberSlice_regrid hy.2))
      (hl.congr_nhds (eventually_mem_memberSlice_regrid hy.2))).mono fun z hz ↦ hz.1

variable (π) in
/-- Bent, or with only extrema. -/
def HasBentProfile (a : Bool) {K : Fin (k + 1) → ℕ}
    (μ : TangMember (markProj π (Fin (k + 1) → ℝ)) K) : Prop :=
  bif a then IsBentMember μ else IsMarkedAt (extremaCondition k) μ

/-- New intervals keep either profile. -/
theorem HasBentProfile.regrid {a : Bool} {μ : TangMember (markProj π (Fin (k + 1) → ℝ)) K}
    (h : HasBentProfile π a μ) (lo hi : ∀ i, Fin (K' i + 1) → ℝ) :
    HasBentProfile π a (regridLabels lo hi μ) := by
  cases a
  · exact IsMarkedAt.regrid h lo hi
  · exact IsBentMember.regrid h lo hi

variable (G : MarkCondition k 1 (Fin (k + 1) → ℝ)) (π)

/-- The families all whose members are bent or all whose members have only extrema. -/
def bentOrExtremaSub : Local.Sub (markedCutModel G π : CutModel 1 (k + 1)).diagram :=
  Local.Sub.iUnion fun a ↦ (markedCutModel G π : CutModel 1 (k + 1)).memberSub
    (HasBentProfile π a) fun lo hi _ h ↦ h.regrid lo hi

/-- Pieces of such families are such families. -/
theorem isHereditary_bentOrExtremaSub {i : ℕ} :
    CutModel.IsHereditary (bentOrExtremaSub π G) i :=
  CutModel.isHereditary_iUnion_memberSub fun _ _ _ lo hi _ h ↦ h.regrid lo hi

end TangleGeneral.Generation
