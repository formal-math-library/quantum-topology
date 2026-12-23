import Canon.TangleGeneral.Excision.Proofs.SmallBase
import Mathlib.Topology.Order.LocalExtr

/-!
# Members with one extremum of the height

In a member of a family of bordisms in `k + 1` times a point is horizontal when the member does
not submerse there onto the last time, the height.  For a sign `ε`, a member has one extremum when a
horizontal point at which `ε` times the height is least nearby is the only horizontal point and
is least on the whole member.  New intervals keep this, so in a model which may be cut these
members give a hereditary subdiagram.  A model has stable extrema when near every horizontal
point of a family each member has one horizontal point, a strict extremum of the height of a
constant sign, moving continuously.

## Main definitions

* `TangleGeneral.Generation.IsHorizontalIn μ e`, `IsExtremumIn ε μ e`, `HasOneExtremum ε μ`.
* `TangleGeneral.Excision.CutModel.HasStableExtrema M`.
* `TangleGeneral.Excision.CutModel.oneExtremumSub M ε`.

## Main results

* `TangleGeneral.Generation.HasOneExtremum.regrid`: new intervals keep one extremum.
* `TangleGeneral.Excision.CutModel.isHereditary_oneExtremumSub`.
-/

open CategoryTheory Set Filter Canon.Bordism HigherBord
open TangleGeneral.Excision (CutModel regridMember timesInside isOpen_timesInside)
open scoped Topology

noncomputable section

namespace TangleGeneral.Generation

variable {k : ℕ} {K K' : Fin (k + 1) → ℕ}

/-- The height of a point: its last time. -/
abbrev timeHeight (e : Canon.Bordism.Ambient (k + 1)) : ℝ :=
  e.2 (Fin.last k)

/-- A point of a member at which the member does not submerse onto the last time. -/
def IsHorizontalIn (μ : FamilyMember (k + 1) 1 K) (e : Canon.Bordism.Ambient (k + 1)) : Prop :=
  e ∈ μ.part 0 ∧ ¬ SurjectsOntoTimesFrom
    (Submodule.span ℝ (tangentConeAt ℝ (μ.part 0) e)) (Fin.last k)

/-- A horizontal point at which the height times `ε` is least nearby in the member. -/
def IsExtremumIn (ε : ℝ) (μ : FamilyMember (k + 1) 1 K) (e : Canon.Bordism.Ambient (k + 1)) :
    Prop :=
  IsHorizontalIn μ e ∧ IsLocalMinOn (fun y ↦ ε * timeHeight y) (μ.part 0) e

/-- An extremum of sign `ε` of the member is its only horizontal point and is least on the whole
member for the height times `ε`. -/
def HasOneExtremum (ε : ℝ) (μ : FamilyMember (k + 1) 1 K) : Prop :=
  ∀ z, IsExtremumIn ε μ z → ∀ e ∈ μ.part 0,
    (IsHorizontalIn μ e → e = z) ∧ ε * timeHeight z ≤ ε * timeHeight e

/-- Inside a new box the horizontal points are those of the member. -/
theorem isHorizontalIn_regrid_iff {lo hi : ∀ i, Fin (K' i + 1) → ℝ}
    {μ : FamilyMember (k + 1) 1 K} {e : Canon.Bordism.Ambient (k + 1)} :
    IsHorizontalIn (regridMember lo hi μ) e ↔ e ∈ timesInside lo hi ∧ IsHorizontalIn μ e := by
  refine ⟨fun h ↦ ⟨h.1.2, h.1.1, ?_⟩, fun h ↦ ⟨⟨h.2.1, h.1⟩, ?_⟩⟩
  · have := h.2
    rwa [show (regridMember lo hi μ).part 0 = μ.part 0 ∩ timesInside lo hi from rfl,
      tangentConeAt_inter_nhds ((isOpen_timesInside lo hi).mem_nhds h.1.2)] at this
  · rw [show (regridMember lo hi μ).part 0 = μ.part 0 ∩ timesInside lo hi from rfl,
      tangentConeAt_inter_nhds ((isOpen_timesInside lo hi).mem_nhds h.1)]
    exact h.2.2

/-- Inside a new box the extrema are those of the member. -/
theorem isExtremumIn_regrid_iff {ε : ℝ} {lo hi : ∀ i, Fin (K' i + 1) → ℝ}
    {μ : FamilyMember (k + 1) 1 K} {e : Canon.Bordism.Ambient (k + 1)} :
    IsExtremumIn ε (regridMember lo hi μ) e ↔ e ∈ timesInside lo hi ∧ IsExtremumIn ε μ e := by
  rw [IsExtremumIn, isHorizontalIn_regrid_iff, and_assoc]
  refine and_congr_right fun he ↦ and_congr_right fun _ ↦ ?_
  rw [IsLocalMinOn, IsLocalMinOn,
    show (regridMember lo hi μ).part 0 = μ.part 0 ∩ timesInside lo hi from rfl,
    nhdsWithin_inter_of_mem' (mem_nhdsWithin_of_mem_nhds ((isOpen_timesInside lo hi).mem_nhds he))]

/-- New intervals keep one extremum. -/
theorem HasOneExtremum.regrid {ε : ℝ} {μ : FamilyMember (k + 1) 1 K} (h : HasOneExtremum ε μ)
    (lo hi : ∀ i, Fin (K' i + 1) → ℝ) : HasOneExtremum ε (regridMember lo hi μ) := by
  intro z hz e he
  have h' := h z (isExtremumIn_regrid_iff.1 hz).2 e he.1
  exact ⟨fun hh ↦ h'.1 (isHorizontalIn_regrid_iff.1 hh).2, h'.2⟩

end TangleGeneral.Generation

namespace TangleGeneral.Excision.CutModel

open TangleGeneral.Generation

variable {n k : ℕ} (M : CutModel n (k + 1))

/-- Near every horizontal point of a family each member has one horizontal point, which is a
strict extremum of the height of a constant sign nearby and tends to the point. -/
def HasStableExtrema : Prop :=
  ∀ {K : Fin (k + 1) → ℕ} {P : Type} [TopologicalSpace P] {v : P → M.Member K}, M.IsFamily v →
    ∀ x e, IsHorizontalIn (M.base (v x)) e →
      ∃ ε : ℝ, (ε = 1 ∨ ε = -1) ∧ ∃ U ∈ 𝓝 e,
        (∀ᶠ q in 𝓝 x, ∃ c ∈ U, IsHorizontalIn (M.base (v q)) c ∧
          ∀ y ∈ U, y ∈ (M.base (v q)).part 0 → y ≠ c →
            ¬ IsHorizontalIn (M.base (v q)) y ∧ ε * timeHeight c < ε * timeHeight y) ∧
        ∀ V ∈ 𝓝 e, ∀ᶠ q in 𝓝 x, ∃ c ∈ V, IsHorizontalIn (M.base (v q)) c

/-- The families each member of which has one extremum of sign `ε`. -/
def oneExtremumSub (ε : ℝ) : Local.Sub M.diagram :=
  M.memberSub (fun μ ↦ HasOneExtremum ε (M.base μ)) fun lo hi μ h ↦ by
    rw [M.base_regrid]
    exact h.regrid lo hi

/-- Pieces of members with one extremum have one extremum. -/
theorem isHereditary_oneExtremumSub (ε : ℝ) {i : ℕ} : IsHereditary (M.oneExtremumSub ε) i :=
  isHereditary_memberSub fun lo hi μ h ↦ by
    rw [M.base_regrid]
    exact h.regrid lo hi

end TangleGeneral.Excision.CutModel
