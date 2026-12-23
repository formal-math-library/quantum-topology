import Canon.Bridge.Proofs.HigherBord.Families.Tangent
import Canon.CobordismLow.Structured.Proofs.Generic.Stable
import Canon.TangleGeneral.Excision.Proofs.CutModel

/-!
# Regularity in families of members

In a family of bordisms over a space of parameters the points at which the members submerse onto
the times from a direction on form an open part of it.

## Main results

* `TangleGeneral.Excision.eventually_surjectsOntoTimesFrom`
* `TangleGeneral.Excision.eventually_surjectsOntoTimesFrom_part`: the same for families of members.
-/

open Set Filter Canon.Bordism HigherBord
open scoped Topology

noncomputable section

namespace TangleGeneral.Excision

section Family

variable {n d N : ℕ} {k : Fin d → ℕ} {P : Type} [TopologicalSpace P] {I : ParamGrid k P}
  {M : Set (Canon.Bordism.Ambient d × P)}

/-- Near a point at which the member submerses onto the times from a direction on it does so at
all points of the family. -/
theorem eventually_surjectsOntoTimesFrom (hM : IsParamFamilyIn n N I M)
    {i : Fin d} {p : Canon.Bordism.Ambient d × P} (hp : p ∈ M)
    (hs : SurjectsOntoTimesFrom (paramTangent M p) i) :
    ∀ᶠ q in 𝓝 p, q ∈ M → SurjectsOntoTimesFrom (paramTangent M q) i := by
  let τ : ((Fin N → ℝ) × (Fin d → ℝ)) →L[ℝ] ({j // i ≤ j} → ℝ) :=
    (ContinuousLinearMap.pi fun j ↦ ContinuousLinearMap.proj (R := ℝ) j.1).comp
      (ContinuousLinearMap.snd ℝ (Fin N → ℝ) (Fin d → ℝ))
  let q₀ : ((Fin N → ℝ) × (Fin d → ℝ)) × P := (projLinear d N p.1, p.2)
  have hq₀ : paramIncl N q₀ = p := paramIncl_projLinear (hM.eq_zero p hp)
  have key : ∀ q : ((Fin N → ℝ) × (Fin d → ℝ)) × P,
      SurjectsOntoTimesFrom (paramTangent M (paramIncl N q)) i ↔ ∀ w, ∃ v ∈ Submodule.span ℝ
        (tangentConeAt ℝ {e | (e, q.2) ∈ paramIncl N ⁻¹' M} q.1), τ v = w := fun q ↦ by
    classical
    rw [paramTangent_paramIncl hM.eq_zero]
    refine ⟨fun h w ↦ ?_, fun h w ↦ ?_⟩
    · obtain ⟨_, ⟨v, hv, rfl⟩, hvw⟩ := h fun j ↦ if hj : i ≤ j then w ⟨j, hj⟩ else 0
      exact ⟨v, hv, funext fun j ↦ (hvw j.1 j.2).trans (dif_pos j.2)⟩
    · obtain ⟨v, hv, hvw⟩ := h fun j ↦ w j.1
      exact ⟨inclLinear d N v, Submodule.mem_map_of_mem hv,
        fun j hj ↦ congrFun hvw ⟨j, hj⟩⟩
  have h := CobordismLow.eventually_tangent_surjects hM.isFibrewiseSubmanifold
    (q := id) (A := fun _ ↦ τ) (x₀ := q₀) continuousAt_id continuousAt_const
    (show paramIncl N q₀ ∈ M by rwa [hq₀]) ((key q₀).1 (by rwa [hq₀]))
  have hpr : Continuous fun y : Canon.Bordism.Ambient d × P ↦ (projLinear d N y.1, y.2) :=
    ((projLinear d N).continuous.comp continuous_fst).prodMk continuous_snd
  filter_upwards [hpr.continuousAt.eventually h] with q hq hqM
  have hincl := paramIncl_projLinear (hM.eq_zero q hqM)
  exact hincl ▸ (key _).2 (hq (by rwa [← hincl] at hqM))

end Family

variable {n N m : ℕ} {K : Fin N → ℕ} {P : Type} [TopologicalSpace P]

/-- In a family of members, near a point at which a part submerses onto the times from a
direction on it does so at all points. -/
theorem eventually_surjectsOntoTimesFrom_part {v : P → FamilyMember N m K}
    (hv : IsMemberFamily n v) {β : Fin m} {i : Fin N} {p : Canon.Bordism.Ambient N × P}
    (hp : p.1 ∈ (v p.2).part β)
    (hs : SurjectsOntoTimesFrom
      (Submodule.span ℝ (tangentConeAt ℝ ((v p.2).part β) p.1)) i) :
    ∀ᶠ q in 𝓝 p, q.1 ∈ (v q.2).part β → SurjectsOntoTimesFrom
      (Submodule.span ℝ (tangentConeAt ℝ ((v q.2).part β) q.1)) i := by
  obtain ⟨F, rfl⟩ := hv
  obtain ⟨M, hM⟩ := F.isFamily β
  exact eventually_surjectsOntoTimesFrom hM hp hs

end TangleGeneral.Excision
