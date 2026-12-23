import Canon.TangleGeneral.Continuous.Proofs.Simplex
import Canon.TangleGeneral.Generation.Proofs.StepLocal.Member

/-!
# The points of the members of a family in the times alone

A family of bordisms without further coordinates gives a family of members in the times alone,
all of whose heights vanish.  Its points are those of the family, its tangent spaces the vertical
spaces, and its horizontal points those with a vertical space horizontal for the last coordinate.

## Main results

* `TangleGeneral.Higher.mem_part_stableTuple_iff`: the points of a member.
* `TangleGeneral.Higher.span_tangentConeAt_stableTuple`: their tangent spaces.
* `TangleGeneral.Higher.isHorizontalIn_stableTuple_iff`: the horizontal points of a member.
-/

open Set Canon.Bordism HigherBord HigherTangle
open TangleGeneral.Continuous (stableTuple)
open TangleGeneral.Generation (IsHorizontalIn)

noncomputable section

namespace TangleGeneral.Higher

variable {k n' d l : ℕ} {kk : Fin d → ℕ}

/-- The points of a member in the times alone. -/
theorem mem_part_stableTuple_iff (σ : PBordSimplex 0 n' d kk l) (s : ExtSimplex l)
    {e : Canon.Bordism.Ambient d} :
    e ∈ ((stableTuple σ).toFamily.member s).part 0 ↔
      e.1 = 0 ∧ (((0 : Fin 0 → ℝ), e.2, s) : Total 0 d l) ∈ σ.M := by
  refine ⟨fun ⟨x, hx, hxe⟩ ↦ ?_, fun ⟨h0, he⟩ ↦ ⟨((0 : Fin 0 → ℝ), e.2, s), he, ?_⟩⟩
  · refine ⟨funext fun j ↦ ?_, ?_⟩
    · rw [← congrFun (congrArg Prod.fst hxe) j]
      simp [Total.toInf, extendZero]
    · obtain rfl : x = ((0 : Fin 0 → ℝ), e.2, s) :=
        Prod.ext (Subsingleton.elim _ _) (congrArg Prod.snd hxe :)
      exact hx
  · refine Prod.ext (funext fun j ↦ ?_) rfl
    simp [h0, Total.toInf, extendZero]

/-- The tangent space of a member in the times alone is the vertical space. -/
theorem span_tangentConeAt_stableTuple (σ : PBordSimplex 0 n' d kk l) (s : ExtSimplex l)
    {e : Canon.Bordism.Ambient d} (h0 : e.1 = 0)
    (he : (((0 : Fin 0 → ℝ), e.2, s) : Total 0 d l) ∈ σ.M) :
    Submodule.span ℝ (tangentConeAt ℝ (((stableTuple σ).toFamily.member s).part 0) e) =
      (verticalSpace σ.M ((0 : Fin 0 → ℝ), e.2, s)).map (inclLinear d 0).toLinearMap := by
  have hpe : paramIncl (d := d) 0 (((0 : Fin 0 → ℝ), e.2), s) = (e, s) :=
    Prod.ext (Prod.ext (funext fun j ↦ by simp [paramIncl, h0]) rfl) rfl
  have h := paramTangent_paramIncl (M := paramBundle (Total.toInf '' σ.M))
    (fun q hq j hj ↦ eq_zero_of_mem_paramBundle hq hj) (((0 : Fin 0 → ℝ), e.2), s)
  rw [paramIncl_preimage_paramBundle, hpe] at h
  have h' := span_tangentConeAt_eq_verticalSpace he (σ.submersion _ he)
  exact h.trans (congrArg _ h')

/-- **The horizontal points of a member** are those with a horizontal vertical space. -/
theorem isHorizontalIn_stableTuple_iff {K : Fin (k + 1) → ℕ}
    (σ : PBordSimplex 0 n' (k + 1) K l)
    (s : ExtSimplex l) {e : Canon.Bordism.Ambient (k + 1)} :
    IsHorizontalIn ((stableTuple σ).toFamily.member s) e ↔
      e.1 = 0 ∧ (((0 : Fin 0 → ℝ), e.2, s) : Total 0 (k + 1) l) ∈ σ.M ∧
        ∀ v ∈ verticalSpace σ.M ((0 : Fin 0 → ℝ), e.2, s), v.2 (Fin.last k) = 0 := by
  rw [IsHorizontalIn, mem_part_stableTuple_iff, and_assoc]
  refine and_congr_right fun h0 ↦ and_congr_right fun he ↦ ?_
  rw [span_tangentConeAt_stableTuple σ s h0 he]
  refine ⟨fun h u hu ↦ by_contra fun hne ↦ h fun w ↦ ?_, fun h hs ↦ ?_⟩
  · refine ⟨inclLinear (k + 1) 0 ((w (Fin.last k) / u.2 (Fin.last k)) • u),
      Submodule.mem_map_of_mem (Submodule.smul_mem _ _ hu), fun j hj ↦ ?_⟩
    obtain rfl : j = Fin.last k := le_antisymm (Fin.le_last j) hj
    exact div_mul_cancel₀ _ hne
  · obtain ⟨_, ⟨u, hu, rfl⟩, hw⟩ := hs fun _ ↦ 1
    exact zero_ne_one ((h u hu).symm.trans (hw _ le_rfl))

end TangleGeneral.Higher
