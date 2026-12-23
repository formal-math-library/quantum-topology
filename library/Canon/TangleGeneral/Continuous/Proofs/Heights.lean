import Canon.Bridge.Proofs.HigherBord.Families.Basic
import Canon.Other.Proofs.Lemmas.HigherCategory.Bordism.InclChart
import Canon.TangleGeneral.Continuous.Proofs.SubmanifoldSubspace

/-!
# Families of bordisms without heights

A family of bordisms whose points have no heights is a family in `ℝ^0 × ℝ^d`.

## Main results

* `TangleGeneral.Continuous.isParamFamilyIn_zero`
-/

open Set Canon.Bordism HigherBord

namespace TangleGeneral.Continuous

variable {n d N : ℕ} {k : Fin d → ℕ} {P : Type} [TopologicalSpace P] {I : ParamGrid k P}
  {M : Set (Canon.Bordism.Ambient d × P)}

/-- A family of bordisms without heights is one in `ℝ^0 × ℝ^d`. -/
theorem isParamFamilyIn_zero (hM : IsParamFamilyIn n N I M) (h : ∀ p ∈ M, p.1.1 = 0) :
    IsParamFamilyIn n 0 I M := by
  refine { hM with eq_zero := fun p hp j _ ↦ congrFun (h p hp) j, isFibrewiseSubmanifold := ?_ }
  let ι := (projLinear d N).comp (inclLinear d 0)
  let r := (projLinear d 0).comp (inclLinear d N)
  have hincl : ∀ q : ((Fin 0 → ℝ) × (Fin d → ℝ)) × P,
      paramIncl N (ι q.1, q.2) = paramIncl 0 q := fun q ↦ by
    refine Prod.ext (Prod.ext (funext fun j ↦ ?_) rfl) rfl
    by_cases hj : j < N
    · simp [paramIncl, ι, projLinear, inclLinear]
    · simp [paramIncl, hj]
  refine isFibrewiseSubmanifold_of_image ι r
    (fun e ↦ Prod.ext (funext fun j ↦ j.elim0) rfl) ?_
  convert hM.isFibrewiseSubmanifold using 1
  ext x
  refine ⟨?_, fun hx ↦ ?_⟩
  · rintro ⟨q, hq, rfl⟩
    change paramIncl N (ι q.1, q.2) ∈ M
    rwa [hincl]
  · have hxι : ι (r x.1) = x.1 := by
      refine Prod.ext (funext fun j ↦ ?_) rfl
      have hj := congrFun (h _ hx) j
      simpa [paramIncl, ι, r, projLinear, inclLinear] using hj.symm
    refine ⟨(r x.1, x.2), ?_, Prod.ext hxι rfl⟩
    change paramIncl 0 (r x.1, x.2) ∈ M
    rw [← hincl, hxι]
    exact hx

end TangleGeneral.Continuous
