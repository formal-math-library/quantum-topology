import Canon.RepresentationTheory.Soergel.BottSamelson

namespace BottSamelsonWidening.RescalingFactor

open Module

/-- The realization of `A₁` (`W = {1, s}`) over `ℤ`: `𝔥 = ℤ`, `α_s^∨ = 2`, `α_s = id`, so
`⟨α_s^∨, α_s⟩ = 2` and `s` acts on `𝔥` by `v ↦ -v`.
See more: Elias–Williamson, *The Hodge theory of Soergel bimodules*, §6.7, unnumbered.
Catalogue: rt-con-rescaled-forms-bs-their-direct-sum. -/
def realA1Int : (CoxeterMatrix.A 1).Realization ℤ ℤ where
  coroot _ := 2
  root _ := LinearMap.id
  root_coroot _ := rfl
  isLiftable i i' := by
    rw [Subsingleton.elim i' i, (CoxeterMatrix.A 1).diagonal i, pow_one]
    exact LinearMap.ext fun v ↦ involutive_preReflection (x := (2 : ℤ)) (f := LinearMap.id) rfl v
  twoColorQuantum_eq_zero s t hst := (hst (Subsingleton.elim s t)).elim

/-- The widening witness: for `A₁` over `ℤ` (realization `realA1Int`, Coxeter system
`(CoxeterMatrix.A 1).toCoxeterSystem`), `x = s s` and `ρ = α_s`, the rescaling factor at the
second letter (index `1`) is `(s ρ)(α_s^∨) = ρ(s α_s^∨) = -2`; and the source's standing
assumption fails: `x = s s` is not reduced (`s s = 1` has length `0`, not `2`).
See more: Elias–Williamson, *The Hodge theory of Soergel bimodules*, §6.7, unnumbered.
Catalogue: rt-con-rescaled-forms-bs-their-direct-sum. -/
theorem widening_witness :
    realA1Int.rescalingFactor (CoxeterMatrix.A 1).toCoxeterSystem (realA1Int.root 0) [0, 0]
        ⟨1, by simp⟩ = -2 ∧
      ¬ (CoxeterMatrix.A 1).toCoxeterSystem.IsReduced [0, 0] := by
  refine ⟨?_, ?_⟩
  · show realA1Int.root 0 (realA1Int.representation (CoxeterMatrix.A 1).toCoxeterSystem
      ((CoxeterMatrix.A 1).toCoxeterSystem.wordProd [0]) (realA1Int.coroot 0)) = -2
    rw [CoxeterSystem.wordProd_singleton, CoxeterMatrix.Realization.representation_simple,
      preReflection_apply]
    rfl
  · intro h
    have h2 := h
    unfold CoxeterSystem.IsReduced at h2
    rw [CoxeterSystem.wordProd_cons, CoxeterSystem.wordProd_singleton,
      CoxeterSystem.simple_mul_simple_self, CoxeterSystem.length_one] at h2
    simp at h2

/-- A second widening witness, for the dominance of `ρ` that the source assumes: for `A₁` over
`ℤ` (realization `realA1Int`), `x = s` and `ρ = -α_s`, the rescaling factor at the one
letter is `ρ(α_s^∨) = -2`; and `ρ` is not dominant: `ρ(α_s^∨) = -2` is not positive.
See more: Elias–Williamson, *The Hodge theory of Soergel bimodules*, §6.7, unnumbered.
Catalogue: rt-con-rescaled-forms-bs-their-direct-sum. -/
theorem widening_witness_dominant :
    realA1Int.rescalingFactor (CoxeterMatrix.A 1).toCoxeterSystem (-realA1Int.root 0) [0]
        ⟨0, by simp⟩ = -2 ∧
      ¬ 0 < (-realA1Int.root 0) (realA1Int.coroot 0) := by
  refine ⟨?_, by decide⟩
  show (-realA1Int.root 0) (realA1Int.representation (CoxeterMatrix.A 1).toCoxeterSystem
    ((CoxeterMatrix.A 1).toCoxeterSystem.wordProd []) (realA1Int.coroot 0)) = -2
  rw [CoxeterSystem.wordProd_nil, map_one, Module.End.one_apply]
  rfl

end BottSamelsonWidening.RescalingFactor
