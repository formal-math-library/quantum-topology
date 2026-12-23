import Canon.RepresentationTheory.Semisimplification.JordanHolder
import Mathlib.Algebra.Category.ModuleCat.Abelian
import Mathlib.Algebra.Category.ModuleCat.Subobject
import Mathlib.Algebra.Field.Rat

namespace RT.Witnesses.RepresentationTheory.Semisimplification.JordanHolder

open CategoryTheory

/-- The vector space `V = ℚ²` as an object of `ModuleCat ℚ`. -/
abbrev planeQ : ModuleCat.{0} ℚ := ModuleCat.of ℚ (Fin 2 → ℚ)

/-- The line `ℚ e₀ = ker(pr₁) ⊆ ℚ²`. -/
def lineQ : Submodule ℚ (Fin 2 → ℚ) :=
  LinearMap.ker (LinearMap.proj 1 : (Fin 2 → ℚ) →ₗ[ℚ] ℚ)

/-- The submodule steps `ℚ² ⊇ ℚ e₀ ⊇ 0` of the full flag, indexed by `ℤ`. -/
def flagStep (p : ℤ) : Submodule ℚ (Fin 2 → ℚ) :=
  if p ≤ 0 then ⊤ else if p = 1 then lineQ else ⊥

lemma flagStep_antitone : Antitone flagStep := by
  intro p q h
  unfold flagStep
  split_ifs <;>
    first | exact le_rfl | exact bot_le | exact le_top | (exfalso; omega)

/-- The full flag `ℚ² ⊇ ℚ e₀ ⊇ 0` of `ℚ²` as a finite filtration (bounds `lo = 0`, `hi = 2`) in the
abelian category `ModuleCat ℚ`: an instance of Deligne's notion of a finite filtration, here a
vector space with a complete flag.
See more: Deligne, La conjecture de Weil II, (0.10), p. 145.
Catalogue: rt-def-finite-filtration. -/
noncomputable def fullFlagFiltration : FiniteFiltration planeQ where
  step p := (ModuleCat.subobjectModule planeQ).symm (flagStep p)
  antitone := (ModuleCat.subobjectModule planeQ).symm.monotone.comp_antitone flagStep_antitone
  lo := 0
  hi := 2
  step_lo := by
    show (ModuleCat.subobjectModule planeQ).symm (flagStep 0) = ⊤
    simp [flagStep]
  step_hi := by
    show (ModuleCat.subobjectModule planeQ).symm (flagStep 2) = ⊥
    simp [flagStep]

lemma lineQ_ne_top : lineQ ≠ ⊤ := by
  intro h
  have : (Pi.single 1 1 : Fin 2 → ℚ) ∈ lineQ := h ▸ Submodule.mem_top
  simp [lineQ] at this

lemma lineQ_ne_bot : lineQ ≠ ⊥ := by
  intro h
  have : (Pi.single 0 1 : Fin 2 → ℚ) ∈ lineQ := by simp [lineQ]
  rw [h, Submodule.mem_bot] at this
  simpa using congrFun this 0

/-- Non-degeneracy: the middle step `F^1 = ℚ e₀` is a proper nonzero subobject of `ℚ²`. -/
theorem fullFlagFiltration_step_one :
    fullFlagFiltration.step 1 ≠ ⊤ ∧ fullFlagFiltration.step 1 ≠ ⊥ := by
  have e : fullFlagFiltration.step 1 = (ModuleCat.subobjectModule planeQ).symm lineQ := by
    show (ModuleCat.subobjectModule planeQ).symm (flagStep 1) = _
    simp [flagStep]
  rw [e]
  refine ⟨fun h => lineQ_ne_top ?_, fun h => lineQ_ne_bot ?_⟩
  · simpa using congrArg (ModuleCat.subobjectModule planeQ) h
  · simpa using congrArg (ModuleCat.subobjectModule planeQ) h

end RT.Witnesses.RepresentationTheory.Semisimplification.JordanHolder
