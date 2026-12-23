import Canon.Other.Proofs.Lemmas.QuantumGroup.Crystal.Grading
import Canon.Other.Proofs.Lemmas.QuantumGroup.NegativeHalf.Nondegenerate
import Mathlib.LinearAlgebra.Dual.Lemmas

/-!
# Lusztig's form on one degree of `f`, and the degrees that act on a vector of `V(λ)`

Every `f_ν` is finite-dimensional and the form restricts to a nondegenerate form on it. The image
of `f_ν` in the positive part kills a vector of degree `μ` unless `ν ≤ μ`.
-/

noncomputable section

open Finsupp

namespace Canon.NegativeHalf

variable {I : Type*} {D : CartanDatum I}

instance finiteDimensional_weightSpace (ν : I →₀ ℕ) :
    FiniteDimensional (RatFunc ℚ) (weightSpace (D := D) ν) := by
  refine FiniteDimensional.span_of_finite _ (((finite_words ν).image
    fun w => (w.map (theta (D := D))).prod).subset ?_)
  rintro _ ⟨w, hw, rfl⟩
  exact ⟨w, hw, rfl⟩

/-- The restriction of the form to one degree, as a map to the dual. -/
def weightFormDual (D : CartanDatum I) (ν : I →₀ ℕ) :
    weightSpace (D := D) ν →ₗ[RatFunc ℚ] Module.Dual (RatFunc ℚ) (weightSpace (D := D) ν) :=
  ((form D).compl₁₂ (weightSpace ν).subtype (weightSpace ν).subtype)

/-- The value of the duality of a degree. -/
lemma weightFormDual_apply (ν : I →₀ ℕ) (x y : weightSpace (D := D) ν) :
    weightFormDual D ν x y = form D (x : NegativeHalf D) y := rfl

/-- The form is nondegenerate on each degree. -/
lemma weightFormDual_bijective (ν : I →₀ ℕ) :
    Function.Bijective (weightFormDual D ν) := by
  have hinj : Function.Injective (weightFormDual D ν) := by
    rw [injective_iff_map_eq_zero]
    intro x hx
    refine Subtype.ext (eq_zero_of_form_eq_zero fun y => ?_)
    refine Submodule.iSup_induction _ (motive := fun y => form D (x : NegativeHalf D) y = 0)
      (show y ∈ ⨆ μ, weightSpace (D := D) μ by rw [iSup_weightSpace]; trivial) (fun μ z hz => ?_)
      (map_zero _) fun a b ha hb => by rw [map_add, ha, hb, add_zero]
    rcases eq_or_ne ν μ with rfl | h
    · exact LinearMap.congr_fun hx ⟨z, hz⟩
    · exact form_eq_zero_of_ne h x.2 hz
  exact ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
    Subspace.dual_finrank_eq.symm).1 hinj⟩

end Canon.NegativeHalf

namespace Canon.QuantumGroup

variable {I : Type*} {D : CartanDatum I} {n : I → ℕ}

open NegativeHalf (theta wordWeight)

/-- A word in the raising generators of weight not below `μ` kills the part of degree `μ`. -/
lemma prod_E_smul_eq_zero : ∀ (w : List I) {μ : I →₀ ℕ} {v : HighestWeightModule D n},
    v ∈ degreeSpace D n μ → ¬ wordWeight w ≤ μ →
      (w.map fun i => (E i : QuantumGroup D.rootLattice qVar)).prod • v = 0 := by
  intro w
  induction w using List.reverseRecOn with
  | nil => intro μ v _ h; exact absurd (by simp) h
  | append_singleton w i ih =>
    intro μ v hv h
    rw [List.map_append, List.prod_append, mul_smul, List.map_singleton, List.prod_singleton]
    by_cases hi : μ i = 0
    · rw [E_smul_eq_zero_of_apply_eq_zero i hi hv, smul_zero]
    · have hle : single i 1 ≤ μ := Finsupp.single_le_iff.2 (by omega)
      refine ih (μ := μ - single i 1) (E_smul_mem_degreeSpace i ?_) fun e => h ?_
      · rwa [add_tsub_cancel_of_le hle]
      · simpa using add_le_of_le_tsub_right_of_le hle e

end Canon.QuantumGroup

end
