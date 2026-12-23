import Canon.AlgebraicGeometry.WeilConjectures.Weight
import Canon.StatementNotions.WebsterWilliamson.WeilHypercohomology
import Mathlib.LinearAlgebra.Eigenspace.Basic

/-!
# The weights of hypercohomology

The geometric Frobenius automorphism acts on the hypercohomology over the algebraic closure. The
part of weight `w` is the sum of the generalised eigenspaces for the eigenvalues with the absolute
value `q ^ (w / 2)`.

## Main definitions

* `WebsterWilliamson.weightEigenspace q w V`: the part of weight `w` of a representation of the Weil
  group.
* `WebsterWilliamson.Weil.RationalComplex.weightCohomology S F E j w`: the part of weight `w` of the
  hypercohomology in degree `j`.
-/

open CategoryTheory

noncomputable section

namespace WebsterWilliamson

section

variable {K : Type} [Field K] [CharZero K] (q : ℕ) (w : ℤ)

/-- The part of weight `w` of a representation of the Weil group: the sum of the generalised
eigenspaces of the geometric Frobenius automorphism for the Weil numbers of weight `w`. -/
def weightEigenspace (V : Rep.{1} K (Multiplicative ℤ)) : Submodule K V :=
  ⨆ (α : K) (_ : IsWeilNumber q w α), Module.End.maxGenEigenspace (V.ρ (.ofAdd 1)) α

variable {q w} in
theorem apply_mem_weightEigenspace {V W : Rep.{1} K (Multiplicative ℤ)} (f : V ⟶ W) :
    ∀ x ∈ weightEigenspace q w V, f.hom x ∈ weightEigenspace q w W := by
  suffices weightEigenspace q w V ≤ (weightEigenspace q w W).comap f.hom.toLinearMap from this
  refine iSup₂_le fun α hα x hx ↦ ?_
  refine Submodule.mem_iSup_of_mem α (Submodule.mem_iSup_of_mem hα ?_)
  rw [Module.End.mem_maxGenEigenspace] at hx ⊢
  obtain ⟨n, hn⟩ := hx
  have h : (W.ρ (.ofAdd 1) - α • 1) ∘ₗ f.hom.toLinearMap =
      f.hom.toLinearMap ∘ₗ (V.ρ (.ofAdd 1) - α • 1) := by
    rw [LinearMap.sub_comp, LinearMap.comp_sub, f.hom.isIntertwining', LinearMap.smul_comp,
      LinearMap.comp_smul]
    rfl
  have := Module.End.commute_pow_left_of_commute h n
  exact ⟨n, (congr($this x)).trans ((congrArg _ hn).trans (map_zero f.hom.toLinearMap))⟩

/-- The part of weight `w` of a representation of the Weil group, as a functor. -/
def weightFunctor : Rep.{1} K (Multiplicative ℤ) ⥤ ModuleCat.{1} K where
  obj V := .of K (weightEigenspace q w V)
  map f := ModuleCat.ofHom (f.hom.toLinearMap.restrict (apply_mem_weightEigenspace f))

instance : (weightFunctor q w : Rep.{1} K (Multiplicative ℤ) ⥤ _).Additive where

end

namespace Weil

variable {k : Type} [Field k] [Fintype k] (S : QuotientStack k) [S.IsAlgebraic] (F : Type) [Field F]
  [Algebra k F] [IsAlgClosure k F] {ℓ : ℕ} [Fact ℓ.Prime] [NeZero (ℓ : k)]
  (E : IntermediateField ℚ_[ℓ] (AlgebraicClosure ℚ_[ℓ])) [FiniteDimensional ℚ_[ℓ] E] (j w : ℤ)

/-- The part of weight `w` of the hypercohomology in degree `j`: the sum of the generalised
eigenspaces of the geometric Frobenius automorphism for the algebraic numbers whose complex
conjugates have the absolute value `q ^ (w / 2)`.

See more: webster-williamson-geometric-construction-colored p.10
See more: webster-williamson-geometric-construction-colored p.11 -/
def RationalComplex.weightCohomology :
    RationalComplex S F E ⥤ ModuleCat.{1} (AlgebraicClosure ℚ_[ℓ]) :=
  hypercohomology S F E j ⋙ weightFunctor (Nat.card k) w

instance : (RationalComplex.weightCohomology S F E j w).Additive :=
  inferInstanceAs (_ ⋙ _).Additive

end Weil

end WebsterWilliamson
