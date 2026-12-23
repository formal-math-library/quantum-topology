import Canon.Skein.Teichmuller.FockGoncharov.PositiveAtlas
import Mathlib.LinearAlgebra.Dual.Defs
import Mathlib.LinearAlgebra.FreeModule.Basic

noncomputable section

open CategoryTheory

universe u v

namespace AlgebraicGeometry

variable (R : Type u) [CommRing R]

/-- The affine scheme `Spec R[Λ]` of the group algebra of an abelian group `Λ`: the scheme
underlying the torus of the lattice `Λ` over `R` (the group scheme over the integers is
`AlgebraicGeometry.torusOfLattice`). For `Λ = ℤ` it is the spectrum of the ring of Laurent
polynomials, the scheme underlying the multiplicative group. -/
abbrev torusScheme (Λ : Type v) [AddCommGroup Λ] : Scheme.{max u v} :=
  Spec (.of (AddMonoidAlgebra R Λ))

/-- The map `t ↦ tⁿ` of the scheme underlying the multiplicative group, dual to multiplication
by `n` on `ℤ`. -/
def torusScheme.powMap (n : ℤ) : torusScheme R ℤ ⟶ torusScheme R ℤ :=
  Spec.map (CommRingCat.ofHom (AddMonoidAlgebra.mapDomainRingHom R (AddMonoidHom.mulLeft n)))

namespace latticeTorus

variable {Λ : Type u} [AddCommGroup Λ]

def character (v : Λ) : torusScheme R Λ ⟶ torusScheme R ℤ :=
  Spec.map (CommRingCat.ofHom (AddMonoidAlgebra.mapDomainRingHom R (zmultiplesHom Λ v)))

def cocharacter (a : Module.Dual ℤ Λ) : torusScheme R ℤ ⟶ torusScheme R Λ :=
  Spec.map (CommRingCat.ofHom (AddMonoidAlgebra.mapDomainRingHom R a.toAddMonoidHom))

def pairing (v : Λ) (a : Module.Dual ℤ Λ) : ℤ := a v

section Positive

variable (Λ : Type) [AddCommGroup Λ]

instance uniqueSums [Module.Free ℤ Λ] : UniqueSums Λ :=
  .of_injective_addHom ⟨Module.Free.chooseBasis ℤ Λ |>.repr, map_add _⟩
    (Module.Free.chooseBasis ℤ Λ).repr.injective inferInstance

instance instAlgebraAddMonoidAlgebraRatCarrierFunctionField [Module.Free ℤ Λ] :
    Algebra (AddMonoidAlgebra ℚ Λ) (torusScheme ℚ Λ).functionField :=
  instAlgebraCarrierFunctionFieldSpec (.of (AddMonoidAlgebra ℚ Λ))

def positiveRationalFunctions [Module.Free ℤ Λ] : Set (torusScheme ℚ Λ).functionField :=
  {f | ∃ a b : AddMonoidAlgebra ℚ Λ, a ≠ 0 ∧ b ≠ 0 ∧ (∀ v, 0 ≤ a.coeff v) ∧
    (∀ v, 0 ≤ b.coeff v) ∧ f * algebraMap _ _ b = algebraMap _ _ a}

def IsPositiveRationalMap {Λ₁ : Type} [AddCommGroup Λ₁] [Module.Free ℤ Λ₁] {Λ : Type}
    [AddCommGroup Λ] (f : (torusScheme ℚ Λ₁).RationalMap (torusScheme ℚ Λ)) : Prop :=
  ∀ v : Λ, (Spec.preimage f.fromFunctionField).hom (AddMonoidAlgebra.single v 1) ∈
    positiveRationalFunctions Λ₁

end Positive

end latticeTorus

end AlgebraicGeometry
