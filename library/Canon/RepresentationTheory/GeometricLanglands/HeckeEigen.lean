import Mathlib.Algebra.BigOperators.Finprod
import Mathlib.CategoryTheory.Adjunction.Basic
import Mathlib.CategoryTheory.Monoidal.Braided.Basic
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
import Mathlib.NumberTheory.Padics.PadicIntegers
import Mathlib.RepresentationTheory.Invariants

noncomputable section

open CategoryTheory
open MonoidalCategory

namespace Algebra

variable {R S : Type*} (E : Type*)
variable [CommRing R] [CommRing S] [Algebra R S]
variable [AddCommGroup E] [Module R E] [Module S E] [IsScalarTower R S E]

/-- Given an `R`-point `χ` of `Spec S`, the `R`-submodule of those vectors of `E` on which each
`s ∈ S` acts as the scalar `χ(s)`. Being a submodule, it contains `0`.
See more: gaitsgory-seminar-notes-2009, §1.5, unnumbered.
Catalogue: rt-def-eigenvector-eigenvalue. -/
def eigenspace (χ : S →ₐ[R] R) :
    Submodule R E where
  carrier := {e | ∀ s : S, s • e = χ s • e}
  add_mem' {u v} hu hv s := by
    have eu : s • u = χ s • u := hu s
    have ev : s • v = χ s • v := hv s
    calc s • (u + v) = s • u + s • v := smul_add s u v
      _ = χ s • u + χ s • v := by rw [eu, ev]
      _ = χ s • (u + v) := (smul_add (χ s) u v).symm
  zero_mem' s :=
    calc s • (0 : E) = 0 := smul_zero s
      _ = χ s • (0 : E) := (smul_zero (χ s)).symm
  smul_mem' r u hu s := by
    have eu : s • u = χ s • u := hu s
    change s • (r • u) = χ s • (r • u)
    rw [smul_comm s r u, eu, smul_comm r (χ s) u]

variable {E}

/-- The vector `e` is nonzero and lies in the eigenspace of `χ ∈ Spec S`, that is, each `s ∈ S`
multiplies it by `χ(s)`: an eigenvector whose eigenvalue is `χ`.
See more: gaitsgory-seminar-notes-2009, §1.5, unnumbered.
Catalogue: rt-def-eigenvector-eigenvalue. -/
def HasEigenvector (χ : S →ₐ[R] R) (e : E) :
    Prop :=
  e ∈ eigenspace E χ ∧ e ≠ 0

end Algebra

namespace Representation

variable {R H M : Type*}
variable [CommRing R] [Group H] [AddCommGroup M] [Module R M]
variable (τ : Representation R H M) (U : Subgroup H) (a : H)

/-- The image in `H ⧸ U` of the double coset `UaU`; its points are the left cosets `gU` that make
up `UaU`.
See more: frenkel-lectures-langlands-cft, p. 22, prose.
Catalogue: rt-def-hecke-eigenvalue. -/
def heckeCosets : Set (H ⧸ U) :=
  {q | ∃ g ∈ U, (QuotientGroup.mk (g * a) : H ⧸ U) = q}

/-- The Hecke operator attached to `UaU`: sum `τ(g) v` over representatives `g` of the left cosets
`gU ⊆ UaU`. On `U`-fixed vectors this is integration of `τ` over `UaU`, for the measure giving `U`
volume `1`.
See more: frenkel-lectures-langlands-cft, p. 22, prose.
Catalogue: rt-def-hecke-eigenvalue. -/
def heckeOperator : M →ₗ[R] M :=
  ∑ᶠ (q : H ⧸ U) (_ : q ∈ heckeCosets U a), τ (Quotient.out q)

/-- Some nonzero `U`-invariant vector is scaled by `c` under the Hecke operator of `UaU`.
See more: frenkel-lectures-langlands-cft, p. 22, prose.
Catalogue: rt-def-hecke-eigenvalue. -/
def IsHeckeEigenvalue (c : R) : Prop :=
  ∃ v ∈ Representation.invariants (τ.comp U.subtype), v ≠ 0 ∧ τ.heckeOperator U a v = c • v

end Representation

namespace Matrix

namespace GeneralLinearGroup

variable (q : ℕ) [Fact q.Prime]

/-- The subgroup `GL₂(ℤ_q)` of `GL₂(ℚ_q)`, obtained as the range of the map that the inclusion
`ℤ_q ↪ ℚ_q` induces on `GL₂`.
See more: frenkel-lectures-langlands-cft, p. 22, prose.
Catalogue: rt-def-hecke-eigenvalue. -/
def padicIntSubgroup :
    Subgroup (GL (Fin 2) ℚ_[q]) :=
  map (n := Fin 2) (PadicInt.Coe.ringHom (p := q)) |>.range

/-- The diagonal matrix with entries `q` and `1`, viewed in `GL₂(ℚ_q)`.
See more: frenkel-lectures-langlands-cft, p. 22, prose.
Catalogue: rt-def-hecke-eigenvalue. -/
def diagPrimeOne :
    GL (Fin 2) ℚ_[q] :=
  mkOfDetNeZero (Matrix.diagonal ![(q : ℚ_[q]), 1]) <| by
    have hq : (q : ℚ_[q]) ≠ 0 := Nat.cast_ne_zero.mpr (Fact.out : q.Prime).ne_zero
    simpa only [Matrix.det_diagonal, Fin.prod_univ_two, Matrix.cons_val_zero,
      Matrix.cons_val_one, mul_one] using hq

end GeneralLinearGroup

end Matrix

namespace Representation

open Matrix.GeneralLinearGroup in
/-- For a representation `τ` of `GL₂(ℚ_q)`, the scalar `c` is a local Hecke eigenvalue `h_{1,q}`:
writing `H_{1,q}` for the Hecke operator of the double coset `GL₂(ℤ_q) diag(q, 1) GL₂(ℤ_q)`, there
is a `GL₂(ℤ_q)`-invariant `v ≠ 0` with `H_{1,q} v = c v`.
See more: frenkel-lectures-langlands-cft, p. 22, prose.
Catalogue: rt-def-hecke-eigenvalue. -/
def IsLocalHeckeEigenvalue (q : ℕ) [Fact q.Prime]
    {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]
    (τ : Representation R (GL (Fin 2) ℚ_[q]) M)
    (c : R) : Prop :=
  τ.IsHeckeEigenvalue (padicIntSubgroup q) (diagPrimeOne q) c

end Representation

namespace CategoryTheory

/-- The functor `oblvHecke : Hecke(Z, M) → M` forgetting the Hecke structure: first apply
`oblv_{Hecke,Z} : Hecke(Z, M) → M ⊗ QCoh(Z)`, then the right adjoint to the functor
`Id ⊗ O_Z : M → M ⊗ QCoh(Z)`.
See more: agkrrv-restricted-variation, §13.1.8.
Catalogue: rt-con-forgetful-functor-oblv-hecke-hecke-m. -/
def oblvHecke
    {A B E : Type*} [Category A] [Category B] [Category E]
    (forgetZ : A ⥤ E) (tensorO : B ⥤ E) [tensorO.IsLeftAdjoint] :
    A ⥤ B :=
  forgetZ ⋙ tensorO.rightAdjoint

namespace Functor

variable {A B : Type*} [Category A] [Category B]
variable [MonoidalCategory A] [MonoidalCategory B]
variable [BraidedCategory A] [BraidedCategory B]

/-- The structure carried by `Γ_!(Ỹ, -)`: right-lax braided monoidal, but without a unit. It
consists of maps `μ : Φ x ⊗ Φ y → Φ (x ⊗ y)`, natural in both arguments, that are associative and
respect the braidings of `A` and `B`.
See more: agkrrv-restricted-variation, Remark 7.10.8, continued.
Catalogue: rt-con-commutative-algebra-structure-module-structure. -/
structure NonUnitalLaxBraided (Φ : A ⥤ B) where
  /-- The lax structure map from `Φ x ⊗ Φ y` to `Φ (x ⊗ y)`. -/
  μ (x y : A) : Φ.obj x ⊗ Φ.obj y ⟶ Φ.obj (x ⊗ y)
  μ_natural_left {x y : A} (g : x ⟶ y) (z : A) :
    Φ.map g ▷ Φ.obj z ≫ μ y z = μ x z ≫ Φ.map (g ▷ z)
  μ_natural_right {x y : A} (z : A) (g : x ⟶ y) :
    Φ.obj z ◁ Φ.map g ≫ μ z y = μ z x ≫ Φ.map (z ◁ g)
  associativity (x y z : A) :
    μ x y ▷ Φ.obj z ≫ μ (x ⊗ y) z ≫ Φ.map (α_ x y z).hom =
      (α_ (Φ.obj x) (Φ.obj y) (Φ.obj z)).hom ≫
        Φ.obj x ◁ μ y z ≫ μ x (y ⊗ z)
  braided (x y : A) :
    μ x y ≫ Φ.map (β_ x y).hom = (β_ (Φ.obj x) (Φ.obj y)).hom ≫ μ y x

namespace NonUnitalLaxBraided

variable {Φ : A ⥤ B}
variable (m : Φ.NonUnitalLaxBraided)

/-- Multiplication on `Φ(𝟙) = Γ_!(Ỹ, O_Ỹ)`, commutative though possibly without unit: the
composite `Φ 𝟙 ⊗ Φ 𝟙 → Φ (𝟙 ⊗ 𝟙) ≅ Φ 𝟙` of the lax structure map and the unitor.
See more: agkrrv-restricted-variation, Remark 7.10.8, continued.
Catalogue: rt-con-commutative-algebra-structure-module-structure. -/
def unitMul :
    Φ.obj (𝟙_ A) ⊗ Φ.obj (𝟙_ A) ⟶ Φ.obj (𝟙_ A) :=
  m.μ _ _ ≫ Φ.map (λ_ (𝟙_ A)).hom

/-- How `Φ(𝟙) = Γ_!(Ỹ, O_Ỹ)` acts on `Φ(x) = Γ_!(Ỹ, x)`: the composite
`Φ 𝟙 ⊗ Φ x → Φ (𝟙 ⊗ x) ≅ Φ x` of the lax structure map and the left unitor.
See more: agkrrv-restricted-variation, Remark 7.10.8, continued.
Catalogue: rt-con-commutative-algebra-structure-module-structure. -/
def unitSmul (x : A) :
    Φ.obj (𝟙_ A) ⊗ Φ.obj x ⟶ Φ.obj x :=
  m.μ _ _ ≫ Φ.map (λ_ x).hom

end NonUnitalLaxBraided

end Functor

end CategoryTheory
