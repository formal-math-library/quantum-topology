import Canon.RingTheory.Bialgebra.Basic
import Mathlib.Algebra.Category.CoalgCat.Basic
import Mathlib.Algebra.Category.CommAlgCat.Basic
import Mathlib.Algebra.Category.Ring.Basic
import Mathlib.CategoryTheory.ObjectProperty.FullSubcategory
import Mathlib.LinearAlgebra.FreeModule.Finite.Matrix
import Mathlib.RingTheory.Coalgebra.Convolution
import Mathlib.RingTheory.Ideal.Quotient.Operations
import Mathlib.RingTheory.LocalRing.MaximalIdeal.Basic

open CategoryTheory Coalgebra WithConv IsLocalRing

universe u v

section CoAlg

variable (R : Type u) [CommRing R]

/-- The category `CoAlg_R` of cocommutative (coassociative, counital) `R`-coalgebras and
coalgebra homomorphisms: the full subcategory of Mathlib's `CoalgCat R` spanned by the
cocommutative coalgebras.
See more: Hopkins–Lurie, Ambidexterity in K(n)-local stable homotopy theory, Definition 1.1.1, p. 6.
Catalogue: ht-def-coalgebra-2. -/
abbrev CocommCoalgCat : Type _ :=
  ObjectProperty.FullSubcategory fun C : CoalgCat.{v} R => IsCocomm R C

end CoAlg

section Duality

variable (K : Type u) [Field K]

/-- The category `CoAlg^fd_K` of finite-dimensional cocommutative `K`-coalgebras: the full
subcategory of `CoalgCat K` on the cocommutative coalgebras finite-dimensional over `K` (the same
category as the full subcategory of `CoAlg_K` on the finite-dimensional objects).
See more: Hopkins–Lurie, Ambidexterity in K(n)-local stable homotopy theory, §1.1, unnumbered
(page 7, following Remark 1.1.8).
Catalogue: ht-def-linear-duality-between-finite-dimensional-coalgebras-and-alg. -/
abbrev FDCocommCoalgCat : Type _ :=
  ObjectProperty.FullSubcategory fun C : CoalgCat.{u} K => IsCocomm K C ∧ Module.Finite K C

/-- The category `CAlg^fd_K` of commutative `K`-algebras which are finite-dimensional as
`K`-vector spaces, a full subcategory of Mathlib's `CommAlgCat K`.
See more: Hopkins–Lurie, Ambidexterity in K(n)-local stable homotopy theory, §1.1, unnumbered
(page 7, following Remark 1.1.8).
Catalogue: ht-def-linear-duality-between-finite-dimensional-coalgebras-and-alg. -/
abbrev FDCommAlgCat : Type _ :=
  ObjectProperty.FullSubcategory fun A : CommAlgCat.{u} K => Module.Finite K A

/-- Vector space duality on `(CoAlg^fd_K)ᵒᵖ`: a finite-dimensional cocommutative coalgebra `C`
goes to its linear dual `C^∨ = Hom_K(C, K)`, a commutative algebra under the convolution product
`(φ ψ)(c) = Σ φ(c₁) ψ(c₂)` with unit the counit, and a coalgebra map `f : D → C` goes to the
algebra map `f^∨ : C^∨ → D^∨`, `φ ↦ φ ∘ f`. Its values lie in `CAlg^fd_K`.
See more: Hopkins–Lurie, Ambidexterity in K(n)-local stable homotopy theory, §1.1, unnumbered
(page 7, following Remark 1.1.8).
Catalogue: ht-def-linear-duality-between-finite-dimensional-coalgebras-and-alg. -/
noncomputable def FDCocommCoalgCat.dual : (FDCocommCoalgCat K)ᵒᵖ ⥤ CommAlgCat.{u} K where
  obj C :=
    letI := C.unop.property.1
    CommAlgCat.of K (WithConv (C.unop.obj →ₗ[K] K))
  map {C D} f :=
    letI := C.unop.property.1
    letI := D.unop.property.1
    CommAlgCat.ofHom <| AlgHom.ofLinearMap
      { toFun := fun φ => toConv (φ.ofConv ∘ₗ f.unop.hom.toCoalgHom.toLinearMap)
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl }
      (WithConv.ext <| LinearMap.ext fun c => by simp [LinearMap.convOne_def])
      (fun φ ψ => WithConv.ext (LinearMap.convMul_comp_coalgHom_distrib φ ψ _))
  map_id _ := rfl
  map_comp _ _ := rfl

end Duality

namespace IsLocalRing

variable (R : Type u) [CommRing R] [IsLocalRing R]

/-- The formal spectrum `Spf(R)` of a local ring `(R, m)` as a functor on commutative rings
(the formal scheme `colim_n Spec(R/mⁿ)`): a commutative ring `A` goes to the set of ring maps
`R → A` killing some power `mⁿ` of the maximal ideal, a map `A → B` acts by composition.
See more: Goerss, Quasi-coherent sheaves on the moduli stack of formal groups, Remark 7.3, p. 109.
Catalogue: ht-con-formal-spectrum-2. -/
def formalSpectrum : CommRingCat.{u} ⥤ Type u where
  obj A := {f : R →+* A // ∃ n : ℕ, maximalIdeal R ^ n ≤ RingHom.ker f}
  map g := TypeCat.ofHom fun f => ⟨g.hom.comp f.1, f.2.imp fun _ h x hx => by
    simp [RingHom.mem_ker.mp (h hx)]⟩
  map_id _ := rfl
  map_comp _ _ := rfl

variable (A : Type v) [CommRing A] [IsLocalRing A]

/-- The points of `Spf(R)` over a local ring `(A, m_A)`, the objects of the discrete groupoid
`Spf(R)(A)`: ring maps `f : R → A` sending `m_R` into `m_A` and inducing an isomorphism of
residue fields `R/m_R ≅ A/m_A`.
See more: Goerss, Quasi-coherent sheaves on the moduli stack of formal groups, Remark 7.3, p. 109.
Catalogue: ht-con-formal-spectrum-2. -/
def formalSpectrumPoints : Set (R →+* A) :=
  {f | ∃ h : maximalIdeal R ≤ (maximalIdeal A).comap f,
    Function.Bijective (Ideal.quotientMap (maximalIdeal A) f h)}

end IsLocalRing
