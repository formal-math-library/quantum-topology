import Canon.RingTheory.MvPowerSeries.MultiIndex
import Canon.RingTheory.Bialgebra.Basic
import Canon.RingTheory.HopfAlgebra.FormalGroup
import Canon.RingTheory.FormalGroup.CovariantBialgebra
import Mathlib.Algebra.Category.ModuleCat.ExteriorPower
import Mathlib.AlgebraicTopology.SimplicialObject.Basic

open CategoryTheory MvPowerSeries TensorProduct

universe u v

namespace ModuleCat.exteriorPower

variable (B : Type u) [CommRing B]

/-- The exterior power functor `Λ^d_B` applied degreewise to simplicial `B`-modules:
`(Λ^d_B L)ₙ = Λ^d_B(Lₙ)`, with faces and degeneracies `Λ^d_B` of those of `L`.
See more: Rezk, Notes on the Hopkins–Miller theorem, §20, unnumbered (parenthetical to
Proposition 20.3).
Catalogue: ht-not-exterior-power-of-a-module. -/
noncomputable def simplicialFunctor (d : ℕ) :
    SimplicialObject (ModuleCat.{u} B) ⥤ SimplicialObject (ModuleCat.{u} B) :=
  (SimplicialObject.whiskering (ModuleCat.{u} B) (ModuleCat.{u} B)).obj (functor B d)

end ModuleCat.exteriorPower

namespace Bialgebra

variable (R : Type u) [CommRing R] (H H' : Type v) [CommRing H] [Bialgebra R H] [CommRing H']
  [Bialgebra R H']

/-- The canonical map `ν : H ⊗ H' → H ⊠ H'`, `x ⊗ y ↦ [x ⊗ y]`: the generator of
`Sym*(H ⊗ H')` taken modulo the box relations.
See more: Hopkins–Lurie, Ambidexterity in K(n)-local stable homotopy theory, Notation 1.2.18.
Catalogue: ht-not-box-product-notation-for-elements-of-a-bialgebra-tensor-prod. -/
noncomputable def boxTensorMap : H ⊗[R] H' →ₗ[R] BoxProduct R H H' :=
  (Ideal.Quotient.mkₐ R (Ideal.span (boxRelations R H H'))).toLinearMap ∘ₗ
    SymmetricAlgebra.ι R (H ⊗[R] H')

variable {H H'}

/-- The element `x ⊠ y = ν(x ⊗ y)` of the box product `H ⊠ H'`, for `x ∈ H` and `y ∈ H'`.
See more: Hopkins–Lurie, Ambidexterity in K(n)-local stable homotopy theory, Notation 1.2.18.
Catalogue: ht-not-box-product-notation-for-elements-of-a-bialgebra-tensor-prod. -/
noncomputable def boxTmul (x : H) (y : H') : BoxProduct R H H' :=
  boxTensorMap R H H' (x ⊗ₜ y)

/-- `x ⊠ₜ[R] y` is the element `ν(x ⊗ y)` of `H ⊠ H'`.
See more: Hopkins–Lurie, Ambidexterity in K(n)-local stable homotopy theory, Notation 1.2.18.
Catalogue: ht-not-box-product-notation-for-elements-of-a-bialgebra-tensor-prod. -/
scoped notation:100 x:100 " ⊠ₜ[" R "] " y:101 => Bialgebra.boxTmul R x y

end Bialgebra

namespace MvFormalGroup

variable {A : Type*} [CommRing A] {n : ℕ}

/-- The barred multiplication `m̄ : R(F) ⊗̂ R(F) = A⟦X, Y⟧ → R(F) = A⟦X⟧` of the contravariant
bialgebra, the diagonal `f(X, Y) ↦ f(X, X)`: `Xᵢ ↦ Xᵢ` and `Yᵢ ↦ Xᵢ`.
See more: Hazewinkel, Formal Groups and Applications, (38.1.1).
Catalogue: ht-not-barred-vs-unbarred-notation-for-contravariant-and-covariant. -/
noncomputable def contraMul : MvPowerSeries (Fin 2 × Fin n) A →ₐ[A] MvPowerSeries (Fin n) A :=
  substAlgHom (a := fun p : Fin 2 × Fin n ↦ (X p.2 : MvPowerSeries (Fin n) A))
    (hasSubst_of_constantCoeff_zero fun p ↦ constantCoeff_X p.2)

/-- `m̄`, the multiplication `A⟦X, Y⟧ → A⟦X⟧` of `R(F)`.
See more: Hazewinkel, Formal Groups and Applications, (38.1.1).
Catalogue: ht-not-barred-vs-unbarred-notation-for-contravariant-and-covariant. -/
scoped notation "m̄" => MvFormalGroup.contraMul

/-- `ē`, the unit `A → R(F) = A⟦X⟧`.
See more: Hazewinkel, Formal Groups and Applications, (38.1.1).
Catalogue: ht-not-barred-vs-unbarred-notation-for-contravariant-and-covariant. -/
scoped notation "ē" => Algebra.ofId _ _

/-- `μ̄[F]`, the comultiplication `f ↦ f(F(X, Y))` of `R(F)`.
See more: Hazewinkel, Formal Groups and Applications, (38.1.1).
Catalogue: ht-not-barred-vs-unbarred-notation-for-contravariant-and-covariant. -/
scoped notation "μ̄[" F "]" => MvFormalGroup.contraComul F

/-- `ε̄`, the counit `f ↦ f(0)` of `R(F)`.
See more: Hazewinkel, Formal Groups and Applications, (38.1.1).
Catalogue: ht-not-barred-vs-unbarred-notation-for-contravariant-and-covariant. -/
scoped notation "ε̄" => MvFormalGroup.contraCounit

/-- `ῑ[F]`, the coinverse `f ↦ f(ι_F(X))` of `R(F)`.
See more: Hazewinkel, Formal Groups and Applications, (38.1.1).
Catalogue: ht-not-barred-vs-unbarred-notation-for-contravariant-and-covariant. -/
scoped notation "ῑ[" F "]" => MvFormalGroup.contraAntipode F

/-- `m[F]`, the multiplication of the covariant bialgebra `U(F)`.
See more: Hazewinkel, Formal Groups and Applications, (38.1.1).
Catalogue: ht-not-barred-vs-unbarred-notation-for-contravariant-and-covariant. -/
scoped notation "m[" F "]" => fun u v : MvFormalGroup.CovariantBialgebra F ↦ u * v

/-- `e[F]`, the unit `a ↦ a • 1` of `U(F)`.
See more: Hazewinkel, Formal Groups and Applications, (38.1.1).
Catalogue: ht-not-barred-vs-unbarred-notation-for-contravariant-and-covariant. -/
scoped notation "e[" F "]" => fun a ↦ a • (1 : MvFormalGroup.CovariantBialgebra F)

/-- `μ[F]`, the comultiplication `Z_k ↦ Σ_{i+j=k} Zᵢ ⊗ Zⱼ` of `U(F)`.
See more: Hazewinkel, Formal Groups and Applications, (38.1.1).
Catalogue: ht-not-barred-vs-unbarred-notation-for-contravariant-and-covariant. -/
scoped notation "μ[" F "]" => MvFormalGroup.CovariantBialgebra.comul (F := F)

/-- `ε[F]`, the counit `u ↦ u₀` of `U(F)`.
See more: Hazewinkel, Formal Groups and Applications, (38.1.1).
Catalogue: ht-not-barred-vs-unbarred-notation-for-contravariant-and-covariant. -/
scoped notation "ε[" F "]" => MvFormalGroup.CovariantBialgebra.counit (F := F)

/-- `ι[F]`, the antipode of `U(F)`, the transpose of `ῑ[F]`.
See more: Hazewinkel, Formal Groups and Applications, (38.1.1).
Catalogue: ht-not-barred-vs-unbarred-notation-for-contravariant-and-covariant. -/
scoped notation "ι[" F "]" => MvFormalGroup.CovariantBialgebra.antipode (F := F)

end MvFormalGroup
