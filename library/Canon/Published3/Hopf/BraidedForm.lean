/-
Hermitian ribbon categories, and sesquilinear forms on the representations of a ribbon category.
-/
import Canon.Hopf.FDRep.Tensor
import Canon.Published3.TensorCat.MonoidalStarCategory
import Canon.TensorCat.LinearRibbonCat
import Mathlib.Algebra.Algebra.Bilinear
import Mathlib.LinearAlgebra.SesquilinearForm.Basic
import Mathlib.LinearAlgebra.TensorProduct.Map

/-!
# Sesquilinear forms on the representations of a ribbon category

Let `A` be a Hopf *-algebra whose star reverses the coproduct, such as a quantum group at a
parameter `q` of absolute value one. On the tensor product of two modules with forms for which `a*`
is adjoint to `a` the product of the forms has not this property. If the modules have a braiding
`c`, which for an R-matrix `R` is the action of `R` followed by the flip, then the form
`(x, y) ↦ (x, R y)` has it, where `( , )` is the product of the forms. Kirillov and Wenzl use such
forms to make the modular categories of the quantum groups Hermitian: the conjugate of a morphism is
its adjoint for the forms.

All forms are semilinear in the first variable, for a ring homomorphism `I` of the scalars, and
linear in the second: `I` is the conjugation for sesquilinear forms and the identity for bilinear
ones.

## Main definitions

* `Published3.IsContravariant τ ρ σ B`: the pairing `B` satisfies `⟨a x, y⟩ = ⟨x, τ(a) y⟩`.
* `Published3.braidedForm G K c`: the form on `V ⊗ W` of two forms and a braiding.
* `Published3.IsHermitianRibbon C`: the dagger makes the linear ribbon category `C` a Hermitian one.
* `Published3.IsRibbonHermitian F τ X B`: the form `B` on the representation of the object `X` of a
  ribbon category is contravariant, non-degenerate and hermitian up to the twist, and the braidings
  are unitary.
-/

namespace Published3

open TensorProduct

variable {k A : Type*} [CommRing k] [Ring A] [Algebra k A] {I : k →+* k}

section Pairing

variable {V W : Type*} [AddCommGroup V] [Module k V] [AddCommGroup W] [Module k W]

/-- The pairing `⟨-, -⟩` of two representations `V` and `W` of an algebra is **contravariant**, or
`τ`-hermitian, for the map `τ` of the algebra: `τ(a)` is adjoint to `a`, that is,
`⟨a x, y⟩ = ⟨x, τ(a) y⟩` for all `a`, `x` and `y`.

See more: webster-knot-invariants-higher-rep p.44
Convention: any map `τ`, any two representations and any pairing that is semilinear in the first variable; the source has the quantum group, its antilinear antiautomorphism `τ` and the forms on one representation. -/
def IsContravariant (τ : A → A) (ρ : A →ₐ[k] Module.End k V) (σ : A →ₐ[k] Module.End k W)
    (B : V →ₛₗ[I] W →ₗ[k] k) : Prop :=
  ∀ a x y, B (ρ a x) y = B x (σ (τ a) y)

/-- The **braided tensor product** of a form on `V` and a form on `W`, for a map `c` from `V ⊗ W` to
`W ⊗ V`, the braiding: the form on `V ⊗ W` with `⟨x ⊗ y, b⟩ = ∑ ⟨y, wᵢ⟩ ⟨x, vᵢ⟩` for
`c(b) = ∑ wᵢ ⊗ vᵢ`. If `c` is the action of an R-matrix `R` followed by the flip, this is the form
`⟨a, b⟩ = (a, R b)`, where `(x ⊗ y, x' ⊗ y') = ⟨x, x'⟩ ⟨y, y'⟩`.

See more: standard notion (Wenzl, C* tensor categories from quantum groups, J. Amer. Math. Soc. 11 (1998))
Convention: `c` is any linear map; for the flip this is the product of the two forms. -/
noncomputable def braidedForm (G : V →ₛₗ[I] V →ₗ[k] k) (K : W →ₛₗ[I] W →ₗ[k] k)
    (c : V ⊗[k] W →ₗ[k] W ⊗[k] V) : V ⊗[k] W →ₛₗ[I] V ⊗[k] W →ₗ[k] k :=
  TensorProduct.lift <| LinearMap.mk₂'ₛₗ I I
    (fun x y => LinearMap.mul' k k ∘ₗ TensorProduct.map (K y) (G x) ∘ₗ c)
    (fun x x' y => by
      rw [map_add, TensorProduct.map_add_right, LinearMap.add_comp, LinearMap.comp_add])
    (fun r x y => by
      rw [LinearMap.map_smulₛₗ, TensorProduct.map_smul_right, LinearMap.smul_comp,
        LinearMap.comp_smul])
    (fun x y y' => by
      rw [map_add, TensorProduct.map_add_left, LinearMap.add_comp, LinearMap.comp_add])
    (fun r x y => by
      rw [LinearMap.map_smulₛₗ, TensorProduct.map_smul_left, LinearMap.smul_comp,
        LinearMap.comp_smul])

end Pairing

section Ribbon

open CategoryTheory MonoidalCategory TensorCat.DaggerCategory

universe v w u

/-- The dagger `f ↦ f†` makes the ribbon Ab-category `C` a **Hermitian ribbon category**: the
dagger, which is conjugate linear, reverses compositions and is an involution, respects the tensor
product, and it is compatible with the other structures. The braiding `c` and the twist `θ` are
unitary, `c† = c⁻¹` and `θ† = θ⁻¹`, and the coevaluation `b` and the evaluation `d` of an object `X`
and its dual have the daggers `b† = d ∘ c ∘ (θ_X ⊗ 1)` and `d† = (1 ⊗ θ_X⁻¹) ∘ c⁻¹ ∘ b`.

See more: rowell-quantum-groups-unitary p.5
Convention: the scalars are the complex numbers, of which the source allows a subfield; the source's strict coherence isomorphisms become unitary ones. -/
structure IsHermitianRibbon (C : TensorCat.LinearRibbonCat.{v, w} ℂ)
    [TensorCat.DaggerCategory C.Obj] : Prop extends IsMonoidalStarCategory C.Obj where
  /-- `(c_{X,Y})† = (c_{X,Y})⁻¹`. -/
  dagger_braiding (X Y : C.Obj) : dagger (β_ X Y).hom = (β_ X Y).inv
  /-- `(θ_X)† = (θ_X)⁻¹`. -/
  dagger_twist (X : C.Obj) :
    dagger (X := X) (Y := X) (C.twist.hom.app X) = C.twist.inv.app X
  /-- `(b_X)† = d_X ∘ c ∘ (θ_X ⊗ 1)`. -/
  dagger_coevaluation (X : C.Obj) :
    dagger (η_ X Xᘁ) = C.twist.hom.app X ▷ Xᘁ ≫ (β_ X Xᘁ).hom ≫ ε_ X Xᘁ
  /-- `(d_X)† = (1 ⊗ θ_X⁻¹) ∘ c⁻¹ ∘ b_X`. -/
  dagger_evaluation (X : C.Obj) :
    dagger (ε_ X Xᘁ) = η_ X Xᘁ ≫ (β_ Xᘁ X).inv ≫ Xᘁ ◁ C.twist.inv.app X

section Representation

variable {k : Type u} {A : Type*} [Field k] [Ring A] [HopfAlgebra k A] {I : k →+* k}
  {C : TensorCat.LinearRibbonCat.{v, w} k} (F : C.Obj ⥤ Hopf.FDRep k A) [F.Monoidal]

/-- The braiding of two objects of a category of representations, as a linear map from `V ⊗ W` to
`W ⊗ V`, where `V` and `W` are the spaces of the two representations. -/
noncomputable def repBraiding (X Y : C.Obj) :
    (F.obj X).V ⊗[k] (F.obj Y).V →ₗ[k] (F.obj Y).V ⊗[k] (F.obj X).V :=
  (Functor.LaxMonoidal.μ F X Y ≫ F.map (β_ X Y).hom ≫ Functor.OplaxMonoidal.δ F Y X).1

/-- Let `C` be a ribbon category of representations of a Hopf algebra `A`, given by a monoidal
functor `F` from `C` to the finite-dimensional representations, let `θ` be its twist and let `τ` be
the star of `A`. The form `B` on the representation of the object `X` is **hermitian in the ribbon
category** if it is contravariant and non-degenerate, exchanging its arguments conjugates it up to
the inverse twist, `conj ⟨y, x⟩ = ⟨x, θ⁻¹ y⟩`, and the braidings with `X` are unitary: for every
contravariant form `K` on the representation of an object `Y`, the braiding from `Y ⊗ X` to `X ⊗ Y`
carries the braided tensor product of `K` and `B` to that of `B` and `K`.

If `t` is a unitary square root of the twist, then `⟨x, t⁻¹ y⟩` is a hermitian form in the usual
sense; the braided tensor product of two forms that are hermitian up to the twist is again one, and
no square root has to be chosen.

See more: standard notion (Kirillov, On an inner product in modular tensor categories, J. Amer. Math. Soc. 9 (1996); Wenzl, C* tensor categories from quantum groups, J. Amer. Math. Soc. 11 (1998))
Convention: the sources have the form `⟨x, t⁻¹ y⟩` in place of `⟨x, y⟩`. The map `τ` is arbitrary; the sources have the star of a quantum group, for which the braidings are unitary for all contravariant forms. -/
structure IsRibbonHermitian (τ : A → A) (X : C.Obj)
    (B : (F.obj X).V →ₛₗ[I] (F.obj X).V →ₗ[k] k) : Prop where
  /-- `τ(a)` is adjoint to `a`. -/
  contravariant : IsContravariant τ (F.obj X).ρ (F.obj X).ρ B
  /-- Only zero is orthogonal to all vectors. -/
  nondegenerate : B.Nondegenerate
  /-- `conj ⟨y, x⟩ = ⟨x, θ⁻¹ y⟩`. -/
  conj_apply (x y : (F.obj X).V) : I (B y x) = B x (F.map (C.twist.inv.app X) y)
  /-- The braidings with `X` are unitary. -/
  unitary (Y : C.Obj) (K : (F.obj Y).V →ₛₗ[I] (F.obj Y).V →ₗ[k] k) :
    IsContravariant τ (F.obj Y).ρ (F.obj Y).ρ K → ∀ a b,
      braidedForm B K (repBraiding F X Y) (repBraiding F Y X a) (repBraiding F Y X b) =
        braidedForm K B (repBraiding F Y X) a b

end Representation

end Ribbon

end Published3
