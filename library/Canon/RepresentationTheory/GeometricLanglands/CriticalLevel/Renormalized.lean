import Mathlib.Algebra.MvPolynomial.Derivation
import Mathlib.CategoryTheory.Monoidal.Action.LinearFunctor
import Mathlib.CategoryTheory.Monoidal.Braided.Basic
import Mathlib.LinearAlgebra.TensorProduct.Map
import Mathlib.RingTheory.PowerSeries.Derivative

noncomputable section

open CategoryTheory MonoidalCategory TensorProduct

namespace LinearMap

variable {k U A : Type*} [CommRing k] [AddCommGroup U] [Module k U] [Ring A] [Algebra k A]

/-- The local functionals on `LU`: the elements of `Ã_𝔤^0 = Fun LU` (the subalgebra `A0`) lying in
the image of the Lie algebra homomorphism `U(M^𝔤) → Ã_𝔤` (the linear map `φ`). This is also
`A^𝔤_{0,loc} = Ã_𝔤^0 ∩ U(M^𝔤)`; the local elements of `Ã_𝔤` are `range φ`. It is a `k`-submodule,
not a subalgebra: the square of a local functional need not be local.
See more: frenkel-langlands-loop-groups, §5.4.1, p. 143, prose.
Catalogue: rt-def-local-functionals-lu-local-elements-g. -/
def localFunctionals (φ : U →ₗ[k] A) (A0 : Subalgebra k A) : Submodule k A :=
  Subalgebra.toSubmodule A0 ⊓ LinearMap.range φ

/-- `A^𝔤_{1,loc} = Ã_𝔤^1 ∩ U(M^𝔤)`: the elements of `Ã_𝔤^1` (the `k`-submodule `A1`, the vector
fields on `LU`) lying in the image of the Lie algebra homomorphism `U(M^𝔤) → Ã_𝔤` (the linear map
`φ`). The product of a local functional and a local vector field need not be local.
See more: frenkel-langlands-loop-groups, §5.4.3, p. 146, prose.
Catalogue: rt-con-local-subalgebras-0-loc-g-1-loc-g-g. -/
def localVectorFields (φ : U →ₗ[k] A) (A1 : Submodule k A) : Submodule k A :=
  A1 ⊓ LinearMap.range φ

end LinearMap

namespace PowerSeries

variable (k : Type*) [CommRing k] (ι : Type*)

/-- The value of `ξ = f ∂_t` on the generator `b_{i,-j-1}` of `π₀`, as a linear function of `f`:
`-(j+1) Σ_{a=0}^{j+1} f_a b_{i,a-j-2} - (j+1)(j+2) f_{j+2}` (formula (6.2-13), for
`L_n = -t^{n+1} ∂_t`: `L_n b_{i,m} = -m b_{i,n+m}` for `-1 ≤ n < -m`, `L_n b_{i,-n} = n(n+1)` for
`n > 0`, else `0`). The sign of the constant `n(n+1)` is that of the conformal vector (6.2-12) and
of the transformation formula (6.2-14): `∂_t + b_i(t)` is a connection on `Ω^{-⟨ρ, h_i⟩}`.
See more: frenkel-langlands-loop-groups, §6.2.4, unnumbered formulas (6.2-13), p. 190.
Catalogue: rt-con-quasi-conformal-der-o-action-v-kappa-c-mg-pi-0. -/
def piZeroGenerator (p : ι × ℕ) : k⟦X⟧ →ₗ[k] MvPolynomial (ι × ℕ) k :=
  (∑ a ∈ Finset.range (p.2 + 2),
      (-(p.2 + 1 : k)) • (coeff (R := k) a).smulRight (MvPolynomial.X (p.1, p.2 + 1 - a))) -
    ((p.2 + 1) * (p.2 + 2) : k) • (coeff (R := k) (p.2 + 2)).smulRight 1

/-- The `Der O`-action on the commutative vertex algebra `π₀ = k[b_{i,n}]_{n<0}` at the critical
level: `ξ ∈ Der O = Der_k k[[t]]` acts by the derivation of `π₀` with the values (6.2-13) on the
generators (the `κ → κc` limit of the conformal structures on `π₀^{κ-κc}`).
See more: frenkel-langlands-loop-groups, §6.2.4, unnumbered formulas (6.2-13), p. 190.
Catalogue: rt-con-quasi-conformal-der-o-action-v-kappa-c-mg-pi-0. -/
def piZeroDerivation :
    Derivation k k⟦X⟧ k⟦X⟧ →ₗ[k]
      Derivation k (MvPolynomial (ι × ℕ) k) (MvPolynomial (ι × ℕ) k) where
  toFun ξ := MvPolynomial.mkDerivation k fun p ↦ piZeroGenerator k ι p (ξ X)
  map_add' ξ η := MvPolynomial.derivation_ext fun p ↦ by
    simp only [Derivation.add_apply, MvPolynomial.mkDerivation_X, map_add]
  map_smul' c ξ := MvPolynomial.derivation_ext fun p ↦ by
    simp only [Derivation.smul_apply, MvPolynomial.mkDerivation_X, map_smul, RingHom.id_apply]

/-- The `Der O`-action on `M_𝔤 ⊗ π₀` at the critical level: the sum `ρ(ξ) ⊗ 1 + 1 ⊗ ξ|_{π₀}` of the
action `ρ` on `M_𝔤` (from its conformal vector) and `piZeroDerivation` on `π₀`.
See more: frenkel-langlands-loop-groups, §6.2.4, unnumbered formulas (6.2-13), p. 190.
Catalogue: rt-con-quasi-conformal-der-o-action-v-kappa-c-mg-pi-0. -/
def freeFieldDerivation {M : Type*} [AddCommGroup M] [Module k M]
    (ρ : Derivation k k⟦X⟧ k⟦X⟧ →ₗ[k] Module.End k M) :
    Derivation k k⟦X⟧ k⟦X⟧ →ₗ[k] Module.End k (M ⊗[k] MvPolynomial (ι × ℕ) k) :=
  LinearMap.rTensorHom (MvPolynomial (ι × ℕ) k) ∘ₗ ρ + LinearMap.lTensorHom M ∘ₗ
    { toFun := fun ξ ↦ (piZeroDerivation k ι ξ : Module.End k (MvPolynomial (ι × ℕ) k))
      map_add' := fun ξ η ↦ by rw [map_add, Derivation.coe_add_linearMap]
      map_smul' := fun c ξ ↦ by rw [map_smul, Derivation.coe_smul_linearMap, RingHom.id_apply] }

end PowerSeries

namespace CategoryTheory

open MonoidalLeftAction Functor.OplaxLeftLinear Functor.LaxMonoidal

variable {C V : Type*} (D : Type*) [Category C] [Category V] [Category D] [MonoidalCategory C]
  [MonoidalCategory V] [BraidedCategory V] [MonoidalLeftAction C D] [MonoidalLeftAction V D]
  [∀ c : C, (actionLeft D c).LeftLinear V] (F : C ⥤ V) [F.Monoidal]

/-- A Hecke eigenobject with eigenvalue `F` (`D^Hecke_{κc}-mod_χ` for `F = (-)_{F_0}`): an object
`M` with isomorphisms `α_V : H_V ⋆ M ≅ V_{F_0} ⊗ M` (`c ⊙ₗ M ≅ F c ⊙ₗ M`), natural in `V` and
compatible with the tensor structures: `α_{V ⊗ W}` is `α_W`, then `α_V` (moved past `W_{F_0} ⊗ -`
by `V`-linearity of `H_V ⋆ -`), the symmetry and `μ_F`; and `α_1` is the unitors and `ε_F`.
See more: frenkel-langlands-loop-groups, formula (10.3-24).
Catalogue: rt-def-hecke-eigenmodule-category-fixed-oper. -/
structure HeckeEigenobject where
  /-- The object `M`. -/
  obj : D
  /-- `α_V : H_V ⋆ M ≅ V_{F_0} ⊗ M`. -/
  iso (c : C) : c ⊙ₗ obj ≅ F.obj c ⊙ₗ obj
  iso_naturality {c c' : C} (f : c ⟶ c') :
    f ⊵ₗ obj ≫ (iso c').hom = (iso c).hom ≫ F.map f ⊵ₗ obj
  iso_tensor (c c' : C) : (iso (c ⊗ c')).hom = (αₗ c c' obj).hom ≫ c ⊴ₗ (iso c').hom ≫
    δₗ (actionLeft D c) (F.obj c') obj ≫ F.obj c' ⊴ₗ (iso c).hom ≫
      (αₗ (F.obj c') (F.obj c) obj).inv ≫ (β_ (F.obj c') (F.obj c)).hom ⊵ₗ obj ≫ μ F c c' ⊵ₗ obj
  iso_unit : (iso (𝟙_ C)).hom = (λₗ[C] obj).hom ≫ (λₗ[V] obj).inv ≫ ε F ⊵ₗ obj

namespace HeckeEigenobject

variable {D F}

/-- A morphism of Hecke eigenobjects: a morphism `f : M ⟶ N` with `α^N_V ∘ (H_V ⋆ f)` equal to
`(V_{F_0} ⊗ f) ∘ α^M_V` for every `V`.
See more: frenkel-langlands-loop-groups, formula (10.3-24).
Catalogue: rt-def-hecke-eigenmodule-category-fixed-oper. -/
@[ext]
structure Hom (X Y : HeckeEigenobject D F) where
  /-- The underlying morphism. -/
  hom : X.obj ⟶ Y.obj
  comm (c : C) : c ⊴ₗ hom ≫ (Y.iso c).hom = (X.iso c).hom ≫ F.obj c ⊴ₗ hom

/-- The category `D^Hecke_{κc}-mod_χ` of Hecke eigenobjects with eigenvalue `F`.
See more: frenkel-langlands-loop-groups, formula (10.3-24).
Catalogue: rt-def-hecke-eigenmodule-category-fixed-oper. -/
instance : Category (HeckeEigenobject D F) where
  Hom := Hom
  id X := ⟨𝟙 X.obj, fun c ↦ by simp only [actionHomRight_id, Category.id_comp, Category.comp_id]⟩
  comp f g := ⟨f.hom ≫ g.hom, fun c ↦ by
    rw [actionHomRight_comp, actionHomRight_comp, Category.assoc, g.comm, reassoc_of% (f.comm c)]⟩
  id_comp f := Hom.ext (Category.id_comp f.hom)
  comp_id f := Hom.ext (Category.comp_id f.hom)
  assoc f g h := Hom.ext (Category.assoc f.hom g.hom h.hom)

end HeckeEigenobject

end CategoryTheory
