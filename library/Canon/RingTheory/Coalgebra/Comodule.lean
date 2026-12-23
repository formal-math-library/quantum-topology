import Mathlib.RingTheory.Coalgebra.GroupLike
import Mathlib.LinearAlgebra.Dual.Defs

/-!
# Comodules over a coalgebra

Let `C` be a coalgebra over a commutative semiring `R`, with comultiplication `Δ` and counit `ε`.
A left comodule structure on an `R`-module `M` is a linear coaction `M → C ⊗ M` that is
coassociative and counital; a right comodule structure is a linear coaction `M → M ⊗ C` with
the mirrored laws. Both are structures on a given module, so that one module can carry several
coactions.

## Main definitions

* `LeftComodule R C M`, `RightComodule R C M`: left and right comodule structures on `M`.
* `LeftComodule.self`, `RightComodule.self`: the coalgebra as a comodule over itself, with the
  comultiplication as coaction.
* `RightComodule.matrixElement`: the element of `C` obtained from a coaction, a vector and a
  linear form.
* `IsSkewPrimitiveElem`, `Coalgebra.skewPrimitive`, `IsTrivialSkewPrimitiveElem`: the elements
  of a coalgebra that are skew-primitive with respect to two group-like elements.
-/

noncomputable section

open Coalgebra TensorProduct

section Comodule

variable (R C M : Type*) [CommSemiring R] [AddCommMonoid C] [Module R C] [Coalgebra R C]
  [AddCommMonoid M] [Module R M]

/-- A left comodule structure on the module `M` over the coalgebra `C`, where `R` is a
commutative semiring and `C` and `M` are `R`-modules on additive commutative monoids. It is a
linear coaction `coact : M → C ⊗ M` with two laws. The first says that `(Δ ⊗ id) ∘ coact`,
carried from `(C ⊗ C) ⊗ M` to `C ⊗ (C ⊗ M)` by the associator, is `(id ⊗ coact) ∘ coact`. The
second says that `(ε ⊗ id) ∘ coact`, followed by the identification `R ⊗ M ≅ M`, is the identity
of `M`.

See more: egno-tensor-categories p.29
See more: egno-tensor-categories p.29 -/
structure LeftComodule where
  /-- The coaction `M → C ⊗ M`. -/
  coact : M →ₗ[R] C ⊗[R] M
  /-- Coassociativity, read in `C ⊗ (C ⊗ M)`. -/
  coassoc : TensorProduct.assoc R C C M ∘ₗ (comul (R := R) (A := C)).rTensor M ∘ₗ coact =
    coact.lTensor C ∘ₗ coact
  /-- Counitality: the counit applied to the left factor of a coaction gives back the vector. -/
  counit_coact : TensorProduct.lid R M ∘ₗ (counit (R := R) (A := C)).rTensor M ∘ₗ coact =
    LinearMap.id

/-- A right comodule structure on the module `M` over the coalgebra `C`, where `R` is a
commutative semiring and `C` and `M` are `R`-modules on additive commutative monoids. It is a
linear coaction `coact : M → M ⊗ C` with two laws. The first says that `(coact ⊗ id) ∘ coact`,
carried from `(M ⊗ C) ⊗ C` to `M ⊗ (C ⊗ C)` by the associator, is `(id ⊗ Δ) ∘ coact`. The second
says that `(id ⊗ ε) ∘ coact`, followed by the identification `M ⊗ R ≅ M`, is the identity of
`M`.

See more: egno-tensor-categories p.29
See more: egno-tensor-categories p.29 -/
structure RightComodule where
  /-- The coaction `M → M ⊗ C`. -/
  coact : M →ₗ[R] M ⊗[R] C
  /-- Coassociativity, read in `M ⊗ (C ⊗ C)`. -/
  coassoc : TensorProduct.assoc R M C C ∘ₗ coact.rTensor C ∘ₗ coact =
    (comul (R := R) (A := C)).lTensor M ∘ₗ coact
  /-- Counitality: the counit applied to the right factor of a coaction gives back the
  vector. -/
  coact_counit : TensorProduct.rid R M ∘ₗ (counit (R := R) (A := C)).lTensor M ∘ₗ coact =
    LinearMap.id

/-- The coalgebra `C` as a left comodule over itself: the coaction is the comultiplication.

See more: egno-tensor-categories p.29 -/
def LeftComodule.self : LeftComodule R C C where
  coact := comul
  coassoc := Coalgebra.coassoc
  counit_coact := LinearMap.ext fun c => by
    rw [LinearMap.comp_apply, LinearMap.comp_apply, rTensor_counit_comul, LinearEquiv.coe_coe,
      lid_tmul, one_smul, LinearMap.id_apply]

/-- The coalgebra `C` as a right comodule over itself: the coaction is the comultiplication. -/
def RightComodule.self : RightComodule R C C where
  coact := comul
  coassoc := Coalgebra.coassoc
  coact_counit := LinearMap.ext fun c => by
    rw [LinearMap.comp_apply, LinearMap.comp_apply, lTensor_counit_comul, LinearEquiv.coe_coe,
      rid_tmul, one_smul, LinearMap.id_apply]

variable {R C M}

/-- The matrix element of a right comodule at a linear form `f` and a vector `m`: the element
`(f ⊗ id) (coact m)` of `R ⊗ C`, read in `C`. If `coact m = ∑ mᵢ ⊗ cᵢ`, it is
`∑ f (mᵢ) • cᵢ`. -/
def RightComodule.matrixElement (P : RightComodule R C M) (f : Module.Dual R M) (m : M) : C :=
  TensorProduct.lid R C (f.rTensor C (P.coact m))

end Comodule

section SkewPrimitive

variable (R : Type*) {C : Type*} [CommSemiring R] [AddCommMonoid C] [Module R C] [Coalgebra R C]

/-- The element `x` of the coalgebra `C` is skew-primitive with respect to the group-like
elements `g` and `h`: its comultiplication is `g ⊗ x + x ⊗ h`. -/
def IsSkewPrimitiveElem (g h : GroupLike R C) (x : C) : Prop :=
  comul (R := R) x = (g : C) ⊗ₜ[R] x + x ⊗ₜ[R] (h : C)

/-- The submodule of the elements of `C` that are skew-primitive with respect to the group-like
elements `g` and `h`. -/
def Coalgebra.skewPrimitive (g h : GroupLike R C) : Submodule R C where
  carrier := {x | IsSkewPrimitiveElem R g h x}
  add_mem' {a b} ha hb := by
    change comul (R := R) (a + b) = (g : C) ⊗ₜ[R] (a + b) + (a + b) ⊗ₜ[R] (h : C)
    rw [map_add, show comul (R := R) a = _ from ha, show comul (R := R) b = _ from hb, tmul_add,
      add_tmul, add_add_add_comm]
  zero_mem' := by
    change comul (R := R) (0 : C) = (g : C) ⊗ₜ[R] (0 : C) + (0 : C) ⊗ₜ[R] (h : C)
    rw [map_zero, tmul_zero, zero_tmul, add_zero]
  smul_mem' c x hx := by
    change comul (R := R) (c • x) = (g : C) ⊗ₜ[R] (c • x) + (c • x) ⊗ₜ[R] (h : C)
    rw [map_smul, show comul (R := R) x = _ from hx, smul_add, tmul_smul, smul_tmul' c x]

/-- Membership in the submodule of skew-primitive elements is the defining equation. -/
@[simp]
theorem Coalgebra.mem_skewPrimitive {g h : GroupLike R C} {x : C} :
    x ∈ Coalgebra.skewPrimitive R g h ↔ IsSkewPrimitiveElem R g h x :=
  Iff.rfl

end SkewPrimitive

section TrivialSkewPrimitive

variable (R : Type*) {C : Type*} [CommRing R] [AddCommGroup C] [Module R C] [Coalgebra R C]

/-- The element `x` is a trivial skew-primitive element with respect to the group-like elements
`g` and `h`: a scalar multiple of `g - h`. -/
def IsTrivialSkewPrimitiveElem (g h : GroupLike R C) (x : C) : Prop :=
  ∃ c : R, c • ((g : C) - (h : C)) = x

end TrivialSkewPrimitive
