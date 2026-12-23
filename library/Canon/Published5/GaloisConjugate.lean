import Canon.KazhdanWenzl.BraidedCategorification
import Canon.Lemmas.TensorCat.LinearTwist

/-!
# Galois conjugates of braided categorifications

A semisimple braided tensor category is given by numbers: the structure constants of its
composition and of its tensor product on bases of the morphism spaces, among them the
`6j`-symbols and the eigenvalues of the braiding. An automorphism `σ` of the ground field applied
to all of them gives another braided tensor category with the same fusion rules, the Galois
conjugate. No bases have to be chosen for this: the conjugate is the same category in which the
scalar `σ a` multiplies a morphism as `a` did before.

* `Published5.galoisConjugate σ 𝒞`: the Galois conjugate by `σ` of the braided
  categorification `𝒞`.
-/

open CategoryTheory MonoidalCategory TubaWenzl TensorCat

namespace Published5

universe w' w v u

variable {k : Type w'} [Field k]

/-- A vector space of finite dimension keeps a finite dimension when the scalars act through an
automorphism of the field. -/
theorem finite_compHom (σ : k ≃+* k) (V : Type v) [AddCommGroup V] [m : Module k V]
    [h : Module.Finite k V] : @Module.Finite k V _ _ (Module.compHom V (σ : k →+* k)) :=
  @Module.Finite.of_surjective k V _ _ m k V _ _ (Module.compHom V (σ : k →+* k)) σ.symm h
    (@LinearMap.mk k k _ _ _ V V _ _ m (Module.compHom V (σ : k →+* k)) (.id V)
      fun a f => (congrArg (· • f) (σ.apply_symm_apply a)).symm) Function.surjective_id

/-- A tensor category remains one when its scalars act through an automorphism of the field. -/
theorem isTensor_linearTwist (σ : k ≃+* k) (C : Type u) [Category.{v} C] [Preadditive C]
    [Linear k C] [MonoidalCategory C] (h : IsTensor k C) :
    IsTensor k (LinearTwist (σ : k →+* k) C) :=
  have := h.finite_hom
  have := h.monoidalPreadditiveB
  have := h.monoidalLinear
  have hp : MonoidalPreadditive (LinearTwist (σ : k →+* k) C) := h.monoidalPreadditiveB
  { abelian := h.abelian
    finite_hom := fun X Y => finite_compHom σ ((show C from X) ⟶ (show C from Y))
    hasFiniteLength := h.hasFiniteLength
    rigid := h.rigid
    monoidalPreadditiveB := hp
    monoidalLinear :=
      { whiskerLeft_smul := fun X _ _ a f => MonoidalLinear.whiskerLeft_smul (C := C) X (σ a) f
        smul_whiskerRight := fun a _ _ f X => MonoidalLinear.smul_whiskerRight (C := C) (σ a) f X }
    unit_end := h.unit_end.comp σ.bijective }

variable [IsAlgClosed k] {A : Type w} [Ring A] {B : Set A}

/-- The **Galois conjugate** of a braided categorification by an automorphism `σ` of the ground
field: the same category with the same tensor product, braiding and identification of the ring,
in which the scalar `σ a` multiplies a morphism as `a` did. The numbers that present the category
in bases of its morphism spaces, such as the `6j`-symbols and the eigenvalues of the braiding, are
thereby replaced with their images under `σ`.

Convention: `σ` is an automorphism of the whole algebraically closed field, not only of the number field that the presenting numbers generate; no pivotal structure is part of the data.

See more: fghttw-galois-conjugates-topological p.11
See more: egno-tensor-categories p.302 -/
def galoisConjugate (σ : k ≃+* k) (𝒞 : BraidedCategorification.{w', w, v, u} k B) :
    BraidedCategorification.{w', w, v, u} k B where
  C := LinearTwist (σ.symm : k →+* k) 𝒞.C
  category := LinearTwist.category _ _
  abelian := 𝒞.abelian
  isSemisimple := 𝒞.isSemisimple
  linear := LinearTwist.linear _ _
  monoidal := LinearTwist.monoidalCategory _ _
  braided := LinearTwist.braidedCategory _ _
  isTensor := isTensor_linearTwist σ.symm 𝒞.C 𝒞.isTensor
  iso := 𝒞.iso

end Published5
