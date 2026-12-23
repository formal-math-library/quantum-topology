import Canon.Other.Proofs.Lemmas.TQFT.Extended.StellarModel.Circle
import Canon.Other.Proofs.Lemmas.TQFT.Extended.StellarModel.Symmetry
import Canon.Other.Proofs.Lemmas.TQFT.Extended.StellarModel.Morse

/-!
# Cells at a circle of a stellar algebra

The elements of a circle of a stellar algebra are those of the algebra modulo commutators. So any
death of a circle is a trace; if it does not see which elbow was twisted, the trace is compatible
with the stellar structure. Any birth of a circle comes from an element of the algebra, which a
separability tensor determines modulo commutators.
-/

universe u

namespace Canon.Alg2

open CategoryTheory Bicategory MulOpposite
open Canon.SymmetricMonoidalBicategoryData
open scoped TensorProduct

variable {k : Type u} [CommRing k] {A : Alg2 k} (s : A ≌ opp A)

/-- The element of a circle with a given value, as a linear map. -/
noncomputable def circleEltMap : A →ₗ[k] space (coevMor s ≫ evMor s) :=
  (circleMap s).comp ((app s.counit.inv).comp (opLin A).toLinearMap)

lemma circleEltMap_apply (z : A) : circleEltMap s z = circleElt s z := rfl

/-- The element of a circle made of two given elements. -/
lemma circleEltMap_counitPairing (m : space s.hom) (n : space s.inv) :
    circleEltMap s ((opLin A).symm (counitPairing s m n)) =
      cmk (coevMor s) (evMor s) (evElt s m) (coevElt s n) := by
  refine Eq.trans ?_ (circleMap_cmk s m n)
  refine congrArg (circleMap s) ?_
  show app s.counit.inv (opLin A ((opLin A).symm (counitPairing s m n))) = _
  rw [LinearEquiv.apply_symm_apply]
  exact app_inv_app_hom s.counit (cmk s.inv s.hom m n)

/-- Every element of a circle comes from the algebra. -/
lemma surjective_circleEltMap : Function.Surjective (circleEltMap s) := fun x => by
  induction x using cmk_induction with
  | zero => exact ⟨0, map_zero _⟩
  | add x y hx hy =>
    obtain ⟨a, ha⟩ := hx
    obtain ⟨b, hb⟩ := hy
    exact ⟨a + b, (map_add _ a b).trans (congrArg₂ (· + ·) ha hb)⟩
  | tmul m n =>
    obtain ⟨m, rfl⟩ := (evElt s).surjective m
    obtain ⟨n, rfl⟩ := (coevElt s).surjective n
    exact ⟨_, circleEltMap_counitPairing s m n⟩

set_option backward.isDefEq.respectTransparency false in
/-- A circle does not see the order of a product. -/
lemma circleEltMap_mul (a b : A) : circleEltMap s (a * b) = circleEltMap s (b * a) := by
  obtain ⟨x, rfl⟩ : ∃ x, (opLin A).symm x = a := ⟨opLin A a, (opLin A).symm_apply_apply a⟩
  induction x using counitPairing_induction s with
  | zero => simp
  | add x y hx hy => simp only [map_add, add_mul, mul_add, hx, hy]
  | pairing m n =>
    have h₁ : (opLin A).symm (counitPairing s m n) * b =
        (opLin A).symm (counitPairing s (lact s.hom (opLin A b) m) n) := by
      rw [counitPairing_lact, opLin_symm_mul, LinearEquiv.symm_apply_apply]
    have h₂ : b * (opLin A).symm (counitPairing s m n) =
        (opLin A).symm (counitPairing s m (ract s.inv n (opLin A b))) := by
      rw [counitPairing_ract, opLin_symm_mul, LinearEquiv.symm_apply_apply]
    rw [h₁, h₂, circleEltMap_counitPairing, circleEltMap_counitPairing]
    have h := cmk_ract (f := coevMor s) (g := evMor s) (evElt s m) ((1 : A) ⊗ₜ[k] b) (coevElt s n)
    rw [ract_evElt, lact_coevElt, ract_one, lact_one] at h
    exact h

/-- An element of the algebra is fixed in the circle by a separability tensor. -/
lemma circleEltMap_exchangeSandwich {e : A ⊗[k] A} {z : A} (hz : sandwich e z = 1) (a : A) :
    circleEltMap s (z * exchangeSandwich e a) = circleEltMap s a := by
  obtain ⟨T, hT⟩ := TensorProduct.exists_finset e
  have h : ∀ i : A × A, circleEltMap s (z * exchangeSandwich (i.1 ⊗ₜ[k] i.2) a) =
      circleEltMap s (a * sandwich (i.1 ⊗ₜ[k] i.2) z) := fun i => by
    rw [exchangeSandwich_tmul, sandwich_tmul, ← mul_assoc z i.2, circleEltMap_mul, mul_assoc]
  conv_rhs => rw [← mul_one a, ← hz]
  rw [hT]
  simp only [map_sum, LinearMap.sum_apply, Finset.mul_sum, h]

/-- Two elements inverting the window of a tensor have the same birth of a circle. -/
lemma cupHom_congr {e : A ⊗[k] A} {z z' : A} (hz : sandwich e z = 1)
    (hz' : exchangeSandwich e z' = 1) : cupHom s z' = cupHom s z := by
  have h : circleElt s z' = circleElt s z := by
    rw [← circleEltMap_apply, ← circleEltMap_apply, ← circleEltMap_exchangeSandwich s hz z',
      hz', mul_one]
  refine hom₂_ext fun x => ?_
  exact congrArg (fun q => (show k from x) • q) h

/-- Every birth of a circle comes from an element of the algebra. -/
lemma exists_eq_cupHom (φ : 𝟙 (unit : Alg2 k) ⟶ coevMor s ≫ evMor s) :
    ∃ z, φ = cupHom s z := by
  obtain ⟨z, hz⟩ := surjective_circleEltMap s (app φ (1 : k))
  refine ⟨z, hom₂_ext fun x => ?_⟩
  refine Eq.trans ?_ (congrArg (fun q => (show k from x) • q) hz.symm)
  exact (congrArg (app φ) (mul_one (show k from x)).symm).trans
    (map_smul (app φ) (show k from x) (1 : k))

/-- The trace of a death of a circle. -/
noncomputable def capTrace (φ : coevMor s ≫ evMor s ⟶ 𝟙 (unit : Alg2 k)) : A →ₗ[k] k :=
  (app φ).comp (circleEltMap s)

lemma isSymmetricTrace_capTrace (φ : coevMor s ≫ evMor s ⟶ 𝟙 (unit : Alg2 k)) :
    IsSymmetricTrace (capTrace s φ) := fun a b =>
  congrArg (app φ) (circleEltMap_mul s a b)

lemma capTrace_counitPairing (φ : coevMor s ≫ evMor s ⟶ 𝟙 (unit : Alg2 k)) (m : space s.hom)
    (n : space s.inv) :
    capTrace s φ ((opLin A).symm (counitPairing s m n)) =
      app φ (cmk (coevMor s) (evMor s) (evElt s m) (coevElt s n)) :=
  congrArg (app φ) (circleEltMap_counitPairing s m n)

end Canon.Alg2

namespace Canon.StellarStructure

open CategoryTheory Bicategory Alg2
open Canon.SymmetricMonoidalBicategoryData

variable {k : Type u} [CommRing k] {A : Alg2 k} (S : StellarStructure A)
  (φ : coevMor S.context ≫ evMor S.context ⟶ 𝟙 (unit : Alg2 k))
  (h : coevMor S.context ◁ S.evTwistIso.inv ≫ φ =
    (α_ (coevMor S.context) (braiding A A) (evMor S.context)).inv ≫
      S.coevTwistIso.inv ▷ evMor S.context ≫ φ)
include h

set_option backward.isDefEq.respectTransparency false in
/-- A death which does not see the twisted elbow does not see two flips. -/
lemma cap_flip (m : space S.context.hom) (n : space S.context.inv) :
    app φ (cmk (coevMor S.context) (evMor S.context) (evElt S.context (S.flip m))
        (coevElt S.context (S.flipInv n))) =
      app φ (cmk (coevMor S.context) (evMor S.context) (evElt S.context m)
        (coevElt S.context n)) := by
  have h' : φ = coevMor S.context ◁ S.evTwistIso.hom ≫
      (α_ (coevMor S.context) (braiding A A) (evMor S.context)).inv ≫
        S.coevTwistIso.inv ▷ evMor S.context ≫ φ := by
    rw [← h, ← whiskerLeft_comp_assoc, Iso.hom_inv_id, whiskerLeft_id, Category.id_comp]
  conv_rhs => rw [h']
  simp only [app_comp, app_whiskerLeft_cmk]
  rw [app_evTwistIso, app_associator_inv_cmk, app_whiskerRight_cmk, app_coevTwistIso_inv]

/-- The trace of such a death, on the pairing into the algebra. -/
lemma capTrace_unitPairing (n : space S.context.inv) (m : space S.context.hom) :
    capTrace S.context φ (unitPairing S.context n m) =
      app φ (cmk (coevMor S.context) (evMor S.context) (evElt S.context m)
        (coevElt S.context n)) := by
  rw [← S.cap_flip φ h m n, ← capTrace_counitPairing, S.counitPairing_eq, flip_flip,
    flipInv_flipInv, LinearEquiv.symm_apply_apply]

/-- The trace does not see in which algebra elements are paired. -/
lemma capTrace_counitPairing_eq (n : space S.context.inv) (m : space S.context.hom) :
    capTrace S.context φ ((opLin A).symm (counitPairing S.context m n)) =
      capTrace S.context φ (unitPairing S.context n m) := by
  rw [capTrace_counitPairing, S.capTrace_unitPairing φ h]

/-- The trace does not see which of two paired elements was flipped. -/
lemma capTrace_flipInv (n : space S.context.inv) (m : space S.context.hom) :
    capTrace S.context φ (unitPairing S.context (S.flipInv n) m) =
      capTrace S.context φ (unitPairing S.context n (S.flip m)) := by
  rw [S.capTrace_unitPairing φ h, S.capTrace_unitPairing φ h, ← S.cap_flip φ h m (S.flipInv n),
    flipInv_flipInv]

/-- Such a death is that of its trace. -/
lemma eq_capHom : φ = capHom S.context (isSymmetricTrace_capTrace S.context φ) := by
  refine hom₂_ext fun x => ?_
  induction x using cmk_induction with
  | zero => exact (map_zero _).trans (map_zero _).symm
  | add x y hx hy =>
    exact (map_add _ x y).trans ((congrArg₂ (· + ·) hx hy).trans (map_add _ x y).symm)
  | tmul m n =>
    obtain ⟨m, rfl⟩ := (evElt S.context).surjective m
    obtain ⟨n, rfl⟩ := (coevElt S.context).surjective n
    exact ((app_capHom _ _ m n).trans (S.capTrace_unitPairing φ h n m)).symm

end Canon.StellarStructure
