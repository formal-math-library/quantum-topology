import Canon.CategoryTheory.Monoidal.AlgebraObject.Braided
import Canon.CategoryTheory.Monoidal.Module.TwistedBimodule
import Canon.NumberTheory.HabiroRing.Basic
import Canon.RepresentationTheory.QuantumGroup.HabiroLe.BraidAction
import Canon.RepresentationTheory.QuantumGroup.LusztigForm


noncomputable section

open TensorProduct CategoryTheory MonoidalCategory
open scoped Matrix

universe u v

namespace QuantumGroup

variable (k : Type u) [Field k] {I : Type} (A : Matrix I I ℤ) (d : I → ℕ)

def frobeniusSublattice (B : (I → ℤ) →+ (I → ℤ) →+ ℤ) (ℓ : ℕ) : AddSubgroup (I → ℤ) where
  carrier := {l | ∀ m, (ℓ : ℤ) ∣ 2 * B l m}
  zero_mem' m := by simp only [map_zero, AddMonoidHom.zero_apply, mul_zero, dvd_zero]
  add_mem' {a b} ha hb m := by
    simp only [map_add, AddMonoidHom.add_apply, mul_add]; exact dvd_add (ha m) (hb m)
  neg_mem' {a} ha m := by
    simp only [map_neg, AddMonoidHom.neg_apply, mul_neg, dvd_neg]; exact ha m

@[simp] lemma mem_frobeniusSublattice (B : (I → ℤ) →+ (I → ℤ) →+ ℤ) (ℓ : ℕ) (l : I → ℤ) :
    l ∈ frobeniusSublattice B ℓ ↔ ∀ m, (ℓ : ℤ) ∣ 2 * B l m := Iff.rfl

end QuantumGroup

namespace CategoryTheory.BraidedCategory

variable {𝒜 : Type u} [Category.{v} 𝒜] [MonoidalCategory 𝒜]

def coendOperator [BraidedCategory 𝒜] {F : 𝒜} [MonObj F] (M : Mod 𝒜 F) (V W : 𝒜) [ExactPairing W V]
    (j : V ⊗ W ⟶ F) : M.X ⊗ V ⟶ M.X ⊗ V :=
  (ρ_ _).inv ≫ (_ ◁ η_ W V) ≫ (α_ _ _ _).inv ≫
    ((((β_ M.X V).hom ▷ W) ≫ (α_ V M.X W).hom ≫ (V ◁ (β_ W M.X).inv) ≫ (α_ V W M.X).inv) ▷ V) ≫
    ((j ▷ M.X) ▷ V) ≫ (ModObj.smul (M := F) (X := M.X) ▷ V)

instance CoendAlgebra.monObj [BraidedCategory 𝒜] (F : CoendAlgebra 𝒜) : MonObj F.X where
  one := F.one
  mul := F.mul
  one_mul := F.one_mul
  mul_one := F.mul_one
  mul_assoc := F.mul_assoc

def CoendAlgebra.operator [BraidedCategory 𝒜] (F : CoendAlgebra 𝒜) (M : Mod 𝒜 F.X) (V : 𝒜)
    [HasLeftDual V] : M.X ⊗ V ⟶ M.X ⊗ V :=
  coendOperator M V (ᘁV) (F.ι (ᘁV))

structure ActionAutomorphism (B : 𝒜) [MonObj B] where
  app (M : Mod 𝒜 B) (V : 𝒜) : M.X ⊗ V ≅ M.X ⊗ V
  naturality_left {M N : Mod 𝒜 B} (f : M ⟶ N) (V : 𝒜) :
    (f.hom ▷ V) ≫ (app N V).hom = (app M V).hom ≫ (f.hom ▷ V)
  naturality_right (M : Mod 𝒜 B) {V V' : 𝒜} (g : V ⟶ V') :
    (M.X ◁ g) ≫ (app M V').hom = (app M V).hom ≫ (M.X ◁ g)
  linear (M : Mod 𝒜 B) (V : 𝒜) :
    (B ◁ (app M V).hom) ≫ (α_ B M.X V).inv ≫ (ModObj.smul (M := B) (X := M.X) ▷ V) =
      (α_ B M.X V).inv ≫ (ModObj.smul (M := B) (X := M.X) ▷ V) ≫ (app M V).hom

def rhoComponent {B : 𝒜} [MonObj B] (Γ : ActionAutomorphism B) (V U : 𝒜) [ExactPairing V U] :
    U ⊗ V ⟶ B :=
  (λ_ _).inv ≫ (MonObj.one (X := B) ▷ _) ≫ (α_ _ _ _).inv ≫
    ((Γ.app (Mod.regular B) U).hom ▷ V) ≫ (α_ _ _ _).hom ≫ (B ◁ ε_ V U) ≫ (ρ_ B).hom

def CoendAlgebra.rho [BraidedCategory 𝒜] (F : CoendAlgebra 𝒜) {B : 𝒜} [MonObj B]
    (Γ : ActionAutomorphism B) : F.X ⟶ B :=
  (F.universal B (fun V _ => rhoComponent Γ V Vᘁ) fun V W _ _ f => by
    have h := congrArg (· ▷ V) (Γ.naturality_right (Mod.regular B) (rightAdjointMate f))
    simp only [comp_whiskerRight] at h
    simp only [rhoComponent]
    rw [leftUnitor_inv_naturality_assoc, whisker_exchange_assoc,
      associator_inv_naturality_middle_assoc]
    erw [reassoc_of% h, associator_naturality_middle_assoc, ← whiskerLeft_comp_assoc,
      rightAdjointMate_comp_evaluation, whiskerLeft_comp_assoc,
      ← associator_naturality_right_assoc, ← whisker_exchange_assoc,
      ← associator_inv_naturality_right_assoc, ← whisker_exchange_assoc,
      ← leftUnitor_inv_naturality_assoc]
    rfl).exists.choose

end CategoryTheory.BraidedCategory

namespace Polynomial

variable (R : Type*) [CommRing R] (q : R)

def qPowerPochhammer (n : ℕ) : R[X] := ∏ i ∈ Finset.range n, (X - C (q ^ (i + 1)))

def qPowerCompletion : Subring (∀ n : ℕ, R[X] ⧸ Ideal.span {qPowerPochhammer R q n}) where
  carrier := {f | ∀ m n (h : m ≤ n), Ideal.Quotient.factor
    (show Ideal.span {qPowerPochhammer R q n} ≤ Ideal.span {qPowerPochhammer R q m} from
      Ideal.span_singleton_le_span_singleton.2 <|
        Finset.prod_dvd_prod_of_subset _ _ _ (Finset.range_subset_range.2 h)) (f n) = f m}
  one_mem' := fun m n h => by simp only [Pi.one_apply, map_one]
  mul_mem' := fun ha hb m n h => by simp only [Pi.mul_apply, map_mul, ha m n h, hb m n h]
  zero_mem' := fun m n h => by simp only [Pi.zero_apply, map_zero]
  add_mem' := fun ha hb m n h => by simp only [Pi.add_apply, map_add, ha m n h, hb m n h]
  neg_mem' := fun ha m n h => by simp only [Pi.neg_apply, map_neg, ha m n h]

def toQPowerCompletion : R[X] →+* qPowerCompletion R q :=
  (RingHom.pi fun n => Ideal.Quotient.mk (Ideal.span {qPowerPochhammer R q n})).codRestrict _
    fun f m n h => by simp only [RingHom.pi_apply, Ideal.Quotient.factor_mk]

end Polynomial

namespace HabiroRing

open Polynomial

abbrev polynomialCompletion : Subring (∀ n : ℕ, HabiroRing[X] ⧸
    Ideal.span {qPowerPochhammer HabiroRing (toCyclotomicCompletion ℤ X) n}) :=
  qPowerCompletion HabiroRing (toCyclotomicCompletion ℤ X)

end HabiroRing
