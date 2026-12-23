/-
Tests for the group of invertible objects.
-/
import Canon.Lemmas.TensorCat.SimpleGroup
import Canon.Lemmas.TensorCat.UniversalGrading.InvertibleDual
import Canon.TensorCat.InvertibleClasses
import Mathlib.CategoryTheory.Monoidal.Discrete
import Mathlib.SetTheory.Cardinal.Finite

/-!
# Tests for the group of invertible objects

* The classes in the group are those of the invertible objects; the product is the tensor
  product; with a braiding one inverse suffices and the group is abelian; in a fusion category
  it is finite.
* Values: the discrete category of a group gives back the group, that of the additive natural
  numbers has only the class of the unit, and `G`-graded vector spaces with associator twisted
  by a 3-cocycle give `G`.
-/

namespace TensorCat.InvertibleClassesSanity

open CategoryTheory MonoidalCategory

universe w v u

section General

variable {C : Type u} [Category.{v} C] [MonoidalCategory C]

/-- An object has a class in the group exactly when it is invertible. -/
theorem exists_coe_eq_iff (X : C) :
    (∃ a : InvertibleClasses C, (a : Skeleton C) = toSkeleton X) ↔ IsInvertible X := by
  refine Iff.trans ?_ ((isUnit_toSkeleton_iff X).trans (exists_exactPairing_isIso_iff X).symm)
  exact ⟨fun ⟨a, ha⟩ => ha ▸ a.isUnit, fun h => ⟨h.unit, rfl⟩⟩

/-- The product is the tensor product, and the unit is the class of the unit object. -/
theorem coe_mul_and_one {a b : InvertibleClasses C} {X Y : C}
    (ha : (a : Skeleton C) = toSkeleton X) (hb : (b : Skeleton C) = toSkeleton Y) :
    ((a * b : InvertibleClasses C) : Skeleton C) = toSkeleton (X ⊗ Y) ∧
      ((1 : InvertibleClasses C) : Skeleton C) = toSkeleton (𝟙_ C) := by
  refine ⟨?_, Skeleton.one_eq⟩
  rw [Units.val_mul, ha, hb, Skeleton.toSkeleton_tensorObj]

/-- With a braiding a one-sided inverse is enough, and the group is abelian. -/
theorem braided_comm_and_mem [BraidedCategory C] :
    (∀ a b : InvertibleClasses C, a * b = b * a) ∧
      ∀ X Y : C, Nonempty (X ⊗ Y ≅ 𝟙_ C) →
        ∃ a : InvertibleClasses C, (a : Skeleton C) = toSkeleton X := by
  refine ⟨fun a b => Units.ext (mul_comm (a : Skeleton C) b), fun X Y ⟨e⟩ => ?_⟩
  exact (exists_coe_eq_iff X).2 ((exists_exactPairing_isIso_iff X).2
    ⟨Y, ⟨e⟩, ⟨(β_ Y X) ≪≫ e⟩⟩)

/-- A fusion category over an algebraically closed field of characteristic zero has finitely many
classes of invertible objects. -/
theorem finite_of_isFusion (k : Type w) [Field k] [IsAlgClosed k] [CharZero k] {D : Type u}
    [Category.{v} D] [Preadditive D] [Linear k D] [MonoidalCategory D] [IsFusion k D] :
    Finite (InvertibleClasses D) :=
  finite_units_skeleton k

end General

/-- The class of an element of a monoid, in the discrete monoidal category on it. -/
theorem toSkeleton_discrete_injective (M : Type) [Monoid M] :
    Function.Injective fun a : M => toSkeleton (Discrete.mk a) := fun _ _ h =>
  Discrete.eq_of_hom (Quotient.exact h).some.hom

/-- The discrete category of a group of order three has three classes of invertible objects. -/
theorem natCard_discrete_zmod_three :
    Nat.card (InvertibleClasses (Discrete (Multiplicative (ZMod 3)))) = 3 := by
  let f : Multiplicative (ZMod 3) →* Skeleton (Discrete (Multiplicative (ZMod 3))) :=
    { toFun := fun a => toSkeleton (Discrete.mk a)
      map_one' := Skeleton.one_eq.symm
      map_mul' := fun a b => (Skeleton.toSkeleton_tensorObj (Discrete.mk a) (Discrete.mk b)) }
  have hf : Function.Bijective f := ⟨toSkeleton_discrete_injective _, fun x =>
    Quotient.inductionOn x fun X => ⟨X.as, rfl⟩⟩
  rw [Nat.card_congr ((Units.mapEquiv (MulEquiv.ofBijective f hf)).symm.trans
    toUnits.symm).toEquiv]
  rw [Nat.card_congr Multiplicative.toAdd, Nat.card_zmod]

/-- **Not every class is invertible**: in the discrete category of the additive natural numbers
only the class of the unit object is. -/
theorem natCard_discrete_nat :
    Nat.card (InvertibleClasses (Discrete (Multiplicative ℕ))) = 1 := by
  rw [Nat.card_eq_one_iff_exists]
  refine ⟨1, fun a => Units.ext ?_⟩
  obtain ⟨⟨m⟩, hm⟩ := Quotient.exists_rep (a : Skeleton (Discrete (Multiplicative ℕ)))
  obtain ⟨⟨n⟩, hn⟩ := Quotient.exists_rep
    ((a⁻¹ : InvertibleClasses _) : Skeleton (Discrete (Multiplicative ℕ)))
  change toSkeleton _ = _ at hm hn
  have h : toSkeleton (Discrete.mk (m * n)) = toSkeleton (Discrete.mk 1) := by
    refine (Skeleton.toSkeleton_tensorObj (Discrete.mk m) (Discrete.mk n)).trans ?_
    rw [hm, hn, ← Units.val_mul, mul_inv_cancel, Units.val_one]
    exact Skeleton.one_eq
  have hmn := congrArg Multiplicative.toAdd (toSkeleton_discrete_injective _ h)
  rw [← hm, Units.val_one, Skeleton.one_eq]
  have h0 : m = 1 :=
    Multiplicative.toAdd.injective (by simp only [toAdd_mul, toAdd_one] at hmn ⊢; omega)
  rw [h0]
  rfl

/-- **The example of the sources**: the invertible objects of `G`-graded vector spaces, with
associator twisted by any 3-cocycle, form the group `G`. -/
theorem nonempty_mulEquiv_vecG (k : Type) [Field k] {G : Type} [Group G] [Finite G]
    (ω : groupCohomology.mulCocycles₃ G kˣ) :
    Nonempty (InvertibleClasses (VecG k ω) ≃* G) :=
  ⟨(MulEquiv.ofBijective _ ((VecG.isGroupOfSimples_single k ω).toUnitsSkeleton_bijective
    (VecG.isGroupOfSimples_single k ω).simple_unit)).symm⟩

end TensorCat.InvertibleClassesSanity
