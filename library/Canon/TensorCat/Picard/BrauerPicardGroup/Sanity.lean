/-
Tests for the Brauer–Picard group.
-/
import Canon.Lemmas.TensorCat.Picard.InvertibleBimodule
import Canon.TensorCat.Picard.BrauerPicardGroup

/-!
# Tests for the Brauer–Picard group

* Two invertible bimodule categories have one class exactly when they are equivalent.
* The class of a product is the product of the classes, every product exists, and the class of
  `C` is the identity.
* The lines of `ℤ/3` have more than one class.
* The group is that of the classes of objects in every presentation of the categorical group.
-/

noncomputable section

namespace TensorCat.BrauerPicardGroupSanity

open CategoryTheory MonoidalCategory EquivClassCat

universe u

variable {k : Type u} [Field k] {C : FinTensorCat.{u, u, u + 1} k}

attribute [local instance] BrauerPicardClasses.group

/-- One class means equivalent bimodule categories. -/
theorem mk_eq_mk_iff (M N : (brauerPicardClass k C).Obj) :
    BrauerPicardClasses.mk M = BrauerPicardClasses.mk N ↔ M.1.IsEquivalent N.1 := by
  refine ⟨fun h => ?_, fun h => Quot.sound h⟩
  obtain ⟨e⟩ := _root_.Quotient.exact
    (congrArg Units.val (congrArg BrauerPicardClasses.toUnit h))
  exact ⟨rep e.hom, Class.rep_isEquivalence e.hom⟩

/-- Multiplication is the relative tensor product. -/
theorem mk_mul_mk {M N P : (brauerPicardClass k C).Obj}
    (c : FinBimodCat.Composite M.1 N.1 P.1) :
    BrauerPicardClasses.mk M * BrauerPicardClasses.mk N = BrauerPicardClasses.mk P := by
  apply BrauerPicardClasses.toUnit_bijective.1
  refine ((Equiv.ofBijective _ BrauerPicardClasses.toUnit_bijective).apply_symm_apply _).trans ?_
  obtain ⟨e⟩ := nonempty_iso_of_composite (M := ⟨M.1⟩) (N := ⟨N.1⟩) (L := ⟨P.1⟩) c
  refine Units.ext ?_
  change toSkeleton (⟨M.1⟩ : EquivClassCat C C) * toSkeleton ⟨N.1⟩ = toSkeleton ⟨P.1⟩
  rw [← Skeleton.toSkeleton_tensorObj]
  exact _root_.Quotient.sound ⟨e⟩

/-- The class of `C` is the identity. -/
theorem mk_regular :
    BrauerPicardClasses.mk (brauerPicardClass k C).unit = 1 :=
  mul_eq_left.1 (mk_mul_mk (FinBimodCat.Composite.leftUnit _) :
    BrauerPicardClasses.mk (brauerPicardClass k C).unit *
      BrauerPicardClasses.mk (brauerPicardClass k C).unit = _)

/-- Every two invertible bimodule categories have an invertible product. -/
theorem exists_composite (M N : (brauerPicardClass k C).Obj) :
    ∃ P : (brauerPicardClass k C).Obj, Nonempty (FinBimodCat.Composite M.1 N.1 P.1) := by
  let d := brauerPicardPresentation C
  exact ⟨d.obj ((⟨⟨M.1⟩, M.2⟩ : (invertible C).FullSubcategory) ⊗ ⟨⟨N.1⟩, N.2⟩),
    ⟨d.tensor ⟨⟨M.1⟩, M.2⟩ ⟨⟨N.1⟩, N.2⟩⟩⟩

/-- The lines of `ℤ/3` have more than one class. -/
theorem exists_ne_one :
    ∃ x : BrauerPicardClasses ℂ InversionExample.lines, x ≠ 1 := by
  obtain ⟨M, hM, hne⟩ := InversionExample.exists_isInvertible_not_isEquivalent_regular
  refine ⟨BrauerPicardClasses.mk ⟨M, hM⟩, fun h => hne ?_⟩
  exact (mk_eq_mk_iff ⟨M, hM⟩ (brauerPicardClass ℂ InversionExample.lines).unit).1
    (h.trans mk_regular.symm)

/-- In every presentation of the categorical group the classes of objects form this group. -/
theorem exists_skeleton_equiv {P : Type (u + 2)} [Category.{u + 2} P] [MonoidalCategory P]
    (d : BrauerPicardPresentation k C P) :
    ∃ e : Skeleton P ≃ BrauerPicardClasses k C,
      (∀ X, e (toSkeleton X) = BrauerPicardClasses.mk (d.obj X)) ∧ ∀ a b, e (a * b) = e a * e b := by
  let f : Skeleton P → BrauerPicardClasses k C :=
    _root_.Quotient.lift (fun X => BrauerPicardClasses.mk (d.obj X)) fun X Y ⟨e⟩ =>
      Quot.sound ⟨d.map e.hom, (d.map_isEquiv e.hom).2⟩
  have hinj : Function.Injective f := fun a b h => by
    obtain ⟨X, rfl⟩ : ∃ X, toSkeleton X = a := _root_.Quotient.exists_rep a
    obtain ⟨Y, rfl⟩ : ∃ Y, toSkeleton Y = b := _root_.Quotient.exists_rep b
    obtain ⟨F, hF⟩ := (mk_eq_mk_iff _ _).1 h
    obtain ⟨g, -⟩ := d.map_surjective F ⟨hF, hF⟩
    have := d.isCategoricalGroup.toIsGroupoid
    have := IsGroupoid.all_isIso g
    exact _root_.Quotient.sound ⟨asIso g⟩
  have hsurj : Function.Surjective f := fun x => by
    induction x using Quot.ind with | _ M => ?_
    obtain ⟨X, F, -, hF⟩ := d.exists_obj M
    exact ⟨toSkeleton X, Quot.sound ⟨F, hF⟩⟩
  refine ⟨Equiv.ofBijective f ⟨hinj, hsurj⟩, fun X => rfl, fun a b => ?_⟩
  obtain ⟨X, rfl⟩ : ∃ X, toSkeleton X = a := _root_.Quotient.exists_rep a
  obtain ⟨Y, rfl⟩ : ∃ Y, toSkeleton Y = b := _root_.Quotient.exists_rep b
  rw [← Skeleton.toSkeleton_tensorObj]
  exact (mk_mul_mk (d.tensor X Y)).symm

end TensorCat.BrauerPicardGroupSanity

end
