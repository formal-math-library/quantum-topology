import Canon.Published3.Category.PairingOtherSide
import Canon.Lemmas.ModifiedTrace.PointedExample
import Canon.Lemmas.Pivotal.Ribbon
import Canon.Lemmas.ModifiedTrace.TwistedDuality
import Canon.ModifiedTrace
import Canon.TensorCat.RibbonStructure.Sanity

/-!
# Pairings on the other side, tested

* For the evaluation of a dual the pairing on the other side is the known evaluation of the duality
  on the other side; for the evaluation of any exact pairing it is again the evaluation of an exact
  pairing, so a perfect pairing stays perfect.
* Forming the pairing on the other side twice gives the pairing back.
* For vector spaces it is the pairing with the two arguments exchanged.
* In a pointed braided category all values are explicit scalars.
-/

namespace Published3.PairingOtherSideSanity

universe v u

open CategoryTheory MonoidalCategory TensorCat TensorCat.Pointed ModifiedTrace.Example

section General

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [BraidedCategory C]
  [RightRigidCategory C] (r : RibbonStructure C)

/-- For the evaluation of the dual it is the evaluation of the duality on the other side. -/
theorem pairingOtherSide_evaluation (X : C) :
    pairingOtherSide r (ε_ X Xᘁ) = ModifiedTrace.twistedEvaluation r.twist X :=
  rfl

/-- For the evaluation of an exact pairing of `A` and `B` it is the evaluation of an exact pairing
of `B` and `A`. -/
theorem exists_exactPairing (A B : C) [ExactPairing A B] :
    ∃ p : ExactPairing B A, p.evaluation' = pairingOtherSide r (ε_ A B) :=
  ⟨Pivotal.twistedSwap A B (r.twist.app A), rfl⟩

/-- The pairing on the other side of the pairing on the other side is the pairing itself. -/
theorem pairingOtherSide_pairingOtherSide {A B : C} (ω : B ⊗ A ⟶ 𝟙_ C) :
    pairingOtherSide r (pairingOtherSide r ω) = ω := by
  have h : r.twist.hom.app (B ⊗ A) ≫ ω = ω := by
    have := r.twist.hom.naturality ω
    rw [ModifiedTrace.twist_app_tensorUnit r.isRibbon.1] at this
    simpa using this.symm
  have key : ∀ (a : A ⟶ A) (b : B ⟶ B), b ▷ A ≫ (β_ B A).hom ≫ a ▷ B ≫ (β_ A B).hom ≫ ω =
      (β_ B A).hom ≫ (β_ A B).hom ≫ (b ⊗ₘ a) ≫ ω := fun a b => by
    simp [tensorHom_def, BraidedCategory.braiding_naturality_right_assoc]
  refine (key (r.twist.hom.app A) (r.twist.hom.app B)).trans ?_
  rw [r.isRibbon.1] at h
  simpa only [Category.assoc] using h

/-- A morphism moves from the first argument of the pairing on the other side to the second
argument of the pairing. -/
theorem whiskerRight_comp_pairingOtherSide {A A' B : C} (f : A' ⟶ A) (ω : B ⊗ A ⟶ 𝟙_ C) :
    f ▷ B ≫ pairingOtherSide r ω = pairingOtherSide r (B ◁ f ≫ ω) := by
  have key : ∀ (a : A ⟶ A) (a' : A' ⟶ A'), f ≫ a = a' ≫ f →
      f ▷ B ≫ a ▷ B ≫ (β_ A B).hom ≫ ω = a' ▷ B ≫ (β_ A' B).hom ≫ B ◁ f ≫ ω := fun a a' h => by
    rw [← comp_whiskerRight_assoc, h, comp_whiskerRight_assoc,
      BraidedCategory.braiding_naturality_left_assoc]
  exact key (r.twist.hom.app A) (r.twist.hom.app A') (r.twist.hom.naturality f)

end General

/-- For finite-dimensional vector spaces with the trivial twist the two arguments of the pairing are
exchanged. -/
theorem pairingOtherSide_fgModuleCat (k : Type u) [Field k] {V W : FGModuleCat.{u} k}
    (ω : W ⊗ V ⟶ 𝟙_ (FGModuleCat.{u} k)) (v : V) (w : W) :
    (pairingOtherSide (RibbonStructureSanity.vec k) ω).hom (v ⊗ₜ[k] w) = ω.hom (w ⊗ₜ[k] v) := by
  change ((𝟙 V ▷ W ≫ (β_ V W).hom ≫ ω).hom) (v ⊗ₜ[k] w) = _
  rw [id_whiskerRight, Category.id_comp]
  rfl

/-- In the pointed category of a bicharacter `b` the pairing on the other side of a pairing of the
objects of degrees `y` and `x` is multiplied by `θ(x) b(x, y)`, for the scalar `θ(x)` of the
twist. -/
theorem scalar_pairingOtherSide {G R : Type} [AddCommGroup G] [CommRing R] {b : Bicharacter G R}
    (r : RibbonStructure (Pointed b)) (x y : Pointed b) (ω : y ⊗ x ⟶ 𝟙_ (Pointed b)) :
    scalar (pairingOtherSide r ω) =
      scalar (r.twist.hom.app x) * b.toFun x.deg y.deg * scalar ω := by
  simp [pairingOtherSide, mul_assoc, mul_left_comm]

end Published3.PairingOtherSideSanity
