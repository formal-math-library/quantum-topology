/-
Tests for the traces of an object with a chosen two-sided dual.
-/
import Canon.Lemmas.Links3.TensorCat.TwoSidedDual
import Canon.Lemmas.Pivotal.NormalizedLoop
import Canon.Published3.TwoSidedDual.Trace

/-!
# Tests for the traces of a chosen two-sided dual

* In a pivotal category the right dual of every object is a two-sided dual, and its traces are the
  traces of the category (`rightTrace_ofPivotal`, `leftTrace_ofPivotal`). So the category is
  spherical exactly when the two traces of all endomorphisms agree
  (`forall_leftTrace_ofPivotal_eq_iff`).
* In a pivotal category with left duals the left dual is a two-sided dual, again with the traces of
  the category.
* On finite-dimensional vector spaces both traces are the trace of the linear map.
* On the rational lines graded by `ℤ` with the character `n ↦ 2 ^ n` the right trace of the identity
  of the line of degree `1` is `2` and the left trace is `1 / 2`: the two traces differ.
-/

namespace Published3.TwoSidedDual.Sanity

open CategoryTheory MonoidalCategory TensorCat

universe v u

section Pivotal

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  [PivotalCategoryB C]

/-- Link. The right trace of a pivotal category is the right trace of this two-sided dual. -/
theorem rightTrace_ofPivotal {X : C} (f : X ⟶ X) :
    rightTrace (ofPivotal X) f = PivotalCategoryB.rightTrace f :=
  _root_.Pivotal.rightTrace_exactPairingCongrRight (PivotalCategoryB.pivotalIso X) f

/-- Link. The left trace of a pivotal category is the left trace of this two-sided dual. -/
theorem leftTrace_ofPivotal {X : C} (f : X ⟶ X) :
    leftTrace (ofPivotal X) f = PivotalCategoryB.leftTrace f :=
  _root_.Pivotal.leftTrace_exactPairingCongrRight (PivotalCategoryB.pivotalIso X) f

/-- Link. A pivotal category is spherical exactly when the two traces agree for the two-sided duals
that the pivotal structure gives. -/
theorem forall_leftTrace_ofPivotal_eq_iff :
    (∀ (X : C) (f : X ⟶ X), leftTrace (ofPivotal X) f = rightTrace (ofPivotal X) f) ↔
      IsSpherical C := by
  refine ⟨fun h => ⟨fun {X} f => ?_⟩, fun h X f => ?_⟩
  · rw [← leftTrace_ofPivotal, ← rightTrace_ofPivotal]
    exact h X f
  · rw [leftTrace_ofPivotal, rightTrace_ofPivotal]
    exact h.leftTrace_eq_rightTrace f

end Pivotal

section LeftDuals

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [LeftRigidCategory C]
  [PivotalCategory C]

/-- Link. The left trace of a pivotal category with left duals is the left trace of the two-sided
dual that the pivotal structure gives. -/
theorem leftTrace_ofLeftPivotal {X : C} (f : X ⟶ X) :
    leftTrace (ofLeftPivotal X) f = PivotalCategory.leftTrace f := by
  rw [PivotalCategory.leftTrace, whiskerLeft_comp, Category.assoc]
  rfl

/-- Link. The right trace of a pivotal category with left duals is the right trace of this two-sided
dual. -/
theorem rightTrace_ofLeftPivotal {X : C} (f : X ⟶ X) :
    rightTrace (ofLeftPivotal X) f = PivotalCategory.rightTrace f := by
  rw [PivotalCategory.rightTrace, comp_whiskerRight, Category.assoc]
  exact Category.assoc _ _ _

end LeftDuals

section Vec

variable {K : Type u} [Field K]

/-- Example. On a finite-dimensional vector space the right trace is the trace of the linear map. -/
theorem rightTrace_dualSpace {V : FGModuleCat.{u} K} (f : V ⟶ V) :
    rightTrace (dualSpace K V) f =
      LinearMap.trace K V f.hom.hom • 𝟙 (𝟙_ (FGModuleCat.{u} K)) :=
  (_root_.Pivotal.rightTrace_exactPairingCongrRight (fgModuleCatDoubleDualIso K V) f).trans
    (fgModuleCat_loop_right K V f)

/-- Example. On a finite-dimensional vector space the left trace is the trace of the linear map. -/
theorem leftTrace_dualSpace {V : FGModuleCat.{u} K} (f : V ⟶ V) :
    leftTrace (dualSpace K V) f =
      LinearMap.trace K V f.hom.hom • 𝟙 (𝟙_ (FGModuleCat.{u} K)) :=
  (_root_.Pivotal.leftTrace_exactPairingCongrRight (fgModuleCatDoubleDualIso K V) f).trans
    (fgModuleCat_loop_left K V f)

/-- Value. The right trace of the identity of the plane is `2`. -/
theorem rightTrace_dualSpace_plane :
    rightTrace (dualSpace ℚ (FGModuleCat.of ℚ (Fin 2 → ℚ))) (𝟙 _) =
      (2 : ℚ) • 𝟙 (𝟙_ (FGModuleCat.{0} ℚ)) := by
  rw [rightTrace_dualSpace, FGModuleCat.hom_hom_id, LinearMap.trace_id]
  simp

end Vec

section Lines

/-- Value. The right trace of the identity of the line of degree `1` is `2`. -/
theorem scalar_rightTrace_line :
    Pointed.scalar (rightTrace lineDual (𝟙 line)) = 2 := by
  rw [lineDual, @rightTrace_ofPivotal _ _ _ _ linesPivotal]
  refine (Pointed.scalar_rightTrace Pointed.twoPowCharacter Pointed.twoPowCharacter_add _).trans ?_
  norm_num [Pointed.twoPowCharacter]

/-- Value. The left trace of the identity of the line of degree `1` is `1 / 2`. -/
theorem scalar_leftTrace_line :
    Pointed.scalar (leftTrace lineDual (𝟙 line)) = 1 / 2 := by
  rw [lineDual, @leftTrace_ofPivotal _ _ _ _ linesPivotal]
  refine (Pointed.scalar_leftTrace Pointed.twoPowCharacter Pointed.twoPowCharacter_add _).trans ?_
  norm_num [Pointed.twoPowCharacter]

/-- Non-example. The two traces of the identity of this line differ. -/
theorem leftTrace_line_ne_rightTrace_line :
    leftTrace lineDual (𝟙 line) ≠ rightTrace lineDual (𝟙 line) := by
  intro h
  have h' := scalar_leftTrace_line.symm.trans
    ((congrArg Pointed.scalar h).trans scalar_rightTrace_line)
  norm_num at h'

end Lines

end Published3.TwoSidedDual.Sanity
