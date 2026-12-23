import Canon.Published2.Cofibration.Sanity
import Canon.Published2.WellPointedSpaces
import Canon.Topology.Homotopy.WellPointed

/-!
# Tests for the category of well-pointed spaces

* A closed base point is nondegenerate exactly when it is a neighbourhood deformation retract.
* The unit interval with the base point `0`, and every discrete based space, are well-pointed.
* The rational numbers with the base point `0` are compactly generated but not well-pointed.
* The category is the full subcategory of the category of based spaces on the well-pointed ones.
* The objects are those of the library's version of the category.
-/

namespace Published2.WellPointedSpaces.Tests

open CategoryTheory unitInterval

universe u

/-- The inclusion of a closed point is a cofibration exactly when the point is a neighbourhood
deformation retract. -/
theorem isCofibration_const_iff {X : Type u} [TopologicalSpace X] {x : X} (hx : IsClosed {x}) :
    Cofibration.IsCofibration (ContinuousMap.const PUnit.{u + 1} x) ↔
      Cofibration.IsNDRPair {x} := by
  rw [← Cofibration.Tests.isCofibration_iff_isNDRPair hx]
  constructor
  · intro h Y _ f H hH
    obtain ⟨K, hK0, hK⟩ := h Y f
      (H.comp ((ContinuousMap.const PUnit (⟨x, rfl⟩ : ({x} : Set X))).prodMap (ContinuousMap.id I)))
      fun _ ↦ hH ⟨x, rfl⟩
    refine ⟨K, hK0, fun a t ↦ ?_⟩
    obtain ⟨_, rfl⟩ := a
    exact hK PUnit.unit t
  · intro h Y _ f H hH
    obtain ⟨K, hK0, hK⟩ := h Y f
      (H.comp ((ContinuousMap.const _ PUnit.unit).prodMap (ContinuousMap.id I)))
      fun a ↦ (hH PUnit.unit).trans (congrArg f a.2.symm)
    exact ⟨K, hK0, fun _ t ↦ hK ⟨x, rfl⟩ t⟩

/-- A compactly generated Hausdorff space is well-pointed when its base point is a neighbourhood
deformation retract. -/
theorem isWellPointed_of_iff {X : Type u} [TopologicalSpace X] [T2Space X]
    [CompactlyGeneratedSpace X] (x : X) :
    isWellPointed (PointedTopCat.of X x) ↔ Cofibration.IsNDRPair {x} := by
  rw [← isCofibration_const_iff isClosed_singleton]
  exact ⟨fun h ↦ h.2.2, fun h ↦
    ⟨‹_›, ⟨fun _ g ↦ IsCompact.isClosed (X := X) (isCompact_range g.continuous)⟩, h⟩⟩

/-- The unit interval with the base point `0` is well-pointed. -/
theorem isWellPointed_unitInterval : isWellPointed (PointedTopCat.of I 0) := by
  refine (isWellPointed_of_iff _).2 ⟨ContinuousMap.id I, ⟨fun p ↦ p.1 * σ p.2, by fun_prop⟩, rfl,
    fun x ↦ ?_, fun a ha t ↦ ?_, fun x _ ↦ ?_⟩
  · change x * σ 0 = x
    rw [symm_zero, mul_one]
  · change a * σ t = a
    rw [Set.mem_singleton_iff.1 ha, zero_mul]
  · change x * σ 1 = 0
    rw [symm_one, mul_zero]

/-- A discrete based space is well-pointed. -/
theorem isWellPointed_discrete {X : Type u} [TopologicalSpace X] [DiscreteTopology X] (x : X) :
    isWellPointed (PointedTopCat.of X x) := by
  classical
  refine (isWellPointed_of_iff _).2 ⟨⟨fun y ↦ if y = x then 0 else 1, continuous_of_discreteTopology⟩,
    ContinuousMap.fst, ?_, fun _ ↦ rfl, fun _ _ _ ↦ rfl, fun y hy ↦ ?_⟩
  · ext y
    by_cases h : y = x <;> simp [h]
  · by_contra h
    have e : (if y = x then (0 : I) else 1) = 1 := if_neg h
    exact hy.ne e

/-- The rational numbers with the base point `0` are not well-pointed. -/
theorem not_isWellPointed_rat : ¬ isWellPointed (PointedTopCat.of ℚ 0) := fun h ↦
  Cofibration.Tests.not_isNDRPair_rat ((isWellPointed_of_iff _).1 h)

/-- The category is the full subcategory of the category of based spaces on the well-pointed
ones. -/
theorem exists_forget : ∃ F : WellPointedTop.{u} ⥤ PointedTopCat.{u},
    F.Full ∧ F.Faithful ∧ ∀ X, (∃ Y, F.obj Y = X) ↔ isWellPointed X :=
  ⟨isWellPointed.ι, isWellPointed.fullyFaithfulι.full, isWellPointed.fullyFaithfulι.faithful,
    fun _ ↦ ⟨fun ⟨Y, hY⟩ ↦ hY ▸ Y.2, fun h ↦ ⟨⟨_, h⟩, rfl⟩⟩⟩

/-- A based compactly generated weak Hausdorff space is well-pointed exactly when the library's
version of the category contains it. -/
theorem isWellPointed_iff (X : PointedCGWHTop.{u, u}) :
    isWellPointed (PointedTopCat.of X.right.obj.toTop (X.hom.hom PUnit.unit)) ↔
      PointedCGWHTop.isWellPointed X :=
  ⟨fun h ↦ h.2.2, fun h ↦ ⟨X.right.obj.is_compactly_generated, X.right.property, h⟩⟩

end Published2.WellPointedSpaces.Tests
