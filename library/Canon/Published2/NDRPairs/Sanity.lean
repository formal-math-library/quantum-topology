import Canon.Lemmas.Topology.CocountableSetNat
import Canon.Published2.Cofibration.Sanity
import Canon.Published2.NDRPairs
import Canon.Topology.Homotopy.WellPointed

/-!
# Tests for the category of NDR pairs

* The objects of the category `K₂` are the NDR pairs and its morphisms the maps of pairs.
* For Hausdorff spaces this is the notion of the source.  Every compactly generated Hausdorff space
  with the empty subset, and the unit interval with its end points, are examples.
* The rational numbers with the subset `{0}` are compactly generated but no NDR pair.  An
  uncountable set with the cocountable topology and the empty subset is excluded, as it is not
  compactly generated.
* The pairs are those of the library's version of the category.
-/

namespace Published2.NDRPairs.Tests

open CategoryTheory unitInterval

universe u

/-- A Hausdorff space is weak Hausdorff: the image of a compact space is closed. -/
theorem weakHausdorffSpace (X : Type u) [TopologicalSpace X] [T2Space X] :
    WeakHausdorffSpace.{u} X :=
  ⟨fun _ g ↦ (isCompact_range g.continuous).isClosed⟩

/-- For a pair with a Hausdorff space the conditions are those of the source. -/
theorem isNDRPair_iff (P : TopPair.{u}) [T2Space P.fst] :
    isNDRPair P ↔ CompactlyGeneratedSpace P.fst ∧ Cofibration.IsNDRPair (Set.range P.map) :=
  ⟨fun h ↦ ⟨h.1, h.2.2⟩, fun h ↦ ⟨h.1, weakHausdorffSpace _, h.2⟩⟩

/-- The pairs given by a subset. -/
theorem isNDRPair_ofSubset_iff {X : TopCat.{u}} [T2Space X] [CompactlyGeneratedSpace X] (A : Set X) :
    isNDRPair (TopPair.ofSubset A) ↔ Cofibration.IsNDRPair A := by
  have e : Set.range (TopPair.ofSubset A).map = A := Subtype.range_coe
  have : T2Space (TopPair.ofSubset A).fst := ‹T2Space X›
  rw [isNDRPair_iff, e]
  exact and_iff_right ‹_›

/-- The empty subset is allowed. -/
theorem isNDRPair_empty (X : TopCat.{u}) [T2Space X] [CompactlyGeneratedSpace X] :
    isNDRPair (TopPair.ofSubset (∅ : Set X)) :=
  (isNDRPair_ofSubset_iff _).2 Cofibration.Tests.isNDRPair_empty

/-- The unit interval with its end points is an object of the category. -/
theorem isNDRPair_endpoints :
    isNDRPair (TopPair.ofSubset ({0, 1} : Set (TopCat.of I))) :=
  (isNDRPair_ofSubset_iff _).2 Cofibration.Tests.isNDRPair_endpoints

/-- The rational numbers with the subset `{0}` are no object of the category. -/
theorem not_isNDRPair_rat : ¬ isNDRPair (TopPair.ofSubset ({0} : Set (TopCat.of ℚ))) := fun h ↦
  Cofibration.Tests.not_isNDRPair_rat ((isNDRPair_ofSubset_iff _).1 h)

/-- An uncountable set with the cocountable topology is not compactly generated, and so does not
occur in the category. -/
theorem not_isNDRPair_cocountable : ¬ isNDRPair (TopPair.ofSubset
    (∅ : Set (@TopCat.of (Set (ULift.{u} ℕ)) CocountableSetNat.topology))) := fun h ↦
  CocountableSetNat.not_compactlyGeneratedSpace h.1

/-- The category is the full subcategory of the category of pairs of spaces on the NDR pairs. -/
theorem exists_forget : ∃ F : K₂.{u} ⥤ TopPair.{u},
    F.Full ∧ F.Faithful ∧ ∀ P, (∃ Q, F.obj Q = P) ↔ isNDRPair P :=
  ⟨isNDRPair.ι, isNDRPair.fullyFaithfulι.full, isNDRPair.fullyFaithfulι.faithful,
    fun _ ↦ ⟨fun ⟨Q, hQ⟩ ↦ hQ ▸ Q.2, fun h ↦ ⟨⟨_, h⟩, rfl⟩⟩⟩

/-- The pairs are those of the library's version of the category. -/
theorem isNDRPair_eq : isNDRPair.{u} = TopPair.isNDRPair := by
  funext P
  exact propext (and_congr_right fun _ ↦ and_congr_right fun _ ↦
    Cofibration.Tests.isNDRPair_iff_nonempty _)

end Published2.NDRPairs.Tests
