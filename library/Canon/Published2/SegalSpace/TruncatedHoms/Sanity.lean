import Canon.HigherCat.PostnikovTower.Sanity
import Canon.Lemmas.SharedLemmasB.TruncatedNCategories
import Canon.Lemmas.Links2.SegalSpace.SuspensionHoms
import Canon.Published2.SegalSpace.TruncatedHoms

/-!
# Tests for truncated mapping spaces

* The mapping spaces are 0-types exactly when they are homotopically discrete; for a complete Segal
  space they are `j`-types exactly when it is a `(1 + j, 1)`-category; `j`-types are
  `(j + 1)`-types.
* The mapping spaces of a category, with discrete levels, are `j`-types for all `j`. In the
  simplicial space with two objects whose arrows from the first to the second form the nerve of a
  non-trivial group the mapping spaces are 1-types and not 0-types.
-/

namespace Published2.SegalSpace.TruncatedHomsSanity

universe v u

open CategoryTheory Opposite HigherCat HigherCat.NUpleSimplicialSpace

variable {j : ℕ} {X : NUpleSimplicialSpace.{u} 1}

/-- The mapping spaces are 0-types exactly when they are homotopically discrete. -/
theorem hasTruncatedHoms_zero_iff : HasTruncatedHoms 0 X ↔
    ∀ x y : X.Obj, IsHomotopicallyDiscrete ((X.homSpace x y).obj (op (zeroIndex 0))) := by
  refine forall₂_congr fun x y => ⟨?_, fun h => ⟨_, _, h,
    PostnikovTowerSanity.isTruncatedSpace_discrete 0 _⟩⟩
  rintro ⟨K, f, hf, hK⟩
  have := hK.1
  exact (ZeroTruncatedSanity.isHomotopicallyDiscrete_iff_of_isWeakEquivalence hf).2
    ((SharedLemmasB.TruncatedNCategories.isHomotopicallyDiscrete_iff K).2 hK)

/-- Mapping spaces that are `j`-types are `(j + 1)`-types. -/
theorem hasTruncatedHoms_succ (h : HasTruncatedHoms j X) : HasTruncatedHoms (j + 1) X :=
  fun x y => (h x y).imp fun _ => Exists.imp fun _ =>
    And.imp_right PostnikovTowerSanity.isTruncatedSpace_succ

/-- The `(1 + j, 1)`-categories are the complete Segal spaces whose mapping spaces are
`j`-types. -/
theorem isTruncatedInftyNCategory_iff :
    IsTruncatedInftyNCategory j X ↔ IsInftyNCategory X ∧ HasTruncatedHoms j X := by
  refine and_congr_right fun h => forall₂_congr fun x y => ?_
  have : SSet.KanComplex ((X.homSpace x y).obj (op (zeroIndex 0))) :=
    (HigherFusion.PairEquivalence.isCompleteNFoldSegal_homSpace h x y).2.1 (zeroIndex 0)
  refine ⟨fun h' => ⟨_, 𝟙 _, isWeakEquivalence_of_isIso _, h'⟩, ?_⟩
  rintro ⟨K, f, hf, hK⟩
  have := hK.1
  exact (PostnikovTowerSanity.isTruncatedSpace_iff_of_isWeakEquivalence hf).2 hK

/-- The mapping spaces of a category, a simplicial space with discrete levels, are sets, so they are
`j`-types for all `j`. -/
theorem hasTruncatedHoms_nerve (C : Type u) [Category.{v} C] (j : ℕ) :
    HasTruncatedHoms j (discreteSpace.obj (nerve C)) := by
  induction j with
  | zero =>
    exact hasTruncatedHoms_zero_iff.2
      (ZeroTruncatedSanity.isHomotopicallyDiscrete_homSpace_discreteSpace _)
  | succ j ih => exact hasTruncatedHoms_succ ih

/-- In the simplicial space with two objects whose arrows from the first to the second form the
nerve of a non-trivial group the mapping spaces are 1-types. -/
theorem hasTruncatedHoms_one_suspension (G : Type u) [Group G] :
    HasTruncatedHoms 1 (suspension.obj (const 0 (nerve (SingleObj G)))) := by
  intro x y
  obtain h | ⟨rfl, rfl⟩ := isHomotopicallyDiscrete_homSpace_suspension_or _ x y
  · exact ⟨_, _, h, PostnikovTowerSanity.isTruncatedSpace_discrete 1 _⟩
  · have := isIso_suspensionToHom (const 0 (nerve (SingleObj G)))
    exact ⟨_, (inv (suspensionToHom _)).app (op (zeroIndex 0)), isWeakEquivalence_of_isIso _,
      PostnikovTowerSanity.isTruncatedSpace_one_nerve_singleObj G⟩

/-- They are not all 0-types. -/
theorem not_hasTruncatedHoms_zero_suspension (G : Type u) [Group G] [Nontrivial G] :
    ¬ HasTruncatedHoms 0 (suspension.obj (const 0 (nerve (SingleObj G)))) :=
  fun h => ZeroTruncatedSanity.not_isHomotopicallyDiscrete_homSpace_suspension_nerve_singleObj G
    (hasTruncatedHoms_zero_iff.1 h _ _)

end Published2.SegalSpace.TruncatedHomsSanity
