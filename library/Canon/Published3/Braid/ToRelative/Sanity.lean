import Canon.Lemmas.Braid.Homological.Rel.DeckModule
import Canon.Published3.Braid.ToRelative

/-!
# Tests of the map from the homology of the cover to its relative homology

* The image of `j_*` is the kernel of the boundary map to the homology of `Ũ`.
* The map is bijective for `U` empty and zero for `U` the whole configuration space.
-/

namespace Published3.LawrenceKrammer

open Braid AlgebraicTopology CategoryTheory Set

variable (P : Finset (Metric.ball (0 : ℂ) 1)) (U : Set (PairConfig P))

/-- Link. The map `j_*` in the proof of the theorem on the Lawrence–Krammer representation. -/
theorem toRelative_eq (k : ℕ) : toRelative P U k = LKCover.fromCover P U k :=
  rfl

/-- Property. The image of `j_*` is the kernel of the boundary map. -/
theorem mem_range_toRelative (k : ℕ) (w : RelativeHomology P U (k + 1)) :
    w ∈ LinearMap.range (toRelative P U (k + 1)) ↔
      (relativeHomology.boundary ℤ univ (above P U) (subset_univ _) k).hom
        ((relativeDeckAction P U (k + 1)).asModuleEquiv w) = 0 := by
  refine Iff.trans ⟨?_, ?_⟩
    (relativeHomology.boundary_eq_zero_iff ℤ univ (above P U) (subset_univ _) k _).symm
  · rintro ⟨z, rfl⟩
    exact ⟨_, rfl⟩
  · rintro ⟨z, hz⟩
    refine ⟨(SingularHomology.homologyIsoUniv ℤ (LKCover P) (k + 1)).inv.hom z, ?_⟩
    exact (congrArg (relativeHomology.fromAbsolute ℤ univ (above P U) (subset_univ _) (k + 1)).hom
      (congrArg (fun f => f.hom z)
        (SingularHomology.homologyIsoUniv ℤ (LKCover P) (k + 1)).inv_hom_id)).trans hz

/-- Value. Modulo the empty set `j_*` is bijective. -/
theorem bijective_toRelative_empty (k : ℕ) : Function.Bijective (toRelative P ∅ k) := by
  have hE : IsEmpty (above P ∅) := ⟨fun x => x.2⟩
  have := relativeHomology.isIso_fromAbsolute_of_isEmpty ℤ (subset_univ (above P ∅)) k
  exact ConcreteCategory.bijective_of_isIso
    ((SingularHomology.homologyIsoUniv ℤ (LKCover P) k).hom ≫
      relativeHomology.fromAbsolute ℤ univ (above P ∅) (subset_univ _) k)

/-- Value. Modulo the whole covering space `j_*` is zero. -/
theorem toRelative_univ (k : ℕ) : toRelative P univ k = 0 := by
  have h : Subsingleton (RelativeHomology P univ k) :=
    relativeHomology.subsingleton_of_subset ℤ _ (fun _ _ => mem_univ _) k
  exact LinearMap.ext fun _ => Subsingleton.elim _ _

end Published3.LawrenceKrammer
