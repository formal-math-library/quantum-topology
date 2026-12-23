/-
The mapping class group of an oriented surface with coloured marked points.
-/
import Canon.Surface.MappingClassGroup

/-!
# Mapping class groups of surfaces with coloured marked points

Let `S` be an oriented surface with a set `P` of marked points, each of which has a colour.  A
mapping class of `(S, P)` may permute the marked points.  The classes that carry every marked
point to a marked point of the same colour form a subgroup of the mapping class group
`Surface.Mod o P`, the mapping class group of the coloured surface.  When all marked points have
the same colour this is the whole group, and when their colours are pairwise different it is the
pure mapping class group.

## Main definition

* `Published3.Surface.colouredMod o P d`: the mapping class group of the surface with the marked
  points `P`, coloured by `d`.
-/

open scoped Manifold ContDiff

namespace Published3.Surface

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {S : Type*} [TopologicalSpace S] [ChartedSpace H S] [IsManifold I ∞ S]

/-- The **mapping class group of the coloured surface** `(S, P, d)`: the subgroup of the mapping
class group `Surface.Mod o P` of the classes of those diffeomorphisms that carry every marked
point `p` to a marked point of the same colour `d p`.

See more: koberda-santharoubane-quotients-surface-groups-homology p.9
See more: lyubashenko-invariants-mcg p.40
Convention: colours are values of a map `d` on the surface, of which only those at the marked points matter; a class belongs to the subgroup when one of its diffeomorphisms preserves the colours, and then all of them do if there are finitely many marked points. -/
def colouredMod (o : Manifold.Orientation I S) (P : Set S) {C : Type*} (d : S → C) :
    Subgroup (Surface.Mod o P) where
  carrier := {φ | ∃ f : Surface.diffeoGroup o P, (QuotientGroup.mk f : Surface.Mod o P) = φ ∧
    ∀ p ∈ P, d ((f : S ≃ₜ S) p) = d p}
  one_mem' := ⟨1, rfl, fun _ _ => rfl⟩
  mul_mem' := by
    rintro _ _ ⟨f, rfl, hf⟩ ⟨g, rfl, hg⟩
    refine ⟨f * g, rfl, fun p hp => (hf _ ?_).trans (hg p hp)⟩
    exact g.2.2.subset (Set.mem_image_of_mem _ hp)
  inv_mem' := by
    rintro _ ⟨f, rfl, hf⟩
    refine ⟨f⁻¹, rfl, fun p hp => ?_⟩
    have h := hf _ ((f⁻¹).2.2.subset (Set.mem_image_of_mem _ hp))
    exact h.symm.trans (congrArg d ((f : S ≃ₜ S).apply_symm_apply p))

end Published3.Surface
