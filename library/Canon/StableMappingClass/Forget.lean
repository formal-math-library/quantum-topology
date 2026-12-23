/-
The homomorphism of mapping class groups that forgets marked points.
-/
import Canon.Surface.MappingClassGroup

/-!
# Forgetting marked points

A diffeomorphism that preserves a set of marked points is in particular a diffeomorphism of the
manifold, and an isotopy through such diffeomorphisms is an isotopy. This gives a homomorphism
from the mapping class group with marked points to the one without.

## Main definition

* `StableMappingClass.forgetMarked o P`: the homomorphism `Mod(S, P) → Mod(S)`.
-/

open scoped Manifold ContDiff

namespace StableMappingClass

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {S : Type*} [TopologicalSpace S] [ChartedSpace H S] [IsManifold I ∞ S]
  (o : Manifold.Orientation I S) (P : Set S)

/-- A member of the group of `(S, P)` is a member of the group of `S`. -/
theorem diffeoGroup_le_empty : Surface.diffeoGroup o P ≤ Surface.diffeoGroup o ∅ :=
  fun f hf => ⟨hf.1, show (f : S → S) '' ∅ = ∅ from Set.image_empty _⟩

/-- The homomorphism **forgetting the marked points** `P`: the mapping class of a diffeomorphism
preserving `P` goes to the class of the same diffeomorphism among all diffeomorphisms fixing the
boundary. For one marked point of a closed surface this is the map `Γ_{g,*} → Γ_g`; for genus at
least two its kernel is the fundamental group of the surface.

Original citation: Farb, Margalit, A Primer on Mapping Class Groups.
See more: standard notion (Lentner, Mierach, Schweigert, Sommerhäuser, Hochschild Cohomology, Modular Tensor
Categories, and Mapping Class Groups I, arXiv:2003.06527, §1.3: the forgetful map; Chen, Salter, The
Birman exact sequence does not virtually split, arXiv:1804.11235, 2.3; Massuyeau, Lectures on
mapping class groups, braid groups and formality)
Convention: marked points may be any set, permuted by mapping classes, as in `Surface.Mod`. -/
def forgetMarked : Surface.Mod o P →* Surface.Mod o (∅ : Set S) :=
  QuotientGroup.map (Surface.smoothIsotopicToOne o P) (Surface.smoothIsotopicToOne o ∅)
    (Subgroup.inclusion (diffeoGroup_le_empty o P)) fun _ hg => by
      obtain ⟨F, hF, hs, h0, h1⟩ := hg
      exact ⟨F, fun t => diffeoGroup_le_empty o P (hF t), hs, h0, h1⟩

end StableMappingClass
