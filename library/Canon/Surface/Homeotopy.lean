/-
Mapping class groups of surfaces by homeomorphisms and isotopies, with marked points, and the
map that forgets the marked points.
-/
import Mathlib.Algebra.Category.Grp.Basic
import Mathlib.GroupTheory.QuotientGroup.Basic
import Canon.Surface.MappingClassGroup
import Canon.Manifold.OrientedHomeomorphic
import Canon.Lemmas.Manifold.Orientation.HomeomorphInterior
import Canon.Topology.IsotopyClasses

/-!
# Mapping class groups by homeomorphisms

Let `S` be a finite-dimensional manifold, possibly with boundary, with an orientation `o`, and
`P` a set of marked points of `S`.  The topological mapping class group of `(S, P)` is the group
of orientation-preserving homeomorphisms that are the identity on the boundary and map `P` onto
itself, taken up to isotopy through such homeomorphisms.  No smoothness is asked of
homeomorphisms or isotopies; the group by diffeomorphisms is `Surface.Mod`.

## Main definitions

* `Surface.homeoGroup o P`: the group of these homeomorphisms.
* `Surface.HomeoMod o P`: the mapping class group.
* `Surface.HomeoMod.forget o P`: the homomorphism to the mapping class group without marked
  points.

## Main statements

* `Surface.isInteriorPoint_of_mem_fixing_boundary`: a homeomorphism that fixes the boundary
  sends interior points to interior points.
* `Surface.HomeoMod.mk_eq_mk_iff`: two homeomorphisms have one mapping class exactly when they
  are isotopic through the group.
-/

open scoped Manifold

namespace Surface

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {S : Type*} [TopologicalSpace S] [ChartedSpace H S] [IsManifold I 1 S]

omit [FiniteDimensional ℝ E] [IsManifold I 1 S] in
/-- A homeomorphism that fixes every boundary point sends interior points to interior points. -/
theorem isInteriorPoint_of_mem_fixing_boundary {f : S ≃ₜ S}
    (hf : f ∈ Homeomorph.fixing (I.boundary S)) {x : S} (hx : I.IsInteriorPoint x) :
    I.IsInteriorPoint (f x) := by
  by_contra hb
  have hb' : I.IsBoundaryPoint (f x) := (I.isBoundaryPoint_iff_not_isInteriorPoint _).2 hb
  have hfx : f x = x := f.injective (hf (f x) hb')
  exact hb (hfx.symm ▸ hx)

variable (o : Manifold.Orientation I S) (P : Set S)

/-- The group `Homeo⁺(S, ∂S; P)` of an oriented manifold `S` with a set `P` of marked points:
the homeomorphisms of `S` that preserve the orientation, fix every boundary point, and map `P`
onto itself.

See more: koberda-santharoubane-quotients-surface-groups-homology p.4
See more: paris-braid-groups-artin p.9
Convention: any finite dimension; orientation is read from the local degree at interior points; homeomorphisms need not be smooth; the boundary is fixed pointwise; marked points are kept as a set and may be permuted, so one marked point is fixed. -/
def homeoGroup : Subgroup (S ≃ₜ S) where
  carrier := {f | o.HomeomorphPreserves o f ∧
    f ∈ Homeomorph.fixing (I.boundary S) ∧ f ∈ Homeomorph.preserving P}
  one_mem' := ⟨Manifold.Orientation.homeomorphPreserves_id o, one_mem _, one_mem _⟩
  mul_mem' := fun hf hg =>
    ⟨hg.1.trans_of_isInteriorPoint hf.1 fun _ hx =>
        isInteriorPoint_of_mem_fixing_boundary hg.2.1 hx,
      mul_mem hf.2.1 hg.2.1, mul_mem hf.2.2 hg.2.2⟩
  inv_mem' := fun hf =>
    ⟨hf.1.symm_of_isInteriorPoint fun _ hy =>
        isInteriorPoint_of_mem_fixing_boundary (inv_mem hf.2.1) hy,
      inv_mem hf.2.1, inv_mem hf.2.2⟩

/-- The mapping class group `Mod(S, P)` of an oriented manifold `S` with a set `P` of marked
points, by homeomorphisms: `Surface.homeoGroup o P` modulo the normal subgroup of its members
isotopic to the identity through the group.  Mapping classes multiply by composing
representatives.  The group is bundled, and is used as a type through the coercion of `GrpCat`.

See more: koberda-santharoubane-quotients-surface-groups-homology p.4
See more: paris-braid-groups-artin p.9
Convention: an isotopy is a homotopy, continuous in time and point together, through members of the group, so every stage fixes the boundary pointwise and keeps the marked points as a set; `P = ∅` gives the group without marked points. -/
abbrev HomeoMod : GrpCat :=
  GrpCat.of (homeoGroup o P ⧸ Homeomorph.isotopicToOne (homeoGroup o P))

variable {o P}

/-- Two members of `Surface.homeoGroup o P` have the same mapping class exactly when they are
isotopic through `Surface.homeoGroup o P`. -/
theorem HomeoMod.mk_eq_mk_iff {f g : homeoGroup o P} :
    (QuotientGroup.mk f : HomeoMod o P) = QuotientGroup.mk g ↔
      Homeomorph.IsotopicThrough (homeoGroup o P) (f : S ≃ₜ S) g :=
  Homeomorph.mk_eq_mk_iff_isotopicThrough

/-- The mapping class of a member of `Surface.homeoGroup o P`. -/
abbrev HomeoMod.mk (f : homeoGroup o P) : HomeoMod o P :=
  QuotientGroup.mk f

/-- Every member of the group with marked points is a member of the group without them. -/
theorem homeoGroup_le_empty : homeoGroup o P ≤ homeoGroup o ∅ :=
  fun _ hf => ⟨hf.1, hf.2.1, Set.image_empty _⟩

variable (o P)

/-- The homomorphism that forgets the marked points: the class of a homeomorphism preserving
`P` is sent to its class among all orientation-preserving homeomorphisms fixing the boundary.

See more: koberda-santharoubane-quotients-surface-groups-homology p.5
Convention: stated for any set of marked points; the target is the mapping class group of the same manifold with no marked point. -/
def HomeoMod.forget : HomeoMod o P →* HomeoMod o ∅ :=
  QuotientGroup.map (Homeomorph.isotopicToOne (homeoGroup o P))
    (Homeomorph.isotopicToOne (homeoGroup o ∅)) (Subgroup.inclusion homeoGroup_le_empty)
    fun _ hf => Homeomorph.mem_isotopicToOne.2 <| by
      obtain ⟨F, h0, h1, hF⟩ := Homeomorph.isotopicThrough_iff.1 hf
      exact Homeomorph.isotopicThrough_iff.2 ⟨F, h0, h1, fun t => (hF t).imp fun _ hk =>
        ⟨homeoGroup_le_empty hk.1, hk.2⟩⟩

variable {o P}

/-- Forgetting the marked points keeps the representative. -/
theorem HomeoMod.forget_mk (f : homeoGroup o P) :
    HomeoMod.forget o P (QuotientGroup.mk f) =
      QuotientGroup.mk (⟨f, homeoGroup_le_empty f.2⟩ : homeoGroup o ∅) :=
  rfl

end Surface
