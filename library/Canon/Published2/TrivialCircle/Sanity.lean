/-
Tests for the union of a framed link with a trivial framed knot.
-/
import Canon.Published2.TrivialCircle
import Canon.Skein.UnknotFramingRelation.Sanity
import Canon.Lemmas.Skein.Kauffman.Basic

/-!
# Tests for the union with a trivial framed knot

* The relation is the one by which the Kauffman bracket skein module is defined, and it also agrees
  with `Skein.IsUnknotUnion`, which needs no orientation.
* The unions of the empty link with a trivial framed knot are the trivial framed knots; in `ℝ³` the
  flat annulus is one.
* The union has one component more, so a link is never its own union with a trivial framed knot.
* A ring around the flat annulus is disjoint from it but linked with it; the two together are no
  union of the ring with a trivial framed knot.
* In the Kauffman bracket skein module `[L ⊔ T₁] = -(A² + A⁻²) [L]`.
-/

namespace Published2.TrivialCircle.Sanity

open Skein Skein.ModuleSanity
open scoped Manifold ContDiff

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M]

/-- The relation is the one that appears in the skein relations of the library. -/
theorem isTrivialCircleUnion_iff_isTrivialUnion {o : Manifold.Orientation I M}
    {L L' : FramedLink I M} : IsTrivialCircleUnion o L L' ↔ IsTrivialUnion o L L' :=
  Iff.rfl

/-- The relation does not depend on the orientation: it agrees with the union with an unknot of
framing zero in a coordinate ball of either orientation. -/
theorem isTrivialCircleUnion_iff_isUnknotUnion {o : Manifold.Orientation I M}
    {L L' : FramedLink I M} : IsTrivialCircleUnion o L L' ↔ IsUnknotUnion L L' :=
  (UnknotFramingRelationSanity.isUnknotUnion_iff_isTrivialUnion o).symm

/-- The unions of the empty link with a trivial framed knot are the trivial framed knots. -/
theorem isTrivialCircleUnion_empty_iff [T2Space M] {o : Manifold.Orientation I M}
    {T : FramedLink I M} : IsTrivialCircleUnion o ∅ T ↔ IsTrivialKnot o T :=
  isTrivialUnion_empty_iff

/-- The flat annulus between the circles of radius one and two in the plane is a framed link of
three-space, the union of the empty link with a trivial framed knot. -/
theorem exists_isTrivialCircleUnion_annulus :
    ∃ L : FramedLink (𝓡 3) (EuclideanSpace ℝ (Fin 3)),
      (L : Set (EuclideanSpace ℝ (Fin 3))) = standardAnnulus ∧
        IsTrivialCircleUnion (Manifold.Orientation.euclidean 3) ∅ L := by
  obtain ⟨L, hL, h, -⟩ := exists_isTrivialUnion_euclidean ℤ 1
  exact ⟨L, hL, h⟩

/-- The union with a trivial framed knot has one component more. -/
theorem card_connectedComponents [T2Space M] {o : Manifold.Orientation I M} {L L' : FramedLink I M}
    (h : IsTrivialCircleUnion o L L') :
    Nat.card (ConnectedComponents (L' : Set M)) =
      Nat.card (ConnectedComponents (L : Set M)) + 1 :=
  isTrivialUnion_card_connectedComponents h

/-- No framed link is its own union with a trivial framed knot. -/
theorem not_isTrivialCircleUnion_self [T2Space M] (o : Manifold.Orientation I M)
    (L : FramedLink I M) : ¬ IsTrivialCircleUnion o L L :=
  not_isTrivialUnion_self o L

/-- The flat annulus with a ring around it is no union of the ring with a trivial framed knot,
although the two are disjoint: they are linked. -/
theorem not_isTrivialCircleUnion_annulusWithRing :
    Disjoint (annulusRing : Set (EuclideanSpace ℝ (Fin 3))) standardAnnulus ∧
      (annulusWithRing : Set (EuclideanSpace ℝ (Fin 3))) = ↑annulusRing ∪ standardAnnulus ∧
      ¬ IsTrivialCircleUnion (Manifold.Orientation.euclidean 3) annulusRing annulusWithRing :=
  ⟨not_isTrivialUnion_annulusWithRing.1, coe_annulusWithRing.trans (Set.union_comm _ _),
    not_isTrivialUnion_annulusWithRing.2⟩

/-- In the Kauffman bracket skein module a trivial component is a factor `-(A² + A⁻²)`. -/
theorem mk_of_isTrivialCircleUnion {o : Manifold.Orientation I M} (R : Type*) [CommRing R] (A : Rˣ)
    {L L' : FramedLink I M} (h : IsTrivialCircleUnion o L L') :
    SkeinModule.mk o R A L' =
      -(((A : R) * (A : R) + ((A⁻¹ : Rˣ) : R) * ((A⁻¹ : Rˣ) : R)) • SkeinModule.mk o R A L) :=
  SkeinModule.mk_trivialUnion o R A h

end Published2.TrivialCircle.Sanity
