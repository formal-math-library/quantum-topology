/-
Tests for the notions of `Canon.Surface.SmoothPrimitive`.
-/
import Canon.Surface.SmoothPrimitive
import Canon.Lemmas.Surface.SmoothPrimitiveExamples
import Canon.Lemmas.Surface.SmoothPrimitiveTopology
import Canon.Lemmas.Surface.SmoothIsotopyRound
import Canon.Lemmas.Skein.ParallelCopy

/-!
# Tests for smooth annuli between curves and smooth primitive diagrams

The examples live on three surfaces with boundary: the closed half-plane
`EuclideanHalfSpace 2`, with the round circles `halfPlaneCircle a` of radius `1` about `(2, a)`,
a circle that touches the boundary and two astroids `(2 + r cos³ t, r sin³ t)`, closed curves
with four cusps; the half-plane without the point `(2, 0)`, in which the
circle `puncturedCircle 0` and the circle of radius `1 / 2` with the same centre go round the
puncture and are parallel, while `puncturedCircle 3` does not go round it; and the half-plane
without the points `(2, 0)` and `(2, 3)`, in which the circles `twicePuncturedCircle 0` and
`twicePuncturedCircle 3` go round one puncture each and are not parallel.  The proofs are in
`Canon.Lemmas.Surface.SmoothPrimitive`,
`Canon.Lemmas.Surface.SmoothPrimitiveExamples`, `Canon.Lemmas.SurfaceDiagram.RoundAnnulus`,
`Canon.Lemmas.SurfaceDiagram.Astroid` (the astroid is no smooth arc at its cusps),
`Canon.Lemmas.Surface.SmoothIsotopyRound` (the isotopy between the two parallel circles),
`Canon.Lemmas.Skein.ParallelCopy` (parallel copies of a curve of an oriented surface) and
`Canon.Lemmas.Surface.SmoothPrimitiveTopology` (the comparison with the annuli and the primitive
diagrams of `Canon.Surface.Primitive`, which are topological).
-/

namespace Surface.SmoothPrimitiveSanity

open scoped Manifold ContDiff Topology

open Skein.SurfaceDiagram

variable {F : Type*} [TopologicalSpace F] [T2Space F] [ChartedSpace (EuclideanHalfSpace 2) F]
  [IsManifold (𝓡∂ 2) ∞ F]

/-- The round circle of radius `1` about the point `(2, a)` of the closed half-plane. -/
abbrev halfPlaneCircle (a : ℝ) : Set (EuclideanHalfSpace 2) :=
  {x | (x.1 0 - 2) ^ 2 + (x.1 1 - a) ^ 2 = 1}

/-- The round circle of radius `1` about `(2, a)` in the half-plane without the point `(2, 0)`:
for `a = 0` it goes round the puncture, for `a = 3` it does not. -/
abbrev puncturedCircle (a : ℝ) : Set PuncturedPlane.surface :=
  {x | (x.1.1 0 - 2) ^ 2 + (x.1.1 1 - a) ^ 2 = 1}

/-- The round circle of radius `1` about `(2, a)` in the half-plane without the points `(2, 0)`
and `(2, 3)`: for `a = 0` and for `a = 3` it goes round one of the two punctures. -/
abbrev twicePuncturedCircle (a : ℝ) : Set TwoPunctures.surface :=
  {x | (x.1.1 0 - 2) ^ 2 + (x.1.1 1 - a) ^ 2 = 1}

/-! ## Curves that cobound a smooth annulus -/

/-- In the punctured half-plane the round circles of radii `1` and `1 / 2` about the puncture
cobound a smooth annulus: the region between them. -/
theorem coboundSmoothAnnulus_core_halfCircle :
    CoboundSmoothAnnulus (puncturedCircle 0)
      {x : PuncturedPlane.surface | (x.1.1 0 - 2) ^ 2 + x.1.1 1 ^ 2 = 1 / 4} :=
  PuncturedPlane.coboundSmoothAnnulus_core_halfCircle

/-- The same two circles in the other order cobound a smooth annulus as well. -/
theorem coboundSmoothAnnulus_halfCircle_core :
    CoboundSmoothAnnulus
      {x : PuncturedPlane.surface | (x.1.1 0 - 2) ^ 2 + x.1.1 1 ^ 2 = 1 / 4}
      (puncturedCircle 0) :=
  PuncturedPlane.coboundSmoothAnnulus_core_halfCircle.symm

/-- Cobounding a smooth annulus is a symmetric relation. -/
theorem coboundSmoothAnnulus_comm (S S' : Set F) :
    CoboundSmoothAnnulus S S' ↔ CoboundSmoothAnnulus S' S :=
  ⟨CoboundSmoothAnnulus.symm, CoboundSmoothAnnulus.symm⟩

/-- The first of two curves that cobound a smooth annulus is a smooth simple closed curve. -/
theorem isSmoothSimpleClosedCurve_left {S S' : Set F} (h : CoboundSmoothAnnulus S S') :
    IsSmoothSimpleClosedCurve S :=
  h.isSmoothSimpleClosedCurve_left

/-- The second of two curves that cobound a smooth annulus is a smooth simple closed curve. -/
theorem isSmoothSimpleClosedCurve_right {S S' : Set F} (h : CoboundSmoothAnnulus S S') :
    IsSmoothSimpleClosedCurve S' :=
  h.isSmoothSimpleClosedCurve_right

/-- The curves that cobound a smooth annulus lie in the interior of the surface. -/
theorem isInteriorPoint_of_coboundSmoothAnnulus {S S' : Set F} (h : CoboundSmoothAnnulus S S')
    {p : F} (hp : p ∈ S ∪ S') : (𝓡∂ 2).IsInteriorPoint p :=
  hp.elim (fun hp => h.isSmoothSimpleClosedCurve_left.isInteriorPoint hp)
    fun hp => h.isSmoothSimpleClosedCurve_right.isInteriorPoint hp

/-- The whole annulus, not only its two boundary circles, lies in the interior of the surface:
the two curves are the ends of an embedded copy of `Circle × [0, 1]` all of whose points are
interior points. -/
theorem exists_interior_annulus_of_coboundSmoothAnnulus {S S' : Set F}
    (h : CoboundSmoothAnnulus S S') :
    ∃ g : Circle × unitInterval → F, Topology.IsEmbedding g ∧
      (∀ p, (𝓡∂ 2).IsInteriorPoint (g p)) ∧
      g '' {p | p.2 = 0} = S ∧ g '' {p | p.2 = 1} = S' :=
  h.exists_interior_embedding

/-- A set through a boundary point of the surface, such as a boundary circle, cobounds no smooth
annulus with any set, on either side. -/
theorem not_coboundSmoothAnnulus_of_isBoundaryPoint {S S' : Set F} {p : F} (hp : p ∈ S)
    (hb : (𝓡∂ 2).IsBoundaryPoint p) :
    ¬ CoboundSmoothAnnulus S S' ∧ ¬ CoboundSmoothAnnulus S' S :=
  ⟨fun h => ((𝓡∂ 2).isInteriorPoint_iff_not_isBoundaryPoint p).1
      (h.isSmoothSimpleClosedCurve_left.isInteriorPoint hp) hb,
    fun h => ((𝓡∂ 2).isInteriorPoint_iff_not_isBoundaryPoint p).1
      (h.isSmoothSimpleClosedCurve_right.isInteriorPoint hp) hb⟩

/-- Two curves that cobound a smooth annulus are disjoint. -/
theorem disjoint_of_coboundSmoothAnnulus {S S' : Set F} (h : CoboundSmoothAnnulus S S') :
    Disjoint S S' :=
  h.disjoint

/-- No curve cobounds a smooth annulus with itself. -/
theorem not_coboundSmoothAnnulus_self (S : Set F) : ¬ CoboundSmoothAnnulus S S :=
  Surface.not_coboundSmoothAnnulus_self S

/-- The empty set cobounds no smooth annulus. -/
theorem not_coboundSmoothAnnulus_empty (S : Set F) : ¬ CoboundSmoothAnnulus ∅ S := fun h =>
  not_isSmoothSimpleClosedCurve_empty h.isSmoothSimpleClosedCurve_left

/-- Two curves that cobound a smooth annulus are the images of two injective loops that are
homotopic: the curves are parallel. -/
theorem exists_homotopic_of_coboundSmoothAnnulus {S S' : Set F}
    (h : CoboundSmoothAnnulus S S') :
    ∃ γ₀ γ₁ : C(Circle, F), Function.Injective γ₀ ∧ Set.range γ₀ = S ∧
      Function.Injective γ₁ ∧ Set.range γ₁ = S' ∧ γ₀.Homotopic γ₁ :=
  h.exists_homotopic

/-- A diffeomorphism of the surface preserves the pairs of curves that cobound a smooth
annulus. -/
theorem coboundSmoothAnnulus_image_iff (φ : F ≃ₘ⟮𝓡∂ 2, 𝓡∂ 2⟯ F) (S S' : Set F) :
    CoboundSmoothAnnulus (φ '' S) (φ '' S') ↔ CoboundSmoothAnnulus S S' :=
  Surface.coboundSmoothAnnulus_image_iff φ S S'

/-- In the twice-punctured half-plane the circles about the two punctures do not cobound a
smooth annulus: each goes round one puncture only. -/
theorem not_coboundSmoothAnnulus_cores :
    ¬ CoboundSmoothAnnulus (twicePuncturedCircle 0) (twicePuncturedCircle 3) :=
  TwoPunctures.not_coboundSmoothAnnulus_cores

/-- In the punctured half-plane the circle about the puncture does not cobound a smooth annulus
with a round circle that does not go round the puncture, although the two are disjoint smooth
simple closed curves. -/
theorem not_coboundSmoothAnnulus_core_circle_three :
    ¬ CoboundSmoothAnnulus (puncturedCircle 0) (puncturedCircle 3) :=
  PuncturedPlane.not_coboundSmoothAnnulus_core_circle_three

/-- The two round circles about the puncture, which cobound a smooth annulus, are smoothly
isotopic: an isotopy of the punctured half-plane, supported near the annulus, slides the circle
of radius `1` onto the circle of radius `1 / 2`. -/
theorem coboundSmoothAnnulus_and_smoothIsotopic_core_halfCircle :
    CoboundSmoothAnnulus (puncturedCircle 0)
        {x : PuncturedPlane.surface | (x.1.1 0 - 2) ^ 2 + x.1.1 1 ^ 2 = 1 / 4} ∧
      SmoothIsotopic (puncturedCircle 0)
        {x : PuncturedPlane.surface | (x.1.1 0 - 2) ^ 2 + x.1.1 1 ^ 2 = 1 / 4} :=
  ⟨PuncturedPlane.coboundSmoothAnnulus_core_halfCircle,
    Surface.PuncturedPlane.smoothIsotopic_core_halfCircle⟩

/-- On an oriented surface, every smooth simple closed curve `S` that bounds no smooth disc has
a parallel copy `S'`: the two curves cobound a smooth annulus, an isotopy of the surface carries
`S` onto `S'`, and `S ∪ S'` is a smooth multicurve that is not a smooth primitive diagram. -/
theorem exists_coboundSmoothAnnulus_of_not_boundsSmoothDisk (o : Manifold.Orientation (𝓡∂ 2) F)
    {S : Set F} (hS : IsSmoothSimpleClosedCurve S) (hd : ¬ BoundsSmoothDisk S) :
    ∃ S' : Set F, CoboundSmoothAnnulus S S' ∧ SmoothIsotopic S S' ∧
      IsSmoothMulticurve (S ∪ S') ∧ ¬ IsSmoothPrimitiveDiagram (S ∪ S') :=
  Skein.exists_parallel_copy o hS hd

/-- Two curves that cobound a smooth annulus cobound an annulus in the topological sense of
`Surface.CoboundAnnulus`: they are the two boundary circles of an embedded copy of
`Circle × [0, 1]`. -/
theorem coboundAnnulus_of_coboundSmoothAnnulus {S S' : Set F} (h : CoboundSmoothAnnulus S S') :
    CoboundAnnulus S S' :=
  h.coboundAnnulus

section HalfPlane

attribute [local instance] PuncturedPlane.t2Space_halfSpace

/-- In the half-plane, the round circle of radius `1` about `(1, 0)`, which touches the boundary
at the origin, cobounds no smooth annulus with the circle of radius `1 / 2` with the same
centre, although the region between them is a closed annulus: a smooth annulus is immersed by a
map defined beyond its two boundary circles, so it lies in the interior of the surface. -/
theorem not_coboundSmoothAnnulus_tangent_circle :
    ¬ CoboundSmoothAnnulus {x : EuclideanHalfSpace 2 | (x.1 0 - 1) ^ 2 + x.1 1 ^ 2 = 1}
      {x : EuclideanHalfSpace 2 | (x.1 0 - 1) ^ 2 + x.1 1 ^ 2 = 1 / 4} :=
  Surface.not_coboundSmoothAnnulus_tangent_circle

/-- In the half-plane, the astroid `(2 + cos³ t, sin³ t)`, a closed curve in the interior with
four cusps, cobounds no smooth annulus with the astroid of half the size about the same centre,
although the astroids of the sizes between the two sweep out the region between them: a smooth
annulus is immersed, so its two boundary circles are smooth curves. -/
theorem not_coboundSmoothAnnulus_astroid :
    ¬ CoboundSmoothAnnulus
      {x : EuclideanHalfSpace 2 | ∃ t : ℝ, x.1 0 = 2 + Real.cos t ^ 3 ∧ x.1 1 = Real.sin t ^ 3}
      {x : EuclideanHalfSpace 2 |
        ∃ t : ℝ, x.1 0 = 2 + Real.cos t ^ 3 / 2 ∧ x.1 1 = Real.sin t ^ 3 / 2} :=
  Surface.not_coboundSmoothAnnulus_astroid _

/-- The round circles of radius `1` about `(2, 0)` and `(2, 2)`, which touch at the point
`(2, 1)`, do not cobound a smooth annulus of the half-plane. -/
theorem not_coboundSmoothAnnulus_circle_zero_two :
    ¬ CoboundSmoothAnnulus (halfPlaneCircle 0) (halfPlaneCircle 2) :=
  Surface.not_coboundSmoothAnnulus_circle_zero_two

end HalfPlane

/-! ## Smooth primitive diagrams -/

/-- The empty set is a smooth primitive diagram. -/
theorem isSmoothPrimitiveDiagram_empty : IsSmoothPrimitiveDiagram (∅ : Set F) :=
  Surface.isSmoothPrimitiveDiagram_empty

/-- The round circle about the puncture is a smooth primitive diagram of the punctured
half-plane, with one curve. -/
theorem isSmoothPrimitiveDiagram_core :
    IsSmoothPrimitiveDiagram (puncturedCircle 0) :=
  PuncturedPlane.isSmoothPrimitiveDiagram_core

/-- The circles about the two punctures together are a smooth primitive diagram of the
twice-punctured half-plane, with two curves. -/
theorem isSmoothPrimitiveDiagram_cores :
    IsSmoothPrimitiveDiagram (twicePuncturedCircle 0 ∪ twicePuncturedCircle 3) :=
  TwoPunctures.isSmoothPrimitiveDiagram_cores

/-- The round circles of radii `1` and `1 / 2` about the puncture together are not a smooth
primitive diagram of the punctured half-plane: they are parallel.  They are a smooth multicurve
all the same. -/
theorem not_isSmoothPrimitiveDiagram_core_union_halfCircle :
    ¬ IsSmoothPrimitiveDiagram (puncturedCircle 0 ∪
      {x : PuncturedPlane.surface | (x.1.1 0 - 2) ^ 2 + x.1.1 1 ^ 2 = 1 / 4}) :=
  PuncturedPlane.not_isSmoothPrimitiveDiagram_core_union_halfCircle

section HalfPlane

attribute [local instance] PuncturedPlane.t2Space_halfSpace

/-- A round circle of the half-plane is not a smooth primitive diagram: it bounds a smooth
disc. -/
theorem not_isSmoothPrimitiveDiagram_circle (a : ℝ) :
    ¬ IsSmoothPrimitiveDiagram (halfPlaneCircle a) :=
  Surface.not_isSmoothPrimitiveDiagram_circle a

end HalfPlane

/-- A smooth primitive diagram is a smooth multicurve. -/
theorem isSmoothMulticurve_of_isSmoothPrimitiveDiagram {C : Set F}
    (h : IsSmoothPrimitiveDiagram C) : IsSmoothMulticurve C :=
  h.isSmoothMulticurve

/-- A subset of the surface is a smooth primitive diagram exactly when it is the union of a
finite family of pairwise disjoint smooth simple closed curves, none of which bounds a smooth
disc and no two of which cobound a smooth annulus: the curves contained in the diagram are the
curves of the family. -/
theorem isSmoothPrimitiveDiagram_iff_exists_family (C : Set F) :
    IsSmoothPrimitiveDiagram C ↔ ∃ (n : ℕ) (c : Fin n → Set F),
      (∀ i, IsSmoothSimpleClosedCurve (c i) ∧ ¬ BoundsSmoothDisk (c i)) ∧
      Pairwise (Function.onFun Disjoint c) ∧
      (∀ i j, ¬ CoboundSmoothAnnulus (c i) (c j)) ∧ C = ⋃ i, c i :=
  Surface.isSmoothPrimitiveDiagram_iff_exists_family C

/-- A single smooth simple closed curve is a smooth primitive diagram exactly when it does not
bound a smooth disc. -/
theorem isSmoothPrimitiveDiagram_iff_not_boundsSmoothDisk {S : Set F}
    (hS : IsSmoothSimpleClosedCurve S) : IsSmoothPrimitiveDiagram S ↔ ¬ BoundsSmoothDisk S :=
  ⟨fun h hd => hd.not_isSmoothPrimitiveDiagram h, hS.isSmoothPrimitiveDiagram⟩

/-- A smooth multicurve that is a primitive diagram in the topological sense of
`Surface.IsPrimitiveDiagram`, no two of its curves cobounding an embedded copy of
`Circle × [0, 1]`, is a smooth primitive diagram. -/
theorem isSmoothPrimitiveDiagram_of_isPrimitiveDiagram {C : Set F} (h : IsPrimitiveDiagram C)
    (hC : IsSmoothMulticurve C) : IsSmoothPrimitiveDiagram C :=
  h.isSmoothPrimitiveDiagram hC

/-- A diffeomorphism of the surface carries smooth primitive diagrams to smooth primitive
diagrams. -/
theorem isSmoothPrimitiveDiagram_image {C : Set F} (h : IsSmoothPrimitiveDiagram C)
    (φ : F ≃ₘ⟮𝓡∂ 2, 𝓡∂ 2⟯ F) : IsSmoothPrimitiveDiagram (φ '' C) :=
  h.image φ

/-- A subset smoothly isotopic to a smooth primitive diagram is a smooth primitive diagram. -/
theorem isSmoothPrimitiveDiagram_of_smoothIsotopic {C D : Set F} (h : SmoothIsotopic C D)
    (hC : IsSmoothPrimitiveDiagram C) : IsSmoothPrimitiveDiagram D :=
  h.isSmoothPrimitiveDiagram hC

end Surface.SmoothPrimitiveSanity
