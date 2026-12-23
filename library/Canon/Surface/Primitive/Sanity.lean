/-
Tests for the notions of `Canon.Surface.Primitive`.
-/
import Canon.Surface.Primitive
import Canon.Lemmas.Surface.Primitive

/-!
# Tests for annuli between curves and primitive diagrams

The examples live in the open annulus `Circle × ℝ`, whose level circles `Circle × {a}` are
essential and pairwise parallel, and in the disjoint union `Circle × Bool` of two circles.  The
proofs are in `Canon.Lemmas.Surface.Primitive`.

The last two sections treat round circles in a subset of the plane, where two circles cobound an
annulus only if they are nested and the region between them lies in the subset, and the pair of
pants `ℂ ∖ {0, 5}`, whose three peripheral curves form a primitive diagram.
-/

namespace Surface.PrimitiveSanity

open Topology Set

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]

/-! ### Curves cobounding an annulus -/

/-- Cobounding an annulus is a symmetric relation: turn the annulus upside down. -/
theorem coboundAnnulus_symm {S S' : Set X} (h : CoboundAnnulus S S') : CoboundAnnulus S' S :=
  h.symm

/-- Cobounding an annulus does not depend on the order of the two curves. -/
theorem coboundAnnulus_comm {S S' : Set X} : CoboundAnnulus S S' ↔ CoboundAnnulus S' S :=
  Surface.coboundAnnulus_comm

/-- The first of two curves that cobound an annulus is a simple closed curve. -/
theorem isSimpleClosedCurve_left_of_coboundAnnulus {S S' : Set X} (h : CoboundAnnulus S S') :
    IsSimpleClosedCurve S :=
  h.isSimpleClosedCurve_left

/-- The second of two curves that cobound an annulus is a simple closed curve. -/
theorem isSimpleClosedCurve_right_of_coboundAnnulus {S S' : Set X} (h : CoboundAnnulus S S') :
    IsSimpleClosedCurve S' :=
  h.isSimpleClosedCurve_right

/-- Two curves that cobound an annulus are disjoint. -/
theorem disjoint_of_coboundAnnulus {S S' : Set X} (h : CoboundAnnulus S S') : Disjoint S S' :=
  h.disjoint

/-- No curve cobounds an annulus with itself. -/
theorem not_coboundAnnulus_self (S : Set X) : ¬ CoboundAnnulus S S :=
  Surface.not_coboundAnnulus_self S

/-- Two curves that cobound an annulus are freely homotopic; in particular one is contractible
exactly when the other is. -/
theorem isContractibleCurve_iff_of_coboundAnnulus {S S' : Set X} (h : CoboundAnnulus S S') :
    IsContractibleCurve S ↔ IsContractibleCurve S' :=
  h.isContractibleCurve_iff

/-- The image under an embedding of two curves cobounding an annulus cobounds an annulus. -/
theorem coboundAnnulus_image_of_isEmbedding {S S' : Set X} (h : CoboundAnnulus S S') {e : X → Y}
    (he : IsEmbedding e) : CoboundAnnulus (e '' S) (e '' S') :=
  h.image he

/-- A homeomorphism preserves and reflects the relation of cobounding an annulus. -/
theorem coboundAnnulus_image_homeomorph (e : X ≃ₜ Y) (S S' : Set X) :
    CoboundAnnulus (e '' S) (e '' S') ↔ CoboundAnnulus S S' :=
  Surface.coboundAnnulus_image_homeomorph e S S'

/-- Any two distinct level circles of the open annulus `Circle × ℝ` cobound an annulus. -/
theorem coboundAnnulus_levels {a b : ℝ} (hab : a ≠ b) :
    CoboundAnnulus {q : Circle × ℝ | q.2 = a} {q : Circle × ℝ | q.2 = b} :=
  Surface.coboundAnnulus_annulus_levels hab

/-- The level circles at heights `0` and `1` of `Circle × ℝ` cobound an annulus. -/
theorem coboundAnnulus_level_zero_one :
    CoboundAnnulus {q : Circle × ℝ | q.2 = 0} {q : Circle × ℝ | q.2 = 1} :=
  Surface.coboundAnnulus_annulus_levels zero_ne_one

/-- The level circle at height `0` of `Circle × ℝ` does not cobound an annulus with itself. -/
theorem not_coboundAnnulus_level_zero_self :
    ¬ CoboundAnnulus {q : Circle × ℝ | q.2 = 0} {q : Circle × ℝ | q.2 = 0} :=
  Surface.not_coboundAnnulus_self _

/-- In the disjoint union `Circle × Bool` of two circles, the two circles do not cobound an
annulus: an annulus is connected. -/
theorem not_coboundAnnulus_two_components :
    ¬ CoboundAnnulus {q : Circle × Bool | q.2 = false} {q : Circle × Bool | q.2 = true} :=
  Surface.not_coboundAnnulus_two_circles

/-- A contractible curve and an essential curve never cobound an annulus. -/
theorem not_coboundAnnulus_of_isContractibleCurve_of_not {S S' : Set X}
    (hS : IsContractibleCurve S) (hS' : ¬ IsContractibleCurve S') : ¬ CoboundAnnulus S S' :=
  hS.not_coboundAnnulus hS'

/-! ### Primitive diagrams -/

/-- The empty diagram is primitive. -/
theorem isPrimitiveDiagram_empty : IsPrimitiveDiagram (∅ : Set X) :=
  Surface.isPrimitiveDiagram_empty

/-- A primitive diagram is a multicurve. -/
theorem isMulticurve_of_isPrimitiveDiagram {C : Set X} (h : IsPrimitiveDiagram C) :
    IsMulticurve C :=
  h.isMulticurve

/-- A single simple closed curve that does not bound a disc is a primitive diagram. -/
theorem isPrimitiveDiagram_of_curve {S : Set X} (hS : IsSimpleClosedCurve S)
    (hn : ¬ BoundsDisk S) : IsPrimitiveDiagram S :=
  hS.isPrimitiveDiagram hn

/-- No level circle of the open annulus `Circle × ℝ` bounds a disc. -/
theorem not_boundsDisk_level (a : ℝ) : ¬ BoundsDisk {q : Circle × ℝ | q.2 = a} :=
  Surface.not_boundsDisk_annulus_level a

/-- Every level circle of the open annulus `Circle × ℝ` is a primitive diagram. -/
theorem isPrimitiveDiagram_level (a : ℝ) : IsPrimitiveDiagram {q : Circle × ℝ | q.2 = a} :=
  Surface.isPrimitiveDiagram_annulus_level a

/-- The core circle `Circle × {0}` of the open annulus is a primitive diagram. -/
theorem isPrimitiveDiagram_level_zero : IsPrimitiveDiagram {q : Circle × ℝ | q.2 = 0} :=
  Surface.isPrimitiveDiagram_annulus_level 0

/-- Two distinct level circles of the open annulus form a multicurve. -/
theorem isMulticurve_two_levels {a b : ℝ} (hab : a ≠ b) :
    IsMulticurve ({q : Circle × ℝ | q.2 = a} ∪ {q : Circle × ℝ | q.2 = b}) :=
  Surface.isMulticurve_annulus_two_levels hab

/-- Two distinct level circles of the open annulus are parallel, so the multicurve that they form
is not a primitive diagram. -/
theorem not_isPrimitiveDiagram_two_levels {a b : ℝ} (hab : a ≠ b) :
    ¬ IsPrimitiveDiagram ({q : Circle × ℝ | q.2 = a} ∪ {q : Circle × ℝ | q.2 = b}) :=
  Surface.not_isPrimitiveDiagram_annulus_two_levels hab

/-- The levels at heights `0` and `1` of the open annulus do not form a primitive diagram. -/
theorem not_isPrimitiveDiagram_levels_zero_one :
    ¬ IsPrimitiveDiagram ({q : Circle × ℝ | q.2 = 0} ∪ {q : Circle × ℝ | q.2 = 1}) :=
  Surface.not_isPrimitiveDiagram_annulus_two_levels zero_ne_one

/-- A single point is not a primitive diagram. -/
theorem not_isPrimitiveDiagram_singleton (x : X) : ¬ IsPrimitiveDiagram ({x} : Set X) :=
  Surface.not_isPrimitiveDiagram_singleton x

/-- The point `(1, 0)` of the open annulus is not a primitive diagram. -/
theorem not_isPrimitiveDiagram_point :
    ¬ IsPrimitiveDiagram ({((1 : Circle), (0 : ℝ))} : Set (Circle × ℝ)) :=
  Surface.not_isPrimitiveDiagram_singleton _

/-- A simple closed curve that bounds a disc is not a primitive diagram. -/
theorem not_isPrimitiveDiagram_of_boundsDisk {S : Set X} (hS : BoundsDisk S) :
    ¬ IsPrimitiveDiagram S :=
  hS.not_isPrimitiveDiagram

/-- The source's wording: in a Hausdorff space, a primitive diagram is a finite system of pairwise
disjoint simple closed curves, none of them bounding a disc and no two of them cobounding an
annulus. -/
theorem isPrimitiveDiagram_iff_exists_family [T2Space X] (C : Set X) :
    IsPrimitiveDiagram C ↔ ∃ (n : ℕ) (c : Fin n → Set X),
      (∀ i, IsSimpleClosedCurve (c i) ∧ ¬ BoundsDisk (c i)) ∧
      Pairwise (Function.onFun Disjoint c) ∧ C = ⋃ i, c i ∧
      ∀ i j, ¬ CoboundAnnulus (c i) (c j) :=
  Surface.isPrimitiveDiagram_iff_exists_family C

/-- In the disjoint union `Circle × Bool` of two circles, the two circles together form a
primitive diagram with two curves. -/
theorem isPrimitiveDiagram_two_components :
    IsPrimitiveDiagram (univ : Set (Circle × Bool)) :=
  Surface.isPrimitiveDiagram_two_circles

/-! ### Round circles in a region of the plane -/

/-- Two round circles of a subset `U` of the plane that cobound an annulus in `U` are nested,
and the closed region between them lies in `U`. -/
theorem nested_of_coboundAnnulus_sphere {U : Set ℂ} {c c' : ℂ} {r r' : ℝ} (hr : 0 < r)
    (hr' : 0 < r') (hS : Metric.sphere c r ⊆ U) (hS' : Metric.sphere c' r' ⊆ U)
    (h : CoboundAnnulus {x : ↥U | (x : ℂ) ∈ Metric.sphere c r}
      {x : ↥U | (x : ℂ) ∈ Metric.sphere c' r'}) :
    (Metric.closedBall c r ⊆ Metric.ball c' r' ∧
        Metric.closedBall c' r' \ Metric.ball c r ⊆ U) ∨
      (Metric.closedBall c' r' ⊆ Metric.ball c r ∧
        Metric.closedBall c r \ Metric.ball c' r' ⊆ U) :=
  Surface.nested_of_coboundAnnulus_sphere hr hr' hS hS' h

/-- Two concentric round circles of a subset `U` of the plane cobound an annulus in `U` exactly
when the closed region between them lies in `U`. -/
theorem coboundAnnulus_concentric_iff {U : Set ℂ} {c : ℂ} {r r' : ℝ} (hr : 0 < r) (hrr' : r < r')
    (hS : Metric.sphere c r ⊆ U) (hS' : Metric.sphere c r' ⊆ U) :
    CoboundAnnulus {x : ↥U | (x : ℂ) ∈ Metric.sphere c r}
        {x : ↥U | (x : ℂ) ∈ Metric.sphere c r'} ↔
      Metric.closedBall c r' \ Metric.ball c r ⊆ U :=
  Surface.coboundAnnulus_concentric_iff hr hrr' hS hS'

/-- Two round circles of a subset of the plane whose closed discs are disjoint never cobound an
annulus. -/
theorem not_coboundAnnulus_of_disjoint_closedBall {U : Set ℂ} {c c' : ℂ} {r r' : ℝ} (hr : 0 < r)
    (hr' : 0 < r') (hS : Metric.sphere c r ⊆ U) (hS' : Metric.sphere c' r' ⊆ U)
    (hd : Disjoint (Metric.closedBall c r) (Metric.closedBall c' r')) :
    ¬ CoboundAnnulus {x : ↥U | (x : ℂ) ∈ Metric.sphere c r}
      {x : ↥U | (x : ℂ) ∈ Metric.sphere c' r'} :=
  Surface.not_coboundAnnulus_of_disjoint_closedBall hr hr' hS hS' hd

/-- A round circle of a subset `U` of the plane whose round closed disc does not lie in `U` is a
primitive diagram: it bounds no disc in `U`. -/
theorem isPrimitiveDiagram_sphere {U : Set ℂ} {c : ℂ} {r : ℝ} (hr : 0 < r)
    (hS : Metric.sphere c r ⊆ U) (hU : ¬ Metric.closedBall c r ⊆ U) :
    IsPrimitiveDiagram {x : ↥U | (x : ℂ) ∈ Metric.sphere c r} :=
  Surface.isPrimitiveDiagram_sphere hr hS hU

/-- Finitely many pairwise disjoint round circles in a subset `U` of the plane form a primitive
diagram as soon as every one of the round discs, and every closed region between two nested
circles, contains a point outside `U`. -/
theorem isPrimitiveDiagram_iUnion_sphere {U : Set ℂ} {n : ℕ} (c : Fin n → ℂ) (r : Fin n → ℝ)
    (hr : ∀ i, 0 < r i) (hS : ∀ i, Metric.sphere (c i) (r i) ⊆ U)
    (hd : ∀ i j, i ≠ j → Disjoint (Metric.sphere (c i) (r i)) (Metric.sphere (c j) (r j)))
    (hdisc : ∀ i, ¬ Metric.closedBall (c i) (r i) ⊆ U)
    (hann : ∀ i j, i ≠ j → Metric.closedBall (c i) (r i) ⊆ Metric.ball (c j) (r j) →
      ¬ Metric.closedBall (c j) (r j) \ Metric.ball (c i) (r i) ⊆ U) :
    IsPrimitiveDiagram (⋃ i, {x : ↥U | (x : ℂ) ∈ Metric.sphere (c i) (r i)}) :=
  Surface.isPrimitiveDiagram_iUnion_sphere c r hr hS hd hdisc hann

/-! ### The pair of pants

The plane without the two points `0` and `5` is a pair of pants: a sphere with three punctures.
Its three peripheral curves are the circles of radius `1` around `0` and around `5`, and the
circle of radius `10` around `0`, which encloses both punctures. -/

/-- In the plane without the points `0` and `5`, the circles of radius `1` and `2` around `0`
cobound an annulus. -/
theorem coboundAnnulus_pants_parallel :
    CoboundAnnulus {x : ↥({0, 5}ᶜ : Set ℂ) | (x : ℂ) ∈ Metric.sphere 0 1}
      {x : ↥({0, 5}ᶜ : Set ℂ) | (x : ℂ) ∈ Metric.sphere 0 2} :=
  Surface.coboundAnnulus_pants_parallel

/-- In the plane without the points `0` and `5`, the circles of radius `1` around the two
removed points do not cobound an annulus, although they are disjoint and neither bounds a
disc. -/
theorem not_coboundAnnulus_pants_cuffs :
    ¬ CoboundAnnulus {x : ↥({0, 5}ᶜ : Set ℂ) | (x : ℂ) ∈ Metric.sphere 0 1}
      {x : ↥({0, 5}ᶜ : Set ℂ) | (x : ℂ) ∈ Metric.sphere 5 1} :=
  Surface.not_coboundAnnulus_pants_cuffs

/-- In the plane without the points `0` and `5`, the circles of radius `1` and `10` around `0`
do not cobound an annulus: the removed point `5` lies between them. -/
theorem not_coboundAnnulus_pants_cuff_waist :
    ¬ CoboundAnnulus {x : ↥({0, 5}ᶜ : Set ℂ) | (x : ℂ) ∈ Metric.sphere 0 1}
      {x : ↥({0, 5}ᶜ : Set ℂ) | (x : ℂ) ∈ Metric.sphere 0 10} :=
  Surface.not_coboundAnnulus_pants_cuff_waist

/-- The three peripheral curves of the pair of pants, the plane without the points `0` and `5`,
form a primitive diagram with three curves: the circles of radius `1` around `0` and around `5`
and the circle of radius `10` around `0`. -/
theorem isPrimitiveDiagram_pants :
    IsPrimitiveDiagram ({x : ↥({0, 5}ᶜ : Set ℂ) | (x : ℂ) ∈ Metric.sphere 0 1} ∪
      {x : ↥({0, 5}ᶜ : Set ℂ) | (x : ℂ) ∈ Metric.sphere 5 1} ∪
      {x : ↥({0, 5}ᶜ : Set ℂ) | (x : ℂ) ∈ Metric.sphere 0 10}) :=
  Surface.isPrimitiveDiagram_pants

/-- In the plane without the points `0` and `5`, the circles of radius `1` and `2` around `0`
together form a multicurve that is not a primitive diagram: the two circles are parallel. -/
theorem not_isPrimitiveDiagram_pants_parallel :
    ¬ IsPrimitiveDiagram ({x : ↥({0, 5}ᶜ : Set ℂ) | (x : ℂ) ∈ Metric.sphere 0 1} ∪
      {x : ↥({0, 5}ᶜ : Set ℂ) | (x : ℂ) ∈ Metric.sphere 0 2}) :=
  Surface.not_isPrimitiveDiagram_pants_parallel

end Surface.PrimitiveSanity
