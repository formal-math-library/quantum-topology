/-
Generalized framed links of a punctured surface: knots and arcs between punctures.
-/
import Canon.Skein.BoundaryTangle
import Mathlib.Geometry.Manifold.Instances.Real

/-!
# Generalized framed links of a punctured surface

Let `Sbar` be a surface without boundary and `V` a set of its points, the punctures.  A
generalized framed link of the punctured surface is a framed compact one-dimensional submanifold
of `Sbar × ℝ` whose closed components avoid the vertical lines over the punctures and whose arcs
meet these lines exactly in their ends, where the framing is vertical and points upwards.

The closed components are presented by embedded annuli and the arcs by embedded rectangles, as for
framed links and boundary tangles.  In contrast to `Skein.MarkedTangle`, the ends lie over
interior points of the surface, so arcs leave a puncture in every direction.

## Main definitions

* `Skein.RogerYang.IsLinkParam V c a`: the maps parametrise a generalized framed link.
* `Skein.RogerYang.Link V`: the type of generalized framed links.
* `Skein.RogerYang.Link.IsotopicB`, `Skein.RogerYang.LinkClass V`: isotopy through generalized
  framed links and the type of isotopy classes.
* `Skein.RogerYang.LinkClass.mk L`: the class of a link.
-/

open scoped Manifold ContDiff
open Set

namespace Skein.RogerYang

variable {Sbar : Type*} [TopologicalSpace Sbar] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) Sbar]

/-- The maps `c i` and `a j` from the plane to `Sbar × ℝ` parametrise a generalized framed link of
the surface `Sbar` punctured at the points of `V`.

* The `c i` parametrise disjoint embedded closed annuli (`Skein.IsBandFamily`), and none of their
  points lies over a puncture.
* Each `a j` is smooth on the rectangle `[0, 1] × [-1, 1]` with injective differential there, the
  rectangles are embedded and pairwise disjoint, and they do not meet the annuli.
* A point of a rectangle lies over a puncture exactly when it is on one of the two ends `t = 0`,
  `t = 1`.
* Each end is a vertical segment, run through upwards as the band variable increases.

Two ends over one puncture are disjoint segments of one line, so they have distinct heights. -/
def IsLinkParam (V : Set Sbar) {n m : ℕ} (c : Fin n → ℝ × ℝ → Sbar × ℝ)
    (a : Fin m → ℝ × ℝ → Sbar × ℝ) : Prop :=
  IsBandFamily ((𝓡 2).prod 𝓘(ℝ, ℝ)) c ∧
  (∀ p ∈ bandSet c, p.1 ∉ V) ∧
  (∀ j, ContMDiffOn 𝓘(ℝ, ℝ × ℝ) ((𝓡 2).prod 𝓘(ℝ, ℝ)) ∞ (a j) bandRect) ∧
  (∀ j, ∀ p ∈ bandRect, Function.Injective
    (mfderivWithin 𝓘(ℝ, ℝ × ℝ) ((𝓡 2).prod 𝓘(ℝ, ℝ)) (a j) bandRect p)) ∧
  (∀ j j', ∀ p ∈ bandRect, ∀ p' ∈ bandRect, a j p = a j' p' → j = j' ∧ p = p') ∧
  (∀ j, ∀ p ∈ bandRect, ((a j p).1 ∈ V ↔ p.1 = 0 ∨ p.1 = 1)) ∧
  (∀ j, ∀ t ∈ ({0, 1} : Set ℝ), ∀ s ∈ Icc (-1 : ℝ) 1, (a j (t, s)).1 = (a j (t, 0)).1) ∧
  (∀ j, ∀ t ∈ ({0, 1} : Set ℝ), StrictMonoOn (fun s => (a j (t, s)).2) (Icc (-1) 1)) ∧
  Disjoint (bandSet c) (arcBandSet a)

/-- A generalized framed link of the surface `Sbar` punctured at the points of `V`: a subset of
`Sbar × ℝ` swept out by finitely many disjoint framed knots, which avoid the lines over the
punctures, and framed arcs, which meet these lines exactly in their two ends, at pairwise
distinct heights, with vertical upward framing there (`Skein.RogerYang.IsLinkParam`).  The empty
link is one of them.

See more: roger-yang-skein-algebra-arcs p.5
See more: moon-wong-roger-yang-skein p.37
Convention: links are smooth, unoriented and recorded by the points of their bands; heights are arbitrary reals in place of (0, 1); any smooth surface without boundary and any set of punctures are allowed, the source having a closed oriented surface and a finite set. -/
def Link [IsManifold (𝓡 2) ∞ Sbar] [T2Space Sbar] (V : Set Sbar) : Type _ :=
  {L : Set (Sbar × ℝ) // ∃ (n m : ℕ) (c : Fin n → ℝ × ℝ → Sbar × ℝ)
    (a : Fin m → ℝ × ℝ → Sbar × ℝ), IsLinkParam V c a ∧ L = bandSystemSet c a}

variable [IsManifold (𝓡 2) ∞ Sbar] [T2Space Sbar] {V : Set Sbar}

/-- Two generalized framed links are *isotopic* when a family of parametrisations, smooth in a
real parameter jointly with the band variables, parametrises a generalized framed link at every
time of `[0, 1]` and gives the two links at the times `0` and `1`.  So the ends may slide along
the lines over the punctures and turn around them, but their order of heights at each puncture
stays.

See more: roger-yang-skein-algebra-arcs p.5
Convention: isotopies are smooth families of links, not motions of the ambient space. -/
def Link.IsotopicB (L L' : Link V) : Prop :=
  ∃ (n m : ℕ) (c : ℝ → Fin n → ℝ × ℝ → Sbar × ℝ) (a : ℝ → Fin m → ℝ × ℝ → Sbar × ℝ),
    IsSmoothBandDeformation ((𝓡 2).prod 𝓘(ℝ, ℝ)) c a ∧
    (∀ u ∈ Icc (0 : ℝ) 1, IsLinkParam V (c u) (a u)) ∧
    L.1 = bandSystemSet (c 0) (a 0) ∧ L'.1 = bandSystemSet (c 1) (a 1)

variable (V) in
/-- The isotopy classes of generalized framed links: the quotient of the links by the equivalence
relation that isotopy generates.

See more: roger-yang-skein-algebra-arcs p.6 -/
def LinkClass : Type _ :=
  Quot (Link.IsotopicB (V := V))

/-- The isotopy class of a generalized framed link. -/
def LinkClass.mk (L : Link V) : LinkClass V :=
  Quot.mk _ L

end Skein.RogerYang
