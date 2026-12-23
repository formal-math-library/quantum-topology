/-
Links in a thickened marked surface, in the sense of Przytycki and Sikora, and their isotopy
classes.
-/
import Canon.Skein.BoundaryTangle

/-!
# Links of a marked surface

A marked surface is a surface `F` together with a set `B` of marked points on its boundary.  A
link of the marked surface `(F, B)` is a compact framed unoriented one-dimensional submanifold of
the thickened surface `F × ℝ` whose end points lie over the marked points, where the framing
runs along the boundary of `F`, and whose components with end points carry no half twist.

Framed curves are presented by bands, as for framed links and boundary tangles: a closed
component is an embedded annulus and a component with end points is an embedded rectangle, and
the link is recorded by the set of points of its bands.  At an end point the framing runs along
the boundary of `F` when the corresponding end of the rectangle is a horizontal segment of
`∂F × ℝ`; this is where these links differ from boundary tangles, whose ends are vertical.

## Main definitions

* `Skein.IsFlatBand I g`: the projection of the rectangle `g` to the surface is an immersion.
* `Skein.IsUntwistedBand I g`: the rectangle `g` can be deformed, with its two ends fixed, into
  a flat one.
* `Skein.IsMarkedLinkParam I B c a`: the maps `c i` and `a j` parametrise the closed components
  and the components with end points of a link of the marked surface `(F, B)`.
* `Skein.IsMarkedLink I B L`: the subset `L` of `F × ℝ` is a link of `(F, B)`.
* `Skein.MarkedLink I B`: the type of links of `(F, B)`.
* `Skein.MarkedLink.IsotopicB`, `Skein.MarkedLinkClass I B`: isotopy through links of `(F, B)`
  and the type of isotopy classes.
* `Skein.MarkedLinkClass.mk L`: the isotopy class of the link `L`.

The surface is any manifold `F` modelled on `I`; in the applications it has dimension two.  The
marked points are any subset `B` of `F`; only those on the boundary matter, and theorems about
marked surfaces assume that `B` is finite.
-/

open scoped Manifold ContDiff
open Set

namespace Skein

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  (I : ModelWithCorners ℝ E H) {F : Type*} [TopologicalSpace F] [ChartedSpace H F]

/-- The rectangle parametrised by `g` in the thickened surface `F × ℝ` is *flat*: its projection
to the surface `F` has injective differential at every point of the closed rectangle, so the
band lies over `F` without ever standing upright.  The framing of its core is then parallel to
`F`. -/
def IsFlatBand (g : ℝ × ℝ → F × ℝ) : Prop :=
  ∀ p ∈ bandRect,
    Function.Injective (mfderivWithin 𝓘(ℝ, ℝ × ℝ) I (fun q => (g q).1) bandRect p)

/-- The rectangle parametrised by `g` in the thickened surface `F × ℝ` is *untwisted*: it can be
deformed into a flat rectangle while its two ends stay fixed.  That is, there is a family `G u`
of parametrised rectangles, smooth in the parameter `u` jointly with the variables of the
rectangle, such that for every `u ∈ [0, 1]` the rectangle `G u` is embedded and meets the
boundary of `F × ℝ` exactly in its two ends, where it agrees with `g`; the rectangle `G 0` is
`g`; and the rectangle `G 1` is flat.  A rectangle with a half twist is not untwisted. -/
def IsUntwistedBand (g : ℝ × ℝ → F × ℝ) : Prop :=
  ∃ G : ℝ → Fin 1 → ℝ × ℝ → F × ℝ,
    IsSmoothBandDeformation (I.prod 𝓘(ℝ, ℝ)) (fun _ => (Fin.elim0 : Fin 0 → ℝ × ℝ → F × ℝ)) G ∧
    (∀ u ∈ Icc (0 : ℝ) 1,
      IsBandSystem (I.prod 𝓘(ℝ, ℝ)) (Fin.elim0 : Fin 0 → ℝ × ℝ → F × ℝ) (G u)) ∧
    (∀ u ∈ Icc (0 : ℝ) 1, ∀ p ∈ bandRect, p.1 = 0 ∨ p.1 = 1 → G u 0 p = g p) ∧
    (∀ p ∈ bandRect, G 0 0 p = g p) ∧ IsFlatBand I (G 1 0)

/-- The maps `c i` (`i < n`) and `a j` (`j < m`) from the plane to `F × ℝ` parametrise a *link of
the marked surface* `(F, B)` in the thickened surface `F × ℝ`.

* The maps parametrise a system of pairwise disjoint bands, as in `Skein.IsBandSystem`: the
  `c i` give embedded closed annuli in the interior of `F × ℝ`, the `a j` give embedded
  rectangles meeting the boundary of `F × ℝ` exactly in their two ends.
* Each end of a rectangle is horizontal: all its points have the same height.  It is then a
  segment of the boundary of `F` at that height, so the framing at the end point of the
  component runs along the boundary of `F`.
* Each end of a rectangle has exactly one point over the set `B` of marked points: the
  component ends over a marked point.
* Each rectangle is untwisted, as in `Skein.IsUntwistedBand`: with its ends fixed it can be
  deformed into a rectangle whose framing is parallel to `F`.

See more: przytycki-sikora-skein-algebras-surfaces p.1
Convention: the thickened surface is F × ℝ, heights are arbitrary real numbers; a framed curve is given by a band, the framing at an end point by the direction of the end of the band, the end point by the point of that end over B; transversality at the ends is not imposed. -/
def IsMarkedLinkParam (B : Set F) {n m : ℕ} (c : Fin n → ℝ × ℝ → F × ℝ)
    (a : Fin m → ℝ × ℝ → F × ℝ) : Prop :=
  IsBandSystem (I.prod 𝓘(ℝ, ℝ)) c a ∧
  (∀ j, ∀ p ∈ bandRect, ∀ q ∈ bandRect, p.1 = q.1 → p.1 = 0 ∨ p.1 = 1 →
    (a j p).2 = (a j q).2) ∧
  (∀ j, ∀ t ∈ ({0, 1} : Set ℝ), ∃! p, p ∈ bandRect ∧ p.1 = t ∧ (a j p).1 ∈ B) ∧
  ∀ j, IsUntwistedBand I (a j)

/-- The subset `L` of the thickened surface `F × ℝ` is a *link of the marked surface* `(F, B)`:
it is the set of points of the bands of a compact framed unoriented one-dimensional submanifold
of `F × ℝ` whose end points lie over marked points, with framing along the boundary of `F`
there, and whose components with end points are untwisted (see `Skein.IsMarkedLinkParam`).  The
empty set is such a link.  When `B` is empty the link has no end points: it is a framed link in
the interior of `F × ℝ`.

See more: przytycki-sikora-skein-algebras-surfaces p.1
Convention: a link is recorded by the set of points of its bands, so it carries neither an orientation nor an ordering of its components. -/
def IsMarkedLink (B : Set F) (L : Set (F × ℝ)) : Prop :=
  ∃ (n m : ℕ) (c : Fin n → ℝ × ℝ → F × ℝ) (a : Fin m → ℝ × ℝ → F × ℝ),
    IsMarkedLinkParam I B c a ∧ L = bandSystemSet c a

/-- The type of links of the marked surface `(F, B)` in the thickened surface `F × ℝ`: the
subsets `L` of `F × ℝ` with `Skein.IsMarkedLink I B L`. -/
def MarkedLink (B : Set F) : Type _ :=
  {L : Set (F × ℝ) // IsMarkedLink I B L}

variable {I} {B : Set F}

/-- Two links of the marked surface `(F, B)` are *isotopic* if one can be deformed into the
other through links of `(F, B)`: there is a family of parametrisations, depending smoothly on a
real parameter `u` jointly with the variables of the bands, which parametrises a link of
`(F, B)` for every `u ∈ [0, 1]`, gives the first link at `u = 0` and the second at `u = 1`.

See more: przytycki-sikora-skein-algebras-surfaces p.1
Convention: an isotopy is a smooth family of links of the marked surface, not a motion of the ambient space; the isotopy classes are the classes of the equivalence relation generated by this relation. -/
def MarkedLink.IsotopicB (L L' : MarkedLink I B) : Prop :=
  ∃ (n m : ℕ) (c : ℝ → Fin n → ℝ × ℝ → F × ℝ) (a : ℝ → Fin m → ℝ × ℝ → F × ℝ),
    IsSmoothBandDeformation (I.prod 𝓘(ℝ, ℝ)) c a ∧
    (∀ u ∈ Icc (0 : ℝ) 1, IsMarkedLinkParam I B (c u) (a u)) ∧
    L.1 = bandSystemSet (c 0) (a 0) ∧ L'.1 = bandSystemSet (c 1) (a 1)

variable (I B) in
/-- The set of isotopy classes of links of the marked surface `(F, B)`, the class of the empty
link included: the quotient of the type of links by the equivalence relation generated by
isotopy.

See more: przytycki-sikora-skein-algebras-surfaces p.1 -/
def MarkedLinkClass : Type _ :=
  Quot (MarkedLink.IsotopicB (I := I) (B := B))

/-- The isotopy class of a link of the marked surface `(F, B)`. -/
def MarkedLinkClass.mk (L : MarkedLink I B) : MarkedLinkClass I B :=
  Quot.mk _ L

end Skein
