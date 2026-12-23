/-
Classes of curves of a surface in its skein algebra.
-/
import Canon.Knot.Basic
import Canon.Skein.Algebra
import Canon.Skein.Cable

/-!
# Classes of curves in the skein algebra of a surface

A simple closed curve of an oriented surface `F`, or a system of disjoint such curves, gives an
element of the skein algebra of `F`: the class of the framed link of the thickened surface
`F × ℝ` whose bands stand vertically over the curves.  Framed links avoid the boundary of the
thickened surface, so a system of curves that meets the boundary of `F`, such as a boundary
circle, is first moved into the interior by an isotopy of the surface.

## Main definitions

* `Skein.IsInwardPush I C Φ`: the maps `Φ u`, for `0 ≤ u ≤ 1`, are an isotopy of embeddings of
  the surface into itself which starts at the identity and moves `C` into the interior.
* `Skein.inwardCopy I C`: the subset `C` itself, or its image under an inward push when `C` is
  a link that meets the boundary.
* `Skein.curveClass o R A C`: the class of the subset `C` of the surface, framed vertically.
-/

open scoped Manifold ContDiff

noncomputable section

namespace Skein

section Push

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  (I : ModelWithCorners ℝ E H) {F : Type*} [TopologicalSpace F] [ChartedSpace H F]

/-- The maps `Φ u : F → F`, for `0 ≤ u ≤ 1`, push the subset `C` of the surface `F` into the
interior of `F`.  The conditions are: `Φ u x` is smooth in `u` and `x` together; `Φ 0` is the
identity; for every `u` in `[0, 1]` the map `Φ u` is injective, its differential is injective
at every point, and it sends interior points of `F` to interior points; and for `0 < u ≤ 1`
the map `Φ u` sends every point of `C` to an interior point of `F`. -/
def IsInwardPush (C : Set F) (Φ : ℝ → F → F) : Prop :=
  ContMDiff (𝓘(ℝ, ℝ).prod I) I ∞ (Function.uncurry Φ) ∧
  (∀ x, Φ 0 x = x) ∧
  (∀ u ∈ Set.Icc (0 : ℝ) 1, Function.Injective (Φ u) ∧
    (∀ x, Function.Injective (mfderiv I I (Φ u) x)) ∧
    ∀ x, I.IsInteriorPoint x → I.IsInteriorPoint (Φ u x)) ∧
  ∀ u ∈ Set.Ioc (0 : ℝ) 1, ∀ x ∈ C, I.IsInteriorPoint (Φ u x)

open Classical in
/-- A copy of the subset `C` of the surface `F` that avoids the boundary where this can be
arranged.  If `C` has a point that is not an interior point of `F`, is the union of the
components of a link of `F` (finitely many disjoint smooth simple closed curves), and admits an
inward push `Φ` (`Skein.IsInwardPush`), the copy is the image `Φ 1 '' C` of `C` at the end of
such a push.  In every other case, in particular when `C` lies in the interior of `F`, the copy
is `C` itself.  On a Hausdorff surface every link admits an inward push, and the class of the
vertical band over the copy does not depend on the push. -/
def inwardCopy (C : Set F) : Set F :=
  if h : (∃ x ∈ C, ¬ I.IsInteriorPoint x) ∧
      (∃ (n : ℕ) (K : Knot.Link I F n), K.carrier = C) ∧
      ∃ Φ : ℝ → F → F, IsInwardPush I C Φ then
    h.2.2.choose 1 '' C
  else C

end Push

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {F : Type*} [TopologicalSpace F] [ChartedSpace H F] [IsManifold I ∞ F]

/-- The element represented by a subset `C` of the oriented surface `F`, with its vertical
framing, in the skein module of the thickened surface `F × ℝ`, that is, in the skein algebra of
`F`.  For a smooth simple closed curve `C` in the interior of `F`, or a union `C` of finitely
many disjoint such curves, the set `C × [-1, 1]` is a framed link of `F × ℝ`: over each curve
stands the band swept out by the vertical segments of heights between `-1` and `1` through its
points.  The value is the class of this framed link.  A system of curves that meets the boundary
of `F`, such as a boundary circle of `F`, is replaced by its copy `Skein.inwardCopy I C` pushed
into the interior, and the value is the class of the vertical band over that copy.  The empty
set of curves gives the class of the empty link, which is the unit of the skein algebra.

See more: bullock-przytycki-multiplicative p.2
Convention: the value is the knot's class in the skein algebra of `F`, as the source multiplies curves in (2.1). In `F × ℝ` the band is the curves times the heights -1 to 1. Curves meeting the boundary are first pushed inside by an isotopy (the class does not depend on it). No framed link: the empty link. -/
def curveClass [T2Space F] (o : Manifold.Orientation I F) (R : Type*) [CommRing R] (A : Rˣ)
    (C : Set F) :
    SkeinModule (thickenedOrientation o) R A :=
  SkeinModule.mk (thickenedOrientation o) R A
    (FramedLink.ofSet (I.prod 𝓘(ℝ, ℝ)) (inwardCopy I C ×ˢ Set.Icc (-1 : ℝ) 1))

end Skein
