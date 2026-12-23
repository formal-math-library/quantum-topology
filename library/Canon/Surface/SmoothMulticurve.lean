/-
Smooth multicurves on a surface: smooth simple closed curves, curves bounding a smooth disc,
isotopy of the surface and the isotopy classes of smooth multicurves.
-/
import Mathlib.Geometry.Manifold.Diffeomorph
import Mathlib.Geometry.Manifold.IsManifold.InteriorBoundary
import Mathlib.Geometry.Manifold.Instances.Real
import Mathlib.Geometry.Manifold.MFDeriv.Defs

/-!
# Smooth multicurves

A surface is here a Hausdorff smooth manifold `F` modelled on the closed half-plane, so that it
may have a boundary.  A link in the surface is a finite family of pairwise disjoint smooth
simple closed curves in its interior; it is a smooth multicurve when none of its curves bounds a
smooth disc.  Two subsets of the surface are smoothly isotopic when an isotopy of the surface
carries one onto the other.  The isotopy classes of smooth multicurves, the empty one included,
index Przytycki's basis of the Kauffman bracket skein module of an `I`-bundle over the surface.

The notions of `Canon.Surface.Curve` and `Canon.Surface.Multicurve` are the topological forms,
for subsets of an arbitrary topological space and isotopy through embeddings; the notions of
this file are the smooth forms, with isotopy of the whole surface.

## Main definitions

* `Surface.IsSmoothSimpleClosedCurve C`: `C` is the image of a smooth embedding of the circle
  into the interior of the surface.
* `Surface.BoundsSmoothDisk C`: `C` is the boundary circle of a smoothly embedded closed disc.
* `Surface.IsSmoothMulticurve C`: `C` is a finite disjoint union of smooth simple closed curves,
  none of them bounding a smooth disc.
* `Surface.SmoothIsotopic C D`: an isotopy of the surface carries `C` onto `D`.
* `Surface.SmoothMulticurveClass F`: the type of isotopy classes of smooth multicurves of `F`,
  with `Surface.SmoothMulticurveClass.mk C h` the class of the smooth multicurve `C`, and
  `C ∈ c` saying that the subset `C` is a smooth multicurve whose class is `c`.
-/

open scoped Manifold ContDiff Topology

noncomputable section

namespace Surface

variable {F : Type*} [TopologicalSpace F] [ChartedSpace (EuclideanHalfSpace 2) F]

/-- The subset `C` of the surface `F` is a *smooth simple closed curve*: it is the image of a
smooth closed curve `γ : ℝ → F` of period `1` whose velocity vanishes nowhere, which lies in the
interior of `F` and takes the same value at two parameters only if they differ by an integer.
The curve is the subset: it carries neither a parametrisation nor an orientation.

See more: charles-marche-multicurves p.10
Convention: smooth form of an embedded circle: the image of an injective immersion of the circle `ℝ/ℤ`, which is an embedding since the circle is compact and the surface Hausdorff; the curve lies in the interior of the surface and need not be essential. -/
def IsSmoothSimpleClosedCurve [T2Space F] [IsManifold (𝓡∂ 2) ∞ F] (C : Set F) : Prop :=
  ∃ γ : ℝ → F, ContMDiff 𝓘(ℝ, ℝ) (𝓡∂ 2) ∞ γ ∧ (∀ t, γ (t + 1) = γ t) ∧
    (∀ t, Function.Injective (mfderiv 𝓘(ℝ, ℝ) (𝓡∂ 2) γ t)) ∧
    (∀ t t', γ t = γ t' → ∃ k : ℤ, t' = t + k) ∧
    (∀ t, (𝓡∂ 2).IsInteriorPoint (γ t)) ∧ Set.range γ = C

/-- The subset `C` of the surface `F` *bounds a smooth disc*: in some smooth local coordinates
with values in the plane whose image contains the closed unit disc, `C` is the unit circle.  The
coordinates are a homeomorphism from an open subset of `F` onto an open subset of the plane that
is smooth together with its inverse.

See more: fkl-unicity p.11
Convention: smooth form of a curve bounding a disc: the disc is the preimage of the closed unit disc under smooth plane coordinates, so it is smoothly embedded and lies in the interior of the surface. -/
def BoundsSmoothDisk [T2Space F] [IsManifold (𝓡∂ 2) ∞ F] (C : Set F) : Prop :=
  ∃ e : OpenPartialHomeomorph F (EuclideanSpace ℝ (Fin 2)),
    ContMDiffOn (𝓡∂ 2) (𝓡 2) ∞ e e.source ∧ ContMDiffOn (𝓡 2) (𝓡∂ 2) ∞ e.symm e.target ∧
    Metric.closedBall 0 1 ⊆ e.target ∧ C = e.symm '' Metric.sphere 0 1

/-- The subset `C` of the surface `F` is a *smooth multicurve*: the union of finitely many
pairwise disjoint smooth simple closed curves, none of which bounds a smooth disc.  The number
of curves may be zero: the empty set is a smooth multicurve.  Parallel (isotopic) curves are
allowed.

See more: przytycki-fundamentals-kbsm p.9 ; fkl-unicity p.11 ; abdiel-frohman-frobenius p.3
Convention: a link in the surface without trivial components, as a subset; trivial components are those bounding a smooth disc, which on a surface are the null-homotopic ones, the wording of Przytycki. The curves lie in the interior of the surface. -/
def IsSmoothMulticurve [T2Space F] [IsManifold (𝓡∂ 2) ∞ F] (C : Set F) : Prop :=
  ∃ (n : ℕ) (c : Fin n → Set F),
    (∀ i, IsSmoothSimpleClosedCurve (c i) ∧ ¬ BoundsSmoothDisk (c i)) ∧
    Pairwise (Function.onFun Disjoint c) ∧ C = ⋃ i, c i

/-- Two subsets `C`, `D` of the surface `F` are *smoothly isotopic*: an isotopy of the surface,
starting at the identity, carries `C` onto `D`.  The isotopy is given as a diffeomorphism `Φ` of
`ℝ × F` which preserves the first coordinate, the time; its time-`t` map is `p ↦ (Φ (t, p)).2`,
a diffeomorphism of `F`, and the time-`1` map carries `C` onto `D`.

See more: thurston-positive-basis-skein p.2 ; przytycki-fundamentals-kbsm p.9
Convention: isotopy of the surface (ambient isotopy) carrying one subset onto the other, as for link diagrams without crossings, which are subsets; smooth in time and space; the time runs over the real line and only the times `0` and `1` are used. The boundary is carried to itself, not fixed pointwise. -/
def SmoothIsotopic [T2Space F] [IsManifold (𝓡∂ 2) ∞ F] (C D : Set F) : Prop :=
  ∃ Φ : (ℝ × F) ≃ₘ⟮𝓘(ℝ, ℝ).prod (𝓡∂ 2), 𝓘(ℝ, ℝ).prod (𝓡∂ 2)⟯ (ℝ × F),
    (∀ x, (Φ x).1 = x.1) ∧ (∀ p, Φ (0, p) = (0, p)) ∧ (fun p => (Φ (1, p)).2) '' C = D

variable (F) in
/-- The set of *isotopy classes of smooth multicurves* of the surface `F`: the smooth
multicurves of `F`, the empty one included, two of them being identified when an isotopy of the
surface carries one onto the other.  Smooth isotopy is an equivalence relation, so two smooth
multicurves have the same class exactly when they are smoothly isotopic.

See more: przytycki-fundamentals-kbsm p.9
Convention: the links in the surface without trivial components, the empty one included, up to isotopy of the surface; links are subsets, unoriented and unparametrised, in the interior of the surface. -/
def SmoothMulticurveClass [T2Space F] [IsManifold (𝓡∂ 2) ∞ F] : Type _ :=
  Quot fun C D : {C : Set F // IsSmoothMulticurve C} => SmoothIsotopic (C : Set F) D

variable [T2Space F] [IsManifold (𝓡∂ 2) ∞ F]

/-- The isotopy class of a smooth multicurve. -/
def SmoothMulticurveClass.mk (C : Set F) (h : IsSmoothMulticurve C) : SmoothMulticurveClass F :=
  Quot.mk _ ⟨C, h⟩

/-- A subset `C` of the surface is a member of an isotopy class `c` of smooth multicurves when
it is a smooth multicurve whose class is `c`. -/
instance : Membership (Set F) (SmoothMulticurveClass F) where
  mem c C := ∃ h : IsSmoothMulticurve C, SmoothMulticurveClass.mk C h = c

end Surface
