/-
Smooth annuli between curves and smooth primitive diagrams.
-/
import Canon.Surface.SmoothMulticurve

/-!
# Smooth primitive diagrams

A smooth multicurve on a surface (`Surface.IsSmoothMulticurve`) is *primitive* if no two of its
curves are parallel, that is, no two of them cobound a smoothly embedded annulus in the surface.
Every smooth multicurve consists of parallel copies of the curves of a primitive one, which is
why bases of skein algebras are indexed by primitive diagrams with a multiplicity or a colour on
every curve.

As in `Canon.Surface.SmoothMulticurve`, a surface is a Hausdorff smooth manifold modelled on the
closed half-plane.  The notions of `Canon.Surface.Primitive` are the topological forms, for
subsets of an arbitrary topological space.

## Main definitions

* `Surface.CoboundSmoothAnnulus S S'`: the two curves `S` and `S'` are the boundary circles of a
  smoothly embedded closed annulus.
* `Surface.IsSmoothPrimitiveDiagram C`: `C` is a smooth multicurve no two curves of which
  cobound a smooth annulus.
-/

open scoped Manifold ContDiff Topology

noncomputable section

namespace Surface

variable {F : Type*} [TopologicalSpace F] [ChartedSpace (EuclideanHalfSpace 2) F]

/-- Two subsets `S` and `S'` of the surface `F` *cobound a smooth annulus*: they are the two
boundary circles of a smoothly embedded closed annulus in `F`.  The annulus is given by a smooth
map `f : ℝ × ℝ → F` of period `1` in the first variable; on the closed strip `ℝ × [0, 1]` its
differential is injective, and it takes the same value at two points of the strip only if they
have the same height and their first coordinates differ by an integer.  The set `S` is the image
of the level of height `0` and `S'` is the image of the level of height `1`.  Such a map is
defined beyond the two boundary circles of the annulus, and by the inverse function theorem a
map of the plane into `F` can have injective differential only over interior points: so the
annulus and the two curves lie in the interior of `F`.

See more: abdiel-frohman-frobenius p.3
Convention: smooth form of two curves cobounding an annulus, for curves in the interior of the surface as those of a diagram are: the annulus is the image of the closed strip under a periodic smooth map of the plane that is immersive there and injective modulo the period; such a map has no boundary point of the surface as a value on the strip, so interiority is a consequence and no separate condition. -/
def CoboundSmoothAnnulus [T2Space F] [IsManifold (𝓡∂ 2) ∞ F] (S S' : Set F) : Prop :=
  ∃ f : ℝ × ℝ → F, ContMDiff 𝓘(ℝ, ℝ × ℝ) (𝓡∂ 2) ∞ f ∧
    (∀ s t, f (s + 1, t) = f (s, t)) ∧
    (∀ s, ∀ t ∈ Set.Icc (0 : ℝ) 1,
      Function.Injective (mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡∂ 2) f (s, t))) ∧
    (∀ s s', ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ t' ∈ Set.Icc (0 : ℝ) 1,
      f (s, t) = f (s', t') → t = t' ∧ ∃ k : ℤ, s' = s + k) ∧
    (Set.range fun s => f (s, 0)) = S ∧ (Set.range fun s => f (s, 1)) = S'

/-- A subset `C` of the surface `F` is a *smooth primitive diagram* if it is a smooth multicurve
(a finite union of pairwise disjoint smooth simple closed curves in the interior of `F`, none of
them bounding a smooth disc; the empty set is allowed) and no two smooth simple closed curves
contained in `C` cobound a smooth annulus in `F`.

The smooth simple closed curves contained in a smooth multicurve are its components, so the
condition says that no two curves of the diagram are parallel.

See more: abdiel-frohman-frobenius p.3
Convention: smooth form of a primitive diagram: the curves are smooth and lie in the interior of the surface, and the discs and annuli that are excluded are smoothly embedded. -/
def IsSmoothPrimitiveDiagram [T2Space F] [IsManifold (𝓡∂ 2) ∞ F] (C : Set F) : Prop :=
  IsSmoothMulticurve C ∧
    ∀ S S' : Set F, S ⊆ C → S' ⊆ C → IsSmoothSimpleClosedCurve S → IsSmoothSimpleClosedCurve S' →
      ¬ CoboundSmoothAnnulus S S'

end Surface
