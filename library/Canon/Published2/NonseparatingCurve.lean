/-
The complexes of non-separating curves of a surface.
-/
import Canon.Manifold.Intersection
import Canon.Surface.CurveClass
import Canon.Surface.HumphriesSystem
import Mathlib.AlgebraicTopology.SimplicialComplex.Basic
import Mathlib.Geometry.Manifold.Instances.Sphere

/-!
# Complexes of non-separating curves

The cut systems of a surface are joined by moves in which one curve is replaced by a curve that
meets it once.  The proofs that every two cut systems are joined in this way first join single
curves: any two non-separating curves are the ends of a chain of non-separating curves in which
neighbours are disjoint or meet once.  Such chains are the edge paths of a simplicial complex, and
there is such a complex for every bound on the number of common points.

## Main definitions

* `Published2.NonseparatingCurve I S`: the smooth non-separating curves of the surface `S`.
* `Published2.NonseparatingCurve.IsNear`: two such curves are neighbours.
* `Published2.nonseparatingCurveComplex S k`: the complex of the isotopy classes of non-separating
  curves that meet at most `k` times.
-/

open scoped Manifold ContDiff
open Set

namespace Published2

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
  (S : Type*) [TopologicalSpace S] [ChartedSpace H S]

/-- A *non-separating curve* of the surface `S`: a smooth embedding of the circle in `S` whose image
has connected complement.

See more: standard textbooks
Convention: `S` is meant to have dimension two, which is not asked for; the curve is parametrised and smooth; the surface may have a boundary, which the curve may meet. -/
structure NonseparatingCurve [IsManifold I ∞ S] [T2Space S] where
  /-- The parametrisation of the curve. -/
  toFun : Circle → S
  /-- The parametrisation is smooth. -/
  contMDiff : ContMDiff (𝓡 1) I ∞ toFun
  /-- The curve has no double points. -/
  injective : Function.Injective toFun
  /-- The velocity of the curve vanishes nowhere. -/
  injective_mfderiv : ∀ z, Function.Injective (mfderiv (𝓡 1) I toFun z)
  /-- The curve does not disconnect the surface. -/
  isNonseparatingCurve : Surface.IsNonseparatingCurve (range toFun)

namespace NonseparatingCurve

variable {I S} [IsManifold I ∞ S] [T2Space S]

instance : CoeFun (NonseparatingCurve I S) fun _ => Circle → S := ⟨toFun⟩

/-- Two non-separating curves are *near* each other, that is, equal or neighbours in the graph of
non-separating curves: they have the same image, or they are transverse and have at most one
common point.

See more: standard textbooks
Convention: the curves themselves are compared, not their isotopy classes; disjoint curves count as neighbours as well as curves that meet once. -/
def IsNear [FiniteDimensional ℝ E] (a b : NonseparatingCurve I S) : Prop :=
  range a = range b ∨ Manifold.Transverse (𝓡 1) (𝓡 1) I a b ∧ (range a ∩ range b).Subsingleton

end NonseparatingCurve

/-- The *complex of non-separating curves* `C^(k)` of the surface `S`: the simplicial complex whose
vertices are the isotopy classes of non-separating simple closed curves, and whose simplices are the
finite sets of such classes any two of which have geometric intersection number at most `k`.

See more: standard textbooks
See more: putman-johnson-homomorphism-its p.5
Convention: `S` is meant to be a closed oriented surface, which is not asked for. -/
def nonseparatingCurveComplex (S : Type*) [TopologicalSpace S] (k : ℕ) :
    AbstractSimplicialComplex {c : Surface.CurveClass S //
      ∃ (C : Set S) (hC : Surface.IsNonseparatingCurve C), Surface.CurveClass.mk C hC.1 = c} where
  faces := {s | s.Nonempty ∧ ∀ c ∈ s, ∀ d ∈ s, c ≠ d → c.1.intersection d.1 ≤ k}
  isRelLowerSet_faces := fun _ hs =>
    ⟨hs.1, fun _ hts ht => ⟨ht, fun c hc d hd => hs.2 c (hts hc) d (hts hd)⟩⟩
  singleton_mem c := ⟨Finset.singleton_nonempty c, by simp⟩

end Published2
