/-
Nielsen–Thurston types of mapping classes: periodic, reducible and pseudo-Anosov classes.
-/
import Canon.Surface.Basic
import Canon.Surface.MappingClassGroup
import Canon.Surface.Curve
import Canon.Surface.Peripheral

/-!
# Pseudo-Anosov mapping classes

Let `S` be an oriented smooth manifold with a set `P` of marked points, and let `φ` be an
element of its mapping class group `Surface.Mod o P`.

* `φ` is *reducible* when one of its representatives maps onto itself a non-empty finite union
  of pairwise disjoint simple closed curves which are essential: they avoid the boundary and
  the marked points, and in the complement of these they are neither contractible nor
  peripheral.
* `φ` is *periodic* when a positive power of one of its representatives is isotopic to the
  identity, by an isotopy that need not keep the boundary pointwise fixed.
* `φ` is *pseudo-Anosov* when `S` is a surface of finite type, `P` is a finite set of points of
  its interior, and `φ` is neither reducible nor periodic.

The first two notions make sense on every manifold.  The third is the Nielsen–Thurston type of
the classes of a surface of finite type with finitely many marked points, none of them on the
boundary, and only there is a class called pseudo-Anosov.

## Main definitions

* `Surface.IsEssentialCurveSystem I P C`: `C` is a non-empty finite union of pairwise disjoint
  essential simple closed curves of the surface with marked points `P`.
* `Surface.Mod.IsReducible φ`, `Surface.Mod.IsPeriodic φ`: the two exceptional types.
* `Surface.Mod.IsPseudoAnosov φ`: the mapping class `φ` is pseudo-Anosov.
-/

open scoped Manifold ContDiff

namespace Surface

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
  {S : Type*} [TopologicalSpace S] [ChartedSpace H S] [IsManifold I ∞ S]

/-- The subset `C` of the manifold `S` with marked points `P` is a *system of essential
curves*: a non-empty finite union of pairwise disjoint simple closed curves that lie in the
interior of `S` off the marked points and are, inside the space `I.interior S \ P`, neither
contractible nor peripheral.  So no curve of the system bounds a disc, a disc with one marked
point, or an annulus running to a boundary component. -/
def IsEssentialCurveSystem (P : Set S) (C : Set S) : Prop :=
  ∃ (n : ℕ) (c : Fin n → Set ↥(I.interior S \ P)),
    (∀ i, IsSimpleClosedCurve (c i) ∧ ¬ IsContractibleCurve (c i) ∧ ¬ IsPeripheralLoop (c i)) ∧
      Pairwise (Function.onFun Disjoint c) ∧ C = ⋃ i, Subtype.val '' c i ∧ C.Nonempty

variable {I}
variable {o : Manifold.Orientation I S} {P : Set S}

/-- The mapping class `φ` is *reducible*: one of its representatives maps some system of
essential curves onto itself, possibly permuting the curves.  Equivalently, `φ` preserves up to
isotopy a non-empty family of disjoint essential simple closed curves. -/
def Mod.IsReducible (φ : Mod o P) : Prop :=
  ∃ f : diffeoGroup o P, (QuotientGroup.mk f : Mod o P) = φ ∧
    ∃ C : Set S, IsEssentialCurveSystem I P C ∧ (f : S ≃ₜ S) '' C = C

/-- The mapping class `φ` is *periodic*: for one of its representatives `f` and some `k ≥ 1`,
the power `f ^ k` is isotopic to the identity through orientation-preserving diffeomorphisms
that preserve the set of marked points.  The isotopy need not fix the boundary pointwise, so a
class is periodic when a positive power of it is a product of twists along the boundary.  On a
manifold without boundary this says that `φ` has finite order in the mapping class group. -/
def Mod.IsPeriodic (φ : Mod o P) : Prop :=
  ∃ f : diffeoGroup o P, (QuotientGroup.mk f : Mod o P) = φ ∧ ∃ k : ℕ, k ≠ 0 ∧
    SmoothIsotopicThrough I (orientationPreserving o ⊓ Homeomorph.preserving P)
      ((f : S ≃ₜ S) ^ k) 1

/-- The mapping class `φ` is *pseudo-Anosov*: the manifold `S` is a connected orientable surface
of finite type, of some genus with finitely many boundary circles and punctures, the set `P` of
marked points is finite and lies in the interior of `S`, and `φ` is neither reducible nor
periodic.

Thurston's definition asks for a homeomorphism of the interior off the marked points that stretches
a pair of measured foliations and is isotopic to a representative of `φ`.  For negative Euler
characteristic the two agree, by the theorems in the namespace `Checks.NielsenThurston`:
`isPseudoAnosov_iff_exists_isPseudoAnosovMap` for compact surfaces with boundary,
`isPseudoAnosov_iff_exists_isPseudoAnosovMap_compl` for closed surfaces with marked points, and
`isPseudoAnosov_iff_isPseudoAnosovClass` for punctured surfaces.

See more: birman-brendle-braids-survey p.73
Convention: the source's definition by exclusion, on surfaces of finite type (`Surface.IsOfType`) with finite `P` off the boundary; elsewhere no class is pseudo-Anosov; reduction curves are essential off `P` and the boundary; periodicity allows isotopies moving the boundary. -/
def Mod.IsPseudoAnosov (φ : Mod o P) : Prop :=
  (∃ g n p : ℕ, IsOfType S g n p) ∧ P.Finite ∧ P ⊆ I.interior S ∧
    ¬ Mod.IsReducible φ ∧ ¬ Mod.IsPeriodic φ

end Surface
