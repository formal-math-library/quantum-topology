/-
Smooth relative multicurves on a surface with boundary: systems of smooth simple closed curves
and smooth properly embedded arcs with prescribed end points, isotopy of the surface fixing the
boundary, and the isotopy classes.
-/
import Canon.Surface.SmoothMulticurve
import Canon.Manifold.PointsInward

/-!
# Smooth relative multicurves

A surface is here a Hausdorff smooth manifold `F` modelled on the closed half-plane.  A smooth
relative multicurve of `F` is a finite system of pairwise disjoint curves of two kinds: smooth
simple closed curves in the interior of `F`, none of which bounds a smooth disc, and smooth arcs
that are properly embedded: an arc meets the boundary of `F` exactly in its two end points, and
it is transverse to the boundary there.  The set `P` of the end points of the arcs is part of the
data.  Two subsets of the surface are smoothly isotopic relative to the boundary when an isotopy
of the surface which fixes every boundary point carries one onto the other.  The classes of the
smooth relative multicurves with end points `P` under this relation index Przytycki's basis of
the relative Kauffman bracket skein module of an `I`-bundle over the surface.

The notions of `Canon.Surface.RelMulticurve` are the topological forms; for `P = ∅` the notions
of this file are those of `Canon.Surface.SmoothMulticurve` with isotopies fixing the boundary.

## Main definitions

* `Surface.IsSmoothRelMulticurve P C`: the subset `C` of `F` is a smooth relative multicurve
  whose arcs have `P` as their set of end points.
* `Surface.SmoothIsotopicRelBoundary C D`: an isotopy of the surface that fixes every boundary
  point carries `C` onto `D`.
* `Surface.SmoothRelMulticurveClass P`: the type of isotopy classes of smooth relative
  multicurves with end points `P`, with `Surface.SmoothRelMulticurveClass.mk C h` the class of
  the smooth relative multicurve `C`, and `C ∈ c` saying that the subset `C` is a smooth relative
  multicurve with end points `P` whose class is `c`.
-/

open scoped Manifold ContDiff Topology
open Set

noncomputable section

namespace Surface

variable {F : Type*} [TopologicalSpace F] [ChartedSpace (EuclideanHalfSpace 2) F]

/-- The subset `C` of the surface `F` is a *smooth relative multicurve* with end points `P`: the
union of finitely many pairwise disjoint curves, each of which is either a smooth simple closed
curve in the interior of `F` that does not bound a smooth disc, or a smooth properly embedded
arc; and `P` is the set of the end points of the arcs.  An arc is the image of `[0, 1]` under a
map `γ` which is smooth on `[0, 1]` with nowhere vanishing velocity, is injective on `[0, 1]`,
meets the boundary of `F` exactly at the parameters `0` and `1`, and is transverse to the
boundary there: its velocity at each of the two ends is not tangent to the boundary
(`Manifold.boundaryTangentSpace`).  There may be no curves at all.  Arcs are not restricted: an
arc that cuts off a disc from `F` is allowed.

See more: przytycki-fundamentals-kbsm p.14
Convention: a relative link on the surface without trivial components, as a subset; smooth form of `Surface.IsRelMulticurve`; trivial components are the closed curves bounding a smooth disc; properly embedded arcs are transverse to the boundary, as usual for smooth proper embeddings. -/
def IsSmoothRelMulticurve [T2Space F] [IsManifold (𝓡∂ 2) ∞ F] (P C : Set F) : Prop :=
  ∃ (n m : ℕ) (c : Fin n → Set F) (γ : Fin m → ℝ → F),
    (∀ i, IsSmoothSimpleClosedCurve (c i) ∧ ¬ BoundsSmoothDisk (c i)) ∧
    (∀ j, ContMDiffOn 𝓘(ℝ, ℝ) (𝓡∂ 2) ∞ (γ j) (Icc 0 1) ∧
      (∀ t ∈ Icc (0 : ℝ) 1, mfderivWithin 𝓘(ℝ, ℝ) (𝓡∂ 2) (γ j) (Icc 0 1) t ≠ 0) ∧
      InjOn (γ j) (Icc 0 1) ∧
      (∀ t ∈ Icc (0 : ℝ) 1, γ j t ∈ (𝓡∂ 2).boundary F ↔ t = 0 ∨ t = 1) ∧
      ∀ e ∈ ({0, 1} : Set ℝ), mfderivWithin 𝓘(ℝ, ℝ) (𝓡∂ 2) (γ j) (Icc 0 1) e (1 : ℝ) ∉
        Manifold.boundaryTangentSpace (𝓡∂ 2) (γ j e)) ∧
    Pairwise (Function.onFun Disjoint c) ∧
    Pairwise (Function.onFun Disjoint fun j => γ j '' Icc 0 1) ∧
    (∀ i j, Disjoint (c i) (γ j '' Icc 0 1)) ∧
    C = (⋃ i, c i) ∪ ⋃ j, γ j '' Icc 0 1 ∧
    P = {x | ∃ j, γ j 0 = x ∨ γ j 1 = x}

/-- Two subsets `C`, `D` of the surface `F` are *smoothly isotopic relative to the boundary*: an
isotopy of the surface, starting at the identity and fixing every boundary point at all times,
carries `C` onto `D`.  The isotopy is given as a diffeomorphism `Φ` of `ℝ × F` which preserves
the first coordinate, the time; its time-`t` map is `p ↦ (Φ (t, p)).2`, a diffeomorphism of `F`
which fixes the boundary of `F` pointwise, and the time-`1` map carries `C` onto `D`.  This is
`Surface.SmoothIsotopic` with every boundary point fixed at all times: the isotopy is smooth in
time and space, the time runs over the real line, and only the times `0` and `1` are used. -/
def SmoothIsotopicRelBoundary [T2Space F] [IsManifold (𝓡∂ 2) ∞ F] (C D : Set F) : Prop :=
  ∃ Φ : (ℝ × F) ≃ₘ⟮𝓘(ℝ, ℝ).prod (𝓡∂ 2), 𝓘(ℝ, ℝ).prod (𝓡∂ 2)⟯ (ℝ × F),
    (∀ x, (Φ x).1 = x.1) ∧ (∀ p, Φ (0, p) = (0, p)) ∧
    (∀ t, ∀ p ∈ (𝓡∂ 2).boundary F, Φ (t, p) = (t, p)) ∧
    (fun p => (Φ (1, p)).2) '' C = D

/-- The set of *isotopy classes of smooth relative multicurves* of the surface `F` with end
points `P`: the smooth relative multicurves with end points `P`, two of them being identified
when an isotopy of the surface that fixes every boundary point carries one onto the other.
Smooth isotopy relative to the boundary is an equivalence relation, so two smooth relative
multicurves have the same class exactly when they are smoothly isotopic relative to the
boundary.

See more: przytycki-fundamentals-kbsm p.14
Convention: relative links on the surface without trivial components, with end points `P`, up to ambient isotopy fixing the boundary, here isotopy of the surface fixing every boundary point; links are unoriented subsets; smooth form of `Surface.RelMulticurveClass`; for `P = ∅` there are no arcs. -/
def SmoothRelMulticurveClass [T2Space F] [IsManifold (𝓡∂ 2) ∞ F] (P : Set F) : Type _ :=
  Quot fun C D : {C : Set F // IsSmoothRelMulticurve P C} =>
    SmoothIsotopicRelBoundary (C : Set F) D

variable [T2Space F] [IsManifold (𝓡∂ 2) ∞ F]

/-- The isotopy class of a smooth relative multicurve with end points `P`. -/
def SmoothRelMulticurveClass.mk {P : Set F} (C : Set F) (h : IsSmoothRelMulticurve P C) :
    SmoothRelMulticurveClass P :=
  Quot.mk _ ⟨C, h⟩

/-- A subset `C` of the surface is a member of an isotopy class `c` of smooth relative
multicurves with end points `P` when it is a smooth relative multicurve with end points `P`
whose class is `c`. -/
instance (P : Set F) : Membership (Set F) (SmoothRelMulticurveClass P) where
  mem c C := ∃ h : IsSmoothRelMulticurve P C, SmoothRelMulticurveClass.mk C h = c

end Surface
