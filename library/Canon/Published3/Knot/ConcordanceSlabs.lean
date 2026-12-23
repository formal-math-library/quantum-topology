/-
Cutting a cobordism into elementary cobordisms, and counting its critical points.
-/
import Canon.Manifold.Morse
import Mathlib.Algebra.BigOperators.Finprod
import Mathlib.Geometry.Manifold.ContMDiff.Defs

/-!
# Elementary slabs of a cobordism

The levels of a Morse function cut a cobordism into slabs.  When the critical values are distinct,
the levels can be chosen so that every slab is an elementary cobordism, with at most one critical
point.  The critical points, counted with signs, give the Euler characteristic.

A concordance of knots is an example: the cobordism is an annulus, and the function is the height.

## Main definitions

* `Published3.IsElementaryCut I f t`: the levels `t` of the function `f` cut a cobordism into
  elementary cobordisms.
* `Published3.signedCriticalCount I f`: the number of critical points of `f` of even index, less
  the number of those of odd index.
-/

open scoped Manifold ContDiff

namespace Published3

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  (I : ModelWithCorners ℝ E H) {W : Type*} [TopologicalSpace W] [ChartedSpace H W]

/-- The levels `t 0 < t 1 < ⋯ < t n` of the function `f` cut the cobordism `W` into `n` **elementary
cobordisms**.  The cobordism is a compact manifold whose boundary consists of two ends, the first
and the last level of `f`, and `f` is a Morse function on it: all critical points are
non-degenerate.  No critical point lies on one of the levels, and the slab between two consecutive
levels contains at most one critical point.

See more: juhasz-tqft-via-surgery p.11
See more: rasmussen-slice-genus p.9
Convention: a slab without critical points is a product, and there may be several such slabs. -/
structure IsElementaryCut [FiniteDimensional ℝ E] [CompactSpace W] [T2Space W] [IsManifold I ∞ W]
    (f : W → ℝ) {n : ℕ} (t : Fin (n + 1) → ℝ) : Prop where
  /-- The function is smooth. -/
  contMDiff : ContMDiff I 𝓘(ℝ, ℝ) ∞ f
  /-- The levels increase. -/
  strictMono : StrictMono t
  /-- The cobordism lies between the first level and the last one. -/
  mem_Icc : ∀ x, f x ∈ Set.Icc (t 0) (t (Fin.last n))
  /-- These two levels are its boundary. -/
  isBoundaryPoint_iff : ∀ x, I.IsBoundaryPoint x ↔ f x = t 0 ∨ f x = t (Fin.last n)
  /-- All critical points are non-degenerate. -/
  nondegenerate : ∀ x, Manifold.IsCriticalPoint I f x → Manifold.IsNondegenerateCriticalPointB I f x
  /-- No critical point lies on a level. -/
  ne : ∀ x, Manifold.IsCriticalPoint I f x → ∀ i, f x ≠ t i
  /-- A slab contains at most one critical point. -/
  subsingleton : ∀ i : Fin n,
    {x | Manifold.IsCriticalPoint I f x ∧ f x ∈ Set.Ioo (t i.castSucc) (t i.succ)}.Subsingleton

/-- The **signed number of critical points** of the function `f`: every critical point counts `1`
when its index is even and `-1` when its index is odd.  For a Morse function on a closed manifold
this is the Euler characteristic of the manifold.

See more: bohn-intro-sw-3-manifolds p.57
Convention: meant for Morse functions; infinitely many critical points count `0`. -/
noncomputable def signedCriticalCount (f : W → ℝ) : ℤ :=
  ∑ᶠ (x : W) (_ : Manifold.IsCriticalPoint I f x), (-1) ^ Manifold.morseIndexB I f x

end Published3
