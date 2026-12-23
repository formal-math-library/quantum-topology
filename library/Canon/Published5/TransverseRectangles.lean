/-
Families of almost complex structures whose holomorphic rectangles are cut out transversally.
-/
import Canon.Published5.RectangleFamily
import Canon.Published5.RegularRectangle

/-!
# Transversality for holomorphic rectangles

The associativity of the maps of Heegaard triples comes from a count of holomorphic rectangles, of
all conformal structures.  The rectangles of index zero are counted, and the ends of the spaces of
index one give the relation.  So the family of almost complex structures over the rectangles has to
agree with the structures over strips and triangles where a rectangle breaks, and to be such that
these moduli spaces are cut out transversally.

## Main definitions

* `Published5.HasRegularRectangles`: the rectangles of index at most one are cut out transversally.
* `Published5.IsTransverseRectangleFamily`: the families of almost complex structures over the
  rectangles that are used for the count.
-/

open scoped Manifold ContDiff
open HeegaardFloer FloerAnalysis

namespace Published5

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] [Nonempty S]
  {d : ℕ}

/-- The family `J` of almost complex structures on `Sym^d(S)` over the rectangles of all heights
*has transversally cut out moduli spaces* of rectangles for the four families `a`, `b`, `c`, `e` of
curves: in every class of Whitney rectangles of index at most one every `J`-holomorphic rectangle is
regular.

See more: ozsvath-szabo-holomorphic-disks p.75 ; ozsvath-szabo-holomorphic-disks p.77
Convention: the index is the formal dimension, which counts the conformal structure; stated for any `J`, where the source's is a smooth family of nearly symmetric structures with the compatibilities of `IsTransverseRectangleFamily`. -/
def HasRegularRectangles
    (J : ℝ → EndomorphismFamily 𝓘(ℝ, Fin d → ℂ) (SymmetricProductSpace S d))
    (a b c e : Fin d → Set S) : Prop :=
  ∀ (x y v w : SymmetricProductSpace S d)
    (φ : RectangleClass (torus a) (torus b) (torus c) (torus e) x y v w),
    ∀ μ ≤ 1, IsRectangleIndex a b c e φ μ →
      ∀ u ∈ rectangleModuli 𝓘(ℝ, Fin d → ℂ) J φ, IsRegularRectangle J φ u.1 u.2

/-- The structures `J h z` on `Sym^d(S)` are a *transverse family over the rectangles* for the four
families `a 0`, …, `a 3` of curves.  They are a smooth family of nearly symmetric structures that is
compatible with the paths `P i j` over strips and the families `K i j l` over triangles, and the
moduli spaces of `J`-holomorphic rectangles of index at most one are cut out transversally.

See more: ozsvath-szabo-holomorphic-disks p.75 ; ozsvath-szabo-holomorphic-disks p.77
Convention: the index is the formal dimension, which counts the conformal structure. -/
structure IsTransverseRectangleFamily (a : Fin 4 → Fin d → Set S) (B : Set S)
    (V : Set (SymmetricProductSpace S d))
    (g : Bundle.ContMDiffRiemannianMetric 𝓘(ℝ, ℂ) ∞ ℂ fun p : S => TangentSpace 𝓘(ℝ, ℂ) p)
    (P : Fin 4 → Fin 4 → ℝ → ∀ x : SymmetricProductSpace S d,
      TangentSpace 𝓘(ℝ, Fin d → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin d → ℂ) x)
    (K : Fin 4 → Fin 4 → Fin 4 → ℂ → ∀ x : SymmetricProductSpace S d,
      TangentSpace 𝓘(ℝ, Fin d → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin d → ℂ) x)
    (J : ℝ → ℂ → ∀ x : SymmetricProductSpace S d,
      TangentSpace 𝓘(ℝ, Fin d → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin d → ℂ) x) :
    Prop extends IsRectangleFamily a B V g P K J where
  /-- The rectangles of index at most one are regular. -/
  hasRegularRectangles : HasRegularRectangles J (a 0) (a 1) (a 2) (a 3)

end Published5
