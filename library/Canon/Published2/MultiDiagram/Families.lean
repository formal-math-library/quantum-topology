/-
Heegaard multi-diagrams with fewer or more families of circles.
-/
import Canon.FloerAnalysis.MultiDiagram
import Canon.Manifold.Intersection
import Canon.Published2.AttachingCircles.Basic

/-!
# The families of a Heegaard multi-diagram

A Heegaard quadruple-diagram `(Σ, α, β, γ, δ)` contains four triple-diagrams, such as `(Σ, α, β, γ)`
and `(Σ, α, γ, δ)`, and a diagram becomes a triple-diagram when a further set of attaching circles
is drawn on it.

## Main definitions

* `Published2.MultiDiagram.subdiagram D f hm`: the multi-diagram of the families `f i` of `D`.
* `Published2.MultiDiagram.IsFurtherFamily D δ`: the circles `δ` can be added to `D`.
-/

open Set
open scoped Manifold ContDiff

namespace Published2.MultiDiagram

variable {m n : ℕ}

/-- The **sub-diagram** of the Heegaard multi-diagram `D` on some of its families, those with the
numbers `f 0`, `f 1`, …: the same surface with the same basepoints and only these families, in this
order. For instance the families `0`, `2`, `3` of a quadruple-diagram `(Σ, α, β, γ, δ)` form the
triple-diagram `(Σ, α, γ, δ)`.

See more: ozsvath-szabo-holomorphic-disks p.65 ; ozsvath-szabo-holomorphic-disks p.59
Convention: the source uses triple-diagrams in quadruple-diagrams and pairs in triple-diagrams; here any two or more different families in any order. -/
abbrev subdiagram (D : FloerAnalysis.MultiDiagram n) (f : Fin m ↪ Fin n) (hm : 2 ≤ m) :
    FloerAnalysis.MultiDiagram m where
  two_le := hm
  genus := D.genus
  k := D.k
  d := D.d
  d_add_one := D.d_add_one
  d_pos := D.d_pos
  Surface := D.Surface
  isOfType := D.isOfType
  curve i := D.curve (f i)
  w := D.w
  curve_isSmoothEmbedding i := D.curve_isSmoothEmbedding (f i)
  curve_disjoint i := D.curve_disjoint (f i)
  transverse i j h := D.transverse (f i) (f j) (f.injective.ne h)
  no_triple_point i j l h h' h'' :=
    D.no_triple_point (f i) (f j) (f l) (f.injective.ne h) (f.injective.ne h') (f.injective.ne h'')
  w_injective := D.w_injective
  w_notMem l i := D.w_notMem l (f i)
  component i := D.component (f i)

/-- The circles `δ` are a **further family** for the Heegaard multi-diagram `D`: a set of attaching
circles for the basepoints of `D`, as many as in each family of `D`, in general position to the
circles of `D`, which means that they are transverse to these and pass through none of their
crossings.

See more: ozsvath-szabo-holomorphic-disks p.59 ; ozsvath-szabo-holomorphic-disks p.65
Convention: general position is that of `FloerAnalysis.MultiDiagram`, transversality without triple points. -/
structure IsFurtherFamily (D : FloerAnalysis.MultiDiagram n) (δ : Fin D.d → Circle → D.Surface) :
    Prop where
  /-- The circles are a set of attaching circles for the basepoints. -/
  isPointedSet : AttachingCircles.IsPointedSet D.w δ
  /-- They are transverse to the circles of `D`. -/
  transverse : ∀ i c c', Manifold.Transverse (𝓡 1) (𝓡 1) 𝓘(ℝ, ℂ) (D.curve i c) (δ c')
  /-- They pass through no crossing of two circles of `D`. -/
  no_triple_point : ∀ i j, i ≠ j → ∀ c c' c'',
    Disjoint (range (D.curve i c) ∩ range (D.curve j c')) (range (δ c''))

end Published2.MultiDiagram
