/-
The cutting word of a closed curve along the edges of a graph on an oriented surface.
-/
import Canon.Manifold.Orientation
import Mathlib.Data.List.Cycle
import Mathlib.Data.List.Sort

/-!
# Cutting words of closed curves

A surface is cut open along the edges of a graph, for example along arcs that cut it into a disc.  A
closed curve that crosses the graph transversally is then described by its cutting word: the edges
that it crosses, in cyclic order, with the direction in which it crosses each of them.  Here the
places of the crossings on the edges are recorded as well.

## Main definitions

* `Published2.CuttingWord.HasWord o e γ w`: the closed curve `γ` has the cutting word `w` along the
  edges `e`.
-/

open Module Set
open scoped Manifold

namespace Published2.CuttingWord

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {S : Type*} [TopologicalSpace S] [ChartedSpace H S]

/-- The velocity of the curve `c` of the surface at the time `s`, in the chart at the point `c s`: a
tangent vector, as a vector of the model space. -/
noncomputable def velocity (I : ModelWithCorners ℝ E H) (c : ℝ → S) (s : ℝ) : E :=
  mfderiv 𝓘(ℝ, ℝ) I c s (1 : ℝ)

variable [IsManifold I 1 S] {ι : Type*}

/-- At the time `s` the curve `γ` of the oriented surface crosses the edge `e i` transversally at
its point `e i p`, where `0 < p < 1`, in the direction `ε`: the velocity of `γ` followed by `ε`
times the velocity of the edge is a positive basis of the tangent plane.  So `γ` passes from the
left of the edge to its right if `ε = 1` and from its right to its left if `ε = -1`. -/
def Crosses (o : Manifold.Orientation I S) (e : ι → ℝ → S) (γ : ℝ → S) (s : ℝ) :
    ι × ℤˣ × ℝ → Prop
  | (i, ε, p) => p ∈ Ioo 0 1 ∧ γ s = e i p ∧
      ∃ b : Basis (Fin (finrank ℝ E)) ℝ E, b.orientation = o.toFun (γ s) ∧
        List.ofFn b = [velocity I γ s, ε • velocity I (e i) p]

/-- The closed curve `γ` of the oriented surface `S` has the **cutting word** `w` along the edges
`e i` of a graph on `S`.

The edge `e i` is the arc of the points `e i p` with `0 < p < 1`, and the graph is the closure of
the union of the edges, that is, the edges with their end points.  The curve meets the graph only in
inner points of edges, where it crosses them transversally, and only finitely often in a period.
The word `w` lists the crossings of one period in cyclic order.  Its letter `(i, ε, p)` stands for a
crossing with the edge `e i` at the place `p`, from the left of the edge to its right if `ε = 1` and
from its right to its left if `ε = -1`.

See more: standard notion (D. Bullock, A finite set of generators for the Kauffman bracket skein algebra, 1999)
Convention: a closed curve is a map from the line of period 1, simple or not; the word is empty for a curve that misses the graph; the places on the edges are part of the word. -/
def HasWord (o : Manifold.Orientation I S) (e : ι → ℝ → S) (γ : ℝ → S) (w : Cycle (ι × ℤˣ × ℝ)) :
    Prop :=
  Function.Periodic γ 1 ∧ ∃ (t : List ℝ) (l : List (ι × ℤˣ × ℝ)), l = w ∧ t.SortedLT ∧
    (∀ s, s ∈ t ↔ s ∈ Ico 0 1 ∧ γ s ∈ closure (⋃ i, e i '' Ioo 0 1)) ∧
    List.Forall₂ (Crosses o e γ) t l

end Published2.CuttingWord
