/-
Maps that carry a framed link onto the framed link associated with a graph clasper.
-/
import Canon.Clasper.Graph
import Canon.Published2.FramedLinks.NormalFraming

/-!
# The framed link of a graph clasper as the image of a given one

A graph clasper `G` stands for a framed link `L_G` with two components for each edge, along which
one does surgery.  To recognise this surgery one has to find the framed link as the image of a
framed link that is already known, in the same manifold or in another one.

## Main definition

* `Published2.GraphClasper.CarriesToLink G L ν e f`: the map `f` carries the framed link `(L, ν)`
  onto the framed link associated with `G`.
-/

open Set
open scoped Manifold ContDiff

namespace Published2.GraphClasper

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I 1 M]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] {H' : Type*} [TopologicalSpace H']
  {I' : ModelWithCorners ℝ E' H'} {M' : Type*} [TopologicalSpace M'] [ChartedSpace H' M']
  [IsManifold I' ∞ M'] {o : Manifold.Orientation I M} {γ : Set M} {n : ℕ}

/-- The map `f : M' → M` carries the framed link `(L, ν)` in `M'` **onto the framed link `L_G`
associated with the graph clasper** `G` in `M`.

The two components of `L_G` that belong to the edge `k` are numbered `(k, false)` and `(k, true)`,
after the ends of the edge; the bijection `e` says to which of them each component of `L` goes.  The
link `L_G` is given by solid tori `κ x` around its components, which are the cores `s ↦ κ x (s, 0)`,
framed by the parallels `s ↦ κ x (s, 1)`.  The map is injective on the link `L` and carries the
component `L i` onto the core of `κ (e i)`, and the differential of `f` carries the vectors of the
field `ν i` into the planes that the core spans with its parallel, and not into the tangent of the
core.

See more: habiro-claspers p.8 ; habiro-claspers p.11
Convention: the framing is respected as a line field normal to the link, so a field may go to the field of the parallel or to its opposite, which give the same framing; the parametrisations of the components and their directions do not matter. -/
def CarriesToLink (G : Clasper.GraphClasper o γ) (L : Knot.Link I' M' n)
    (ν : Fin n → ℝ → TangentBundle I' M') (e : Fin n ≃ Fin G.numEdges × Bool) (f : M' → M) : Prop :=
  FramedLinks.IsNormalFraming L ν ∧ InjOn f L.carrier ∧
    ∃ (N : Set M) (κ : Fin G.numEdges × Bool → ℝ × ℂ → M), G.IsSurgeryTube N κ ∧ ∀ i,
      f '' range (L i) = range (fun s : ℝ => κ (e i) (s, 0)) ∧
      ∀ t s, f (L i t) = κ (e i) (s, 0) → ∃ a b : ℝ, b ≠ 0 ∧
        tangentMap I' I f (ν i t) = tangentMap 𝓘(ℝ, ℝ × ℂ) I (κ (e i)) ⟨(s, 0), (a, (b : ℂ))⟩

end Published2.GraphClasper
