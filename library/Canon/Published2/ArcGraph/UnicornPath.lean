/-
Unicorn paths in the arc graph.
-/
import Canon.Published2.ArcGraph

/-!
# Unicorn paths

Let two arcs of a surface be in minimal position, each with a chosen end.  A unicorn arc runs along
the first arc from its chosen end to a common point, and then along the second arc to its chosen
end.  The unicorn arcs are linearly ordered and lead from the first arc to the second: they are a
path in the arc graph.

An arc with a chosen end is an embedding of the real line in the surface; the chosen end is the one
at `-∞`.

## Main definitions

* `Published2.ArcGraph.IsUnicornPoint a b s t`: the common point `a s = b t` determines a unicorn
  arc.
* `Published2.ArcGraph.unicornArc a b p`: this arc.
* `Published2.ArcGraph.IsUnicornPath a b c`: the list `c` is the unicorn path between `a` and `b`.
* `Published2.ArcGraph.unicornPaths c d`: the unicorn paths between two vertices of the arc graph.
-/

namespace Published2.ArcGraph

open Set Teichmuller Topology

/-- Two arcs `a` and `b`, each with the end at `-∞` as its chosen end, *in minimal position*. -/
def AreArcsInMinimalPosition {S : Type*} [TopologicalSpace S] (a b : ℝ → S) : Prop :=
  IsEmbedding a ∧ IsEmbedding b ∧ InMinimalPosition (range a) (range b)

/-- Let the arcs `a` and `b` be in minimal position. Their common point `a s = b t` *determines a
unicorn arc*: the part of `a` and the part of `b` from the chosen ends to this point have no other
common point, so that together they are an embedded arc.

See more: hpw-slim-unicorns-uniform p.2
Convention: an arc is a map of the real line into the surface without its boundary and punctures, and its chosen end is the one at `-∞`; the source has arcs with end points on the boundary. -/
def IsUnicornPoint {S : Type*} [TopologicalSpace S] (a b : ℝ → S) (s t : ℝ) : Prop :=
  AreArcsInMinimalPosition a b ∧ a s = b t ∧ a '' Iic s ∩ b '' Iic t = {a s}

/-- The *unicorn arc* of two arcs `a` and `b` that is determined by their common point
`a p.1 = b p.2`: the union of the parts of `a` and `b` from the chosen ends to this point.

See more: hpw-slim-unicorns-uniform p.2
Convention: an arc is a map of the real line into the surface without its boundary and punctures, and its chosen end is the one at `-∞`; the union is a unicorn arc if `Published2.ArcGraph.IsUnicornPoint` holds. -/
def unicornArc {S : Type*} (a b : ℝ → S) (p : ℝ × ℝ) : Set S :=
  a '' Iic p.1 ∪ b '' Iic p.2

/-- Let the arcs `a` and `b` be in minimal position. The list `c` of arcs is the *unicorn path*
between them: it begins with `a` and ends with `b`, and between them it has all unicorn arcs of `a`
and `b`, in the order in which the part of `a` decreases and the part of `b` increases.

See more: hpw-slim-unicorns-uniform p.3
Convention: an arc is a map of the real line into the surface without its boundary and punctures, and its chosen end is the one at `-∞`. -/
def IsUnicornPath {S : Type*} [TopologicalSpace S] (a b : ℝ → S) (c : List (Set S)) : Prop :=
  AreArcsInMinimalPosition a b ∧ ∃ l : List (ℝ × ℝ), (∀ p, p ∈ l ↔ IsUnicornPoint a b p.1 p.2) ∧
    l.Pairwise (fun p q => q.1 < p.1 ∧ p.2 < q.2) ∧
      c = range a :: (l.map (unicornArc a b) ++ [range b])

/-- The *unicorn paths between the vertices* `c` and `d` of the arc graph: the unicorn paths between
arcs of these classes, for all choices of ends of the two arcs, as lists of classes.

See more: hpw-slim-unicorns-uniform p.5
Convention: reversing an arc chooses its other end. -/
def unicornPaths {S : Type*} [TopologicalSpace S] (c d : IsotopyClass S) :
    Set (List (IsotopyClass S)) :=
  {l | ∃ a b : ℝ → S, IsotopyClass.mk (range a) = c ∧ IsotopyClass.mk (range b) = d ∧
    ∃ q, IsUnicornPath a b q ∧ l = q.map IsotopyClass.mk}

end Published2.ArcGraph
