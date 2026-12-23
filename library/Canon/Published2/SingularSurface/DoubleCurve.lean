import Mathlib.AlgebraicTopology.SimplicialComplex.Basic
import Mathlib.Data.Set.Card
import Mathlib.Logic.Relation

/-!
# Double curves of a singular disc

A singular disc in a triangulated 3-manifold is a simplicial map `f` of a triangulated disc `K` into
it that need not be injective. In general position `f` is injective on every simplex, and different
points with the same image form edges of `K`, if the triangulations are fine enough. These edges
come in pairs that `f` glues together. The pairs line up to curves, the double curves of the
singular disc: the first edges of the pairs make a curve in the disc, and the second edges make its
partner. The definitions serve for surfaces other than discs too.
-/

namespace Published2.SingularSurface

variable {V W : Type*}

/-- The **double edges** of the simplicial map `f` on the complex `K`: the pairs `(e, e')` of
different edges of `K` which `f` maps injectively onto one edge. The exchange of `e` and `e'` is an
involution of this set without fixed points.

See more: standard textbooks
Convention: a double edge is recorded as an ordered pair, so that each occurs in two orders. -/
def doubleEdges (K : PreAbstractSimplicialComplex V) (f : V → W) : Set (Finset V × Finset V) :=
  {p | p.1 ∈ K ∧ p.2 ∈ K ∧ p.1.card = 2 ∧ p.2.card = 2 ∧ p.1 ≠ p.2 ∧
    Set.InjOn f p.1 ∧ f '' p.1 = f '' p.2}

/-- The set `J` of edges of `K` is a **double curve** of the singular surface `f : K → W`, and the
set `J'` of edges is its **partner**, the curve that `f` glues to it.

Two double edges `(e, e')` and `(d, d')` are neighbours when `e` and `d` have a vertex `v` in
common, `e'` and `d'` have a vertex `v'` in common, and `v`, `v'` are different vertices with the
same image. Let `C` be a class of double edges for the relation of being linked by a chain of
neighbours. If `C` is a curve along which two sheets meet, then its first edges make up `J` and its
second edges make up `J'`. The conditions for this are:

* at most two members of `C` meet at a pair `(v, v')` of different vertices with the same image;
* no triangle on the first edge of a member of `C` has the same image as a triangle on the second.

See more: standard textbooks
Convention: both conditions hold for every class when `f` is in general position. The curve is closed, or ends on the boundary or at branch points, where it runs into its partner; it passes straight through triple points, and it may be its own partner. -/
def IsDoubleCurve (K : PreAbstractSimplicialComplex V) (f : V → W) (J J' : Set (Finset V)) : Prop :=
  ∃ p ∈ doubleEdges K f, ∃ C : Set (Finset V × Finset V),
    C = {q | Relation.ReflTransGen (fun q r => r ∈ doubleEdges K f ∧
      ∃ v v', v ∈ q.1 ∧ v ∈ r.1 ∧ v' ∈ q.2 ∧ v' ∈ r.2 ∧ v ≠ v' ∧ f v = f v') p q} ∧
    (∀ v v', v ≠ v' → f v = f v' → {q ∈ C | v ∈ q.1 ∧ v' ∈ q.2}.encard ≤ 2) ∧
    (∀ q ∈ C, ∀ s ∈ K, ∀ t ∈ K, s.card = 3 → t.card = 3 → q.1 ⊆ s → q.2 ⊆ t → f '' s ≠ f '' t) ∧
    J = Prod.fst '' C ∧ J' = Prod.snd '' C

end Published2.SingularSurface
