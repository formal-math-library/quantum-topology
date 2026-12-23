import Mathlib.AlgebraicTopology.SimplicialComplex.Basic
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Mathlib.Algebra.Group.Int.Units
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Set.Card
import Mathlib.Tactic.FinCases

/-!
# Ordered simplicial complexes and singular 3-manifolds

Finite abstract simplicial complexes with a total order on the vertices of each simplex, singular
3-manifolds in the sense of Barrett and Westbury, and their orientations by signs on tetrahedra.
-/

namespace Canon

universe u

variable {V : Type u} [DecidableEq V]

/-- An abstract simplicial complex on the vertex set `V` together with a strict total order on
the vertices of each simplex. The orders are restrictions of one relation on vertices, so the
order of a face is the one induced from any simplex containing it.



-/
structure OrderedSimplicialComplex (V : Type u) [DecidableEq V] extends
    AbstractSimplicialComplex V where
  /-- `rel v w` says that `v` comes before `w`. -/
  rel : V → V → Prop
  /-- Related vertices span an edge. -/
  mem_of_rel : ∀ {v w}, rel v w → {v, w} ∈ faces
  /-- No vertex comes before itself. -/
  rel_irrefl : ∀ v, ¬ rel v v
  /-- The relation is transitive on each simplex. -/
  rel_trans : ∀ {s}, s ∈ faces → ∀ u ∈ s, ∀ v ∈ s, ∀ w ∈ s, rel u v → rel v w → rel u w
  /-- Two distinct vertices of a simplex are comparable. -/
  rel_or_rel : ∀ {s}, s ∈ faces → ∀ v ∈ s, ∀ w ∈ s, v ≠ w → rel v w ∨ rel w v

namespace OrderedSimplicialComplex

variable (K : OrderedSimplicialComplex V)

/-- An `n`-simplex of an ordered complex, given by its vertices in increasing order.

-/
def Simplex (n : ℕ) : Type u :=
  {f : Fin (n + 1) → V //
    (∀ i j : Fin (n + 1), i < j → K.rel (f i) (f j)) ∧ Finset.univ.image f ∈ K.faces}

namespace Simplex

variable {K} {n : ℕ}

instance : CoeFun (K.Simplex n) fun _ => Fin (n + 1) → V := ⟨Subtype.val⟩

/-- The vertices of the simplex as a set. -/
def vertices (s : K.Simplex n) : Finset V := Finset.univ.image s.1

theorem injective (s : K.Simplex n) : Function.Injective s.1 := by
  intro i j h
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hlt
  · exact K.rel_irrefl _ (h ▸ s.2.1 i j hlt)
  · exact K.rel_irrefl _ (h ▸ s.2.1 j i hlt)

/-- The subsimplex on the vertices with the positions in the range of an increasing map. -/
def restrict {m : ℕ} (s : K.Simplex n) (g : Fin (m + 1) → Fin (n + 1)) (hg : StrictMono g) :
    K.Simplex m :=
  ⟨fun i => s.1 (g i), fun _ _ h => s.2.1 _ _ (hg h),
    (K.isRelLowerSet_faces s.2.2).2
      (Finset.image_subset_iff.2 fun i _ => Finset.mem_image_of_mem _ (Finset.mem_univ (g i)))
      (Finset.univ_nonempty.image _)⟩

/-- The face `∂ᵢ` obtained by omitting the `i`-th vertex.

-/
def face (s : K.Simplex (n + 1)) (i : Fin (n + 2)) : K.Simplex n :=
  s.restrict i.succAbove i.strictMono_succAbove

/-- The edge between the vertices in positions `i` and `j`, where `i < j`. -/
def edge (s : K.Simplex n) (i j : Fin (n + 1)) (h : i < j) : K.Simplex 1 :=
  ⟨![s.1 i, s.1 j], fun a b hab => by
      fin_cases a <;> fin_cases b <;> first | exact s.2.1 i j h | exact absurd hab (by decide),
    (K.isRelLowerSet_faces s.2.2).2
      (fun x hx => by
        obtain ⟨a, -, rfl⟩ := Finset.mem_image.1 hx
        fin_cases a <;> exact Finset.mem_image_of_mem _ (Finset.mem_univ _))
      (Finset.univ_nonempty.image _)⟩

end Simplex

noncomputable instance [Finite V] (n : ℕ) : Fintype (K.Simplex n) :=
  haveI : Finite (K.Simplex n) := Subtype.finite
  Fintype.ofFinite _

noncomputable instance (n : ℕ) : DecidableEq (K.Simplex n) := Classical.decEq _

end OrderedSimplicialComplex

namespace SimplicialComplex

variable (K : AbstractSimplicialComplex V)

/-- The vertices of the link of the simplex `s`. -/
def linkVertices (s : Finset V) : Set V := {v | v ∉ s ∧ insert v s ∈ K.faces}

/-- The graph formed by the link of `s` in dimensions zero and one. -/
def linkGraph (s : Finset V) : SimpleGraph (linkVertices K s) :=
  SimpleGraph.fromRel fun v w => insert v.1 (insert w.1 s) ∈ K.faces

/-- A singular 3-manifold: a finite, at most three-dimensional complex whose triangles have
two-point links and whose edges have circles as links.



-/
structure IsSingularManifold [Finite V] : Prop where
  /-- Simplices have at most four vertices. -/
  card_le : ∀ s ∈ K.faces, s.card ≤ 4
  /-- The link of an edge is connected. -/
  edge_link_connected : ∀ s ∈ K.faces, s.card = 2 → (linkGraph K s).Connected
  /-- In the link of an edge each vertex has exactly two neighbours. -/
  edge_link_degree : ∀ s ∈ K.faces, s.card = 2 →
    ∀ v, ((linkGraph K s).neighborSet v).ncard = 2
  /-- The link of a triangle consists of two points. -/
  triangle_link : ∀ s ∈ K.faces, s.card = 3 → (linkVertices K s).ncard = 2

end SimplicialComplex

/-- An oriented singular 3-manifold with a simplicial structure: a singular 3-manifold with
ordered simplices and a sign on each tetrahedron, `+` when its orientation is that of the
increasing order of its vertices, such that the two tetrahedra at each triangle induce opposite
signs on it, the `i`-th face of `+(0123)` having sign `(-1) ^ i`.

-/
structure OrientedSingularManifold (V : Type u) [DecidableEq V] [Finite V] extends
    OrderedSimplicialComplex V where
  /-- The underlying complex is a singular 3-manifold. -/
  isSingularManifold :
    SimplicialComplex.IsSingularManifold toOrderedSimplicialComplex.toAbstractSimplicialComplex
  /-- The sign of each tetrahedron. -/
  sign : toOrderedSimplicialComplex.Simplex 3 → ℤˣ
  /-- Two tetrahedra meeting in a triangle induce opposite signs on it. -/
  sign_coherent : ∀ (t t' : toOrderedSimplicialComplex.Simplex 3) (i j : Fin 4), t ≠ t' →
    t.face i = t'.face j → sign t' * (-1) ^ (j : ℕ) = -(sign t * (-1) ^ (i : ℕ))

end Canon
