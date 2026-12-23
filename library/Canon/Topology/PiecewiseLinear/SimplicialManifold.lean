import Canon.Topology.PiecewiseLinear.Bistellar


open Geometry

noncomputable section

/-- An ordered complex, the simplicial complex of Barrett and Westbury: a complex, that is, a
set of vertices with a family of subsets, the simplices, closed under passing to subsets, in
which every simplex carries a total order of its vertices, the order of a face of a simplex
being the restriction of the order of the simplex.

The orders of all simplices are given by one relation `lt` on the vertices.  On the vertices of
each simplex it is a strict total order, which is the order of that simplex, and it relates two
vertices only when some simplex contains both.  The order of a face is then the restriction of
the order of the simplex, and orders of the simplices that restrict to one another on faces
are given by exactly one such relation.  The relation need not be transitive across simplices:
the boundary of a triangle may be ordered cyclically.

See more: barrett-westbury-pl-invariants p.2
Convention: the complex is Mathlib's `PreAbstractSimplicialComplex`, which leaves out the empty simplex and does not ask for finitely many vertices; the orders of the simplices are given by one relation on the vertices, a strict total order on each simplex that relates only vertices of a common simplex.
-/
structure OrderedSimplicialComplex (ι : Type*) extends PreAbstractSimplicialComplex ι where
  lt : ι → ι → Prop
  exists_mem_of_lt : ∀ {v w}, lt v w → ∃ s ∈ faces, v ∈ s ∧ w ∈ s
  irrefl : ∀ v, ¬lt v v
  trans : ∀ s ∈ faces, ∀ u ∈ s, ∀ v ∈ s, ∀ w ∈ s, lt u v → lt v w → lt u w
  total : ∀ s ∈ faces, ∀ v ∈ s, ∀ w ∈ s, v ≠ w → lt v w ∨ lt w v

namespace PreAbstractSimplicialComplex

variable {ι κ : Type*}

def IsCombinatorialMap [DecidableEq κ] (K : PreAbstractSimplicialComplex ι)
    (L : PreAbstractSimplicialComplex κ) (f : ι → κ) : Prop :=
  ∀ s ∈ K.faces, s.image f ∈ L.faces

def faceLink [DecidableEq ι] (K : PreAbstractSimplicialComplex ι) (σ : Finset ι) :
    PreAbstractSimplicialComplex ι where
  faces := {t | t ∈ K.faces ∧ Disjoint σ t ∧ σ ∪ t ∈ K.faces}
  isRelLowerSet_faces := fun _ ht => ⟨(K.isRelLowerSet_faces ht.1).1, fun _ hut hu =>
    ⟨(K.isRelLowerSet_faces ht.1).2 hut hu, ht.2.1.mono_right hut,
      (K.isRelLowerSet_faces ht.2.2).2 (Finset.union_subset_union_right hut)
        (hu.mono Finset.subset_union_right)⟩⟩

def IsStellarMove [DecidableEq ι] (K L : PreAbstractSimplicialComplex ι) : Prop :=
  K.IsStellarSubdivision L ∨ L.IsStellarSubdivision K

end PreAbstractSimplicialComplex

namespace OrderedSimplicialComplex

variable {ι κ : Type*}

def IsSimplicialMap [DecidableEq κ] (K : OrderedSimplicialComplex ι)
    (L : OrderedSimplicialComplex κ) (f : ι → κ) : Prop :=
  K.IsCombinatorialMap L.toPreAbstractSimplicialComplex f ∧
    ∀ v w, K.lt v w → f v = f w ∨ L.lt (f v) (f w)

open Classical in
def faceMap (K : OrderedSimplicialComplex ι) (σ : Finset ι) (i : ℕ) : Finset ι :=
  σ.filter fun v => (σ.filter fun w => K.lt w v).card ≠ i

def orientedBoundary (K : OrderedSimplicialComplex ι) (ε : ℤˣ) (σ : Finset ι) : Finset ι →₀ ℤ :=
  (∑ i ∈ Finset.range σ.card, Finsupp.single (K.faceMap σ i) ((ε : ℤ) * (-1) ^ i)).erase ∅

end OrderedSimplicialComplex

open scoped Classical in
structure OrientedPLManifold (n : ℕ) (M : Type*) [TopologicalSpace M] extends PLManifold n M where
  orientation : complex.Orientation n

open scoped Classical in
structure SimplicialManifold (ι : Type*) (n : ℕ) extends OrderedSimplicialComplex ι where
  isCombinatorialManifoldWithBoundary :
    (SimplicialComplex.onFinsupp (𝕜 := ℝ)
      toPreAbstractSimplicialComplex).IsCombinatorialManifoldWithBoundary n
  orientation :
    (SimplicialComplex.onFinsupp (𝕜 := ℝ) toPreAbstractSimplicialComplex).Orientation n

namespace SimplicialManifold

variable {ι : Type*} {n : ℕ}

open Classical in
def simplexSign (X : SimplicialManifold ι n) (σ : Finset ι) : ℤˣ :=
  if X.orientation.toFun (fun i : Fin (n + 1) =>
      ∑ v ∈ σ.filter fun v => (σ.filter fun w => X.lt w v).card = i, Finsupp.single v (1 : ℝ)) = 1
  then 1 else -1

end SimplicialManifold
