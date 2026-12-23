import Canon.Other.Proofs.Manifold.Triangulation.Singular
import Canon.Other.Proofs.Manifold.Triangulation.SingularPL

/-!
# Combinatorial 3-manifolds and oriented combinatorial 4-manifolds

Links of vertices, combinatorial spheres, combinatorial 3-manifolds, and combinatorial 4-manifolds
with ordered simplices and an orientation given by signs on the 4-simplices.
-/

namespace Canon

universe u

variable {V : Type u} [DecidableEq V]

namespace SimplicialComplex

/-- The link of a vertex `v`: the simplices that do not contain `v` and span a simplex with it,
as a complex on the neighbours of `v`.

-/
def vertexLink (K : AbstractSimplicialComplex V) (v : V) :
    AbstractSimplicialComplex (linkVertices K {v}) where
  faces := {s | s.Nonempty ∧ insert v (s.map (Function.Embedding.subtype _)) ∈ K.faces}
  isRelLowerSet_faces := fun _ hs =>
    ⟨hs.1, fun _ hts ht => ⟨ht, (K.isRelLowerSet_faces hs.2).2
      (Finset.insert_subset_insert _ (Finset.map_subset_map.2 hts))
      (Finset.insert_nonempty _ _)⟩⟩
  singleton_mem w := ⟨Finset.singleton_nonempty _, by
    have h : insert (w : V) ({v} : Finset V) ∈ K.faces := w.2.2
    rw [Finset.pair_comm] at h
    simpa using h⟩

/-- The boundary of the simplex on `n + 2` vertices: all its non-empty proper faces. It is the
standard combinatorial `n`-sphere.

-/
def simplexBoundary (n : ℕ) : AbstractSimplicialComplex (Fin (n + 2)) where
  faces := {s | s.Nonempty ∧ s ≠ Finset.univ}
  isRelLowerSet_faces := fun _ hs =>
    ⟨hs.1, fun t hts ht => ⟨ht, fun h => hs.2 (Finset.univ_subset_iff.1 (h ▸ hts))⟩⟩
  singleton_mem v := ⟨Finset.singleton_nonempty _, fun h => by
    have h' := congrArg Finset.card h
    simp at h'⟩

/-- A finite complex is a combinatorial `n`-sphere if it is piecewise-linearly homeomorphic to
the boundary of the simplex of dimension `n + 1`.

-/
def IsCombinatorialSphere {W : Type u} [Fintype W] (n : ℕ) (L : AbstractSimplicialComplex W) :
    Prop :=
  Nonempty (PLHomeomorph L (simplexBoundary n))

open Classical in
/-- A finite complex is a combinatorial 3-manifold, a triangulation of a closed piecewise-linear
3-manifold, if the link of each vertex is a combinatorial 2-sphere.


-/
def IsCombinatorialThreeManifold [Fintype V] (K : AbstractSimplicialComplex V) : Prop :=
  ∀ v, IsCombinatorialSphere 2 (vertexLink K v)

open Classical in
/-- A finite complex is a combinatorial 4-manifold if the link of each vertex is a combinatorial
3-sphere.


-/
def IsCombinatorialFourManifold [Fintype V] (K : AbstractSimplicialComplex V) : Prop :=
  ∀ v, IsCombinatorialSphere 3 (vertexLink K v)

end SimplicialComplex

/-- An ordered oriented combinatorial 4-manifold: a combinatorial 4-manifold, a total order of
all its vertices, which orders the vertices of every simplex, and a sign on each 4-simplex, `+`
when its orientation is that of the increasing order of its vertices, such that two 4-simplices
at a common tetrahedron induce opposite signs on it, the `i`-th face of a `+` simplex having
sign `(-1) ^ i`.


-/
structure OrientedCombinatorialFourManifold (V : Type u) [DecidableEq V] [Fintype V] extends
    OrderedSimplicialComplex V where
  /-- The total order on the vertices. -/
  order : LinearOrder V
  /-- The order of each simplex is the restriction of the total order of the vertices. -/
  rel_iff : ∀ v w, rel v w ↔ order.lt v w ∧ {v, w} ∈ faces
  /-- The underlying complex is a combinatorial 4-manifold. -/
  isCombinatorialFourManifold : SimplicialComplex.IsCombinatorialFourManifold
    toOrderedSimplicialComplex.toAbstractSimplicialComplex
  /-- The sign of each 4-simplex. -/
  sign : toOrderedSimplicialComplex.Simplex 4 → ℤˣ
  /-- Two 4-simplices meeting in a tetrahedron induce opposite signs on it. -/
  sign_coherent : ∀ (t t' : toOrderedSimplicialComplex.Simplex 4) (i j : Fin 5), t ≠ t' →
    t.face i = t'.face j → sign t' * (-1) ^ (j : ℕ) = -(sign t * (-1) ^ (i : ℕ))

namespace OrderedSimplicialComplex.Simplex

variable {K : OrderedSimplicialComplex V} {n : ℕ}

/-- The triangle on the vertices in positions `i`, `j`, `l`, where `i < j < l`. -/
def triangle (s : K.Simplex n) (i j l : Fin (n + 1)) (h : i < j ∧ j < l) : K.Simplex 2 :=
  ⟨![s.1 i, s.1 j, s.1 l], fun a b hab => by
      fin_cases a <;> fin_cases b <;> first
        | exact s.2.1 i j h.1
        | exact s.2.1 j l h.2
        | exact s.2.1 i l (h.1.trans h.2)
        | exact absurd hab (by decide),
    (K.isRelLowerSet_faces s.2.2).2
      (fun x hx => by
        obtain ⟨a, -, rfl⟩ := Finset.mem_image.1 hx
        fin_cases a <;> exact Finset.mem_image_of_mem _ (Finset.mem_univ _))
      (Finset.univ_nonempty.image _)⟩

end OrderedSimplicialComplex.Simplex

end Canon
