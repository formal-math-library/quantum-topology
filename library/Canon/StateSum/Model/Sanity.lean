/-
Tests for state sum models and their simplicial invariant.
-/
import Canon.StateSum.Model
import Canon.Lemmas.ComplementaryLemmas.StateSum.SimplicialTrace
import Canon.Lemmas.StateSum.SimplicialInvariant
import Canon.Lemmas.StateSum.ModelBasis
import Canon.Lemmas.SimplicialComplex.JoinSphere

/-!
# Tests for state sum models and their simplicial invariant

The running example of a closed oriented manifold is the boundary of the 4-simplex with vertices
`Fin 5`, a triangulated 3-sphere: the complex `skeleton (Fin 5) 3` with the orientation
`simplexBoundaryOrientation 4`, in which the tetrahedra opposite to the vertices `0`, `2`, `4`
are positively ordered and those opposite to `1`, `3` negatively.  Its simplices are ordered by
the order of `Fin 5`.  The second example, `joinSphere`, is the join of the boundaries of two
triangles, a 3-sphere with nine tetrahedra whose simplices are ordered by a relation that is
cyclic on the first triangle, `0 < 1 < 2 < 0`: a simplicial structure that comes from no order
of the vertices.  The running example of a model is `scalarModel p n`: every state space is the
ground field, and the partition functions of a labelled tetrahedron are the scalars `p` and `n`
of its six labels.  Three further models have larger or varying state spaces: `projectorModel`
and `identityModel` on coordinate spaces, and `flatModel`, whose state spaces depend on the
labels.  The general statements hold for every relation `<` that orders the simplices of the
complex (`PreAbstractSimplicialComplex.IsOrdered`), in particular for every total order of the
vertices: every triangle of an oriented singular manifold is an input of exactly one tetrahedron
and an output of exactly one, the contraction of the partition functions does not depend on
the bases of the state spaces, and it is the trace of the tensor product of the partition functions.

Outside oriented simplicial singular manifolds the simplicial invariant is `0` by convention:
the section on the default tests this for a set of orderings that is no orientation, for a
single tetrahedron, on which the contraction of the partition function depends on the bases, and
for a 3-sphere with a triangle that the relation `<` does not order.
-/

namespace StateSum.ModelSanity

open PreAbstractSimplicialComplex
open scoped TensorProduct

universe u v w

/-- The state sum model of rank one with labels `I`: every state space is the ground field, and
the partition functions of the tetrahedron with labels `a, b, c, d, e, f` are the multiplications
by `p a b c d e f` (positive orientation) and by `n a b c d e f` (negative orientation). -/
noncomputable def scalarModel {k : Type u} [Field k] {I : Type v}
    (p n : I → I → I → I → I → I → k) : Model.{u, v, u} k I where
  H _ _ _ := k
  addCommGroup _ _ _ := inferInstance
  module _ _ _ := inferInstance
  finite _ _ _ := inferInstance
  pos a b c d e f := p a b c d e f • LinearMap.id
  neg a b c d e f := n a b c d e f • LinearMap.id

/-- The state sum model whose state spaces are planes and all of whose partition functions are
the tensor square of the projector onto the first coordinate axis. -/
noncomputable def projectorModel (k : Type u) [Field k] (I : Type v) : Model.{u, v, u} k I where
  H _ _ _ := Fin 2 → k
  addCommGroup _ _ _ := inferInstance
  module _ _ _ := inferInstance
  finite _ _ _ := inferInstance
  pos _ _ _ _ _ _ := TensorProduct.map (axisProjector k) (axisProjector k)
  neg _ _ _ _ _ _ := TensorProduct.map (axisProjector k) (axisProjector k)

/-- The state sum model of flat labellings, with labels in a type `G` with an addition: the
state space of the triangle `(012)` with the labels `a`, `b`, `c` on its edges `(12)`, `(02)`,
`(01)` is the ground field if `b = a + c` and zero otherwise, and all matrix coefficients of the
partition functions in the standard bases are `1`.  For a group `G` these are the state spaces
and partition functions of the category of `G`-graded vector spaces. -/
noncomputable def flatModel (k : Type u) [Field k] (G : Type v) [Add G] [DecidableEq G] :
    Model.{u, v, u} k G where
  H a b c := Fin (if b = a + c then 1 else 0) → k
  addCommGroup _ _ _ := inferInstance
  module _ _ _ := inferInstance
  finite _ _ _ := inferInstance
  pos _ _ _ _ _ _ := onesMap k _ _ _ _
  neg _ _ _ _ _ _ := onesMap k _ _ _ _

/-- The state sum model whose state spaces all are the coordinate space `k^r` and whose
partition functions all are the identity of `k^r ⊗ k^r`. -/
noncomputable def identityModel (k : Type u) [Field k] (I : Type v) (r : ℕ) :
    Model.{u, v, u} k I where
  H _ _ _ := Fin r → k
  addCommGroup _ _ _ := inferInstance
  module _ _ _ := inferInstance
  finite _ _ _ := inferInstance
  pos _ _ _ _ _ _ := LinearMap.id
  neg _ _ _ _ _ _ := LinearMap.id

/-! ### The data of a model -/

/-- Every state space of a model has a finite basis. -/
theorem exists_basis_stateSpace {k : Type u} [Field k] {I : Type v} (M : Model.{u, v, w} k I)
    (a b c : I) : ∃ m : ℕ, Nonempty (Module.Basis (Fin m) k (M.H a b c)) :=
  ⟨_, ⟨Module.finBasis k (M.H a b c)⟩⟩

/-- A space of infinite dimension, such as the polynomials in one variable, is not a state space
of any model. -/
theorem not_exists_stateSpace_finsupp {k : Type u} [Field k] {I : Type v}
    (M : Model.{u, v, w} k I) (a b c : I) : ¬ Nonempty (M.H a b c ≃ₗ[k] (ℕ →₀ k)) := by
  rintro ⟨e⟩
  have h1 : Module.finrank k (ℕ →₀ k) = 0 := by
    rw [Module.finrank, rank_finsupp_self]
    simp
  have h2 := Module.Finite.equiv e
  have := Module.finrank_pos_iff_exists_ne_zero (R := k) (M := ℕ →₀ k)
  exact absurd (this.2 ⟨Finsupp.single 0 1, by simp⟩) (by omega)

/-! ### Values of the simplicial invariant -/

/-- The scalar `q` of the tetrahedron `(x₀ x₁ x₂ x₃)` when the edge `x < y` carries the label
`g x y`: the value of `q` at the labels of the edges `(x₀x₁), (x₀x₂), (x₁x₂), (x₂x₃), (x₁x₃),
(x₀x₃)`, in the order of the arguments of the partition functions of a model. -/
def scalarAt {k : Type u} {I : Type v} {V : Type w} (q : I → I → I → I → I → I → k)
    (g : V → V → I) (x₀ x₁ x₂ x₃ : V) : k :=
  q (g x₀ x₁) (g x₀ x₂) (g x₁ x₂) (g x₂ x₃) (g x₁ x₃) (g x₀ x₃)

/-- The simplicial invariant of the model of rank one on the boundary of the 4-simplex, with the
label `g x y` on the edge `x < y`: the product over the five tetrahedra `(x₀ x₁ x₂ x₃)` of the
scalar of the labels of the edges `(x₀x₁), (x₀x₂), (x₁x₂), (x₂x₃), (x₁x₃), (x₀x₃)` (`scalarAt`),
which is `p` for the tetrahedra `(1234)`, `(0134)`, `(0123)` opposite to an even vertex and `n`
for `(0234)`, `(0124)`. -/
theorem simplicialInvariant_scalarModel_sphere {k : Type u} [Field k] {I : Type v}
    (p n : I → I → I → I → I → I → k) (g : Fin 5 → Fin 5 → I) :
    simplicialInvariant (scalarModel p n) (skeleton (Fin 5) 3) (simplexBoundaryOrientation 4)
        (fun e => g e.1.1 e.1.2) =
      scalarAt p g 1 2 3 4 * scalarAt n g 0 2 3 4 * scalarAt p g 0 1 3 4 *
        scalarAt n g 0 1 2 4 * scalarAt p g 0 1 2 3 := by
  unfold scalarAt
  have hu : ∀ x y z : I, Unique (Fin (Module.finrank k ((scalarModel p n).H x y z))) :=
    fun _ _ _ => (finCongr (Module.finrank_self k)).unique
  rw [simplicialInvariant_eq_ite,
    if_pos ⟨isSingularManifold_skeleton (by simp), isOrientation_skeleton⟩]
  unfold Model.contraction
  rw [finsum_unique, finprod_ordTetrahedron_sphere]
  have h0 : (sphereTetrahedron 0).toFun ∈ simplexBoundaryOrientation 4 :=
    (toFun_sphereTetrahedron_mem_iff 0).2 (by decide)
  have h1 : (sphereTetrahedron 1).toFun ∉ simplexBoundaryOrientation 4 :=
    fun h => absurd ((toFun_sphereTetrahedron_mem_iff 1).1 h) (by decide)
  have h2 : (sphereTetrahedron 2).toFun ∈ simplexBoundaryOrientation 4 :=
    (toFun_sphereTetrahedron_mem_iff 2).2 (by decide)
  have h3 : (sphereTetrahedron 3).toFun ∉ simplexBoundaryOrientation 4 :=
    fun h => absurd ((toFun_sphereTetrahedron_mem_iff 3).1 h) (by decide)
  have h4 : (sphereTetrahedron 4).toFun ∈ simplexBoundaryOrientation 4 :=
    (toFun_sphereTetrahedron_mem_iff 4).2 (by decide)
  unfold Model.tetrahedronWeight
  rw [if_pos h0, if_neg h1, if_pos h2, if_neg h3, if_pos h4]
  congr 1
  · congr 1
    · congr 1
      · congr 1
        · exact repr_tensorProduct_smul_id_of_subsingleton _ _ _ _ _ _ _
        · exact repr_tensorProduct_smul_id_of_subsingleton _ _ _ _ _ _ _
      · exact repr_tensorProduct_smul_id_of_subsingleton _ _ _ _ _ _ _
    · exact repr_tensorProduct_smul_id_of_subsingleton _ _ _ _ _ _ _
  · exact repr_tensorProduct_smul_id_of_subsingleton _ _ _ _ _ _ _

/-- The opposite of the standard orientation of the boundary of the 4-simplex, made of the
orderings of its tetrahedra that are not positive, is an orientation of it. -/
theorem isOrientation_skeleton_opposite :
    (skeleton (Fin 5) 3).IsOrientation
      {v | Function.Injective v ∧ v ∉ simplexBoundaryOrientation 4} := by
  have h := isOrientation_skeleton.opposite
  have he : {v : Fin 4 → Fin 5 | Function.Injective v ∧
      Finset.univ.image v ∈ (skeleton (Fin 5) 3).faces ∧ v ∉ simplexBoundaryOrientation 4} =
      {v | Function.Injective v ∧ v ∉ simplexBoundaryOrientation 4} := by
    ext v
    exact ⟨fun hv => ⟨hv.1, hv.2.2⟩, fun hv => ⟨hv.1,
      ⟨Finset.image_nonempty.mpr Finset.univ_nonempty,
        (card_image_of_injective_ordering hv.1).le⟩, hv.2⟩⟩
  rwa [he] at h

/-- With the opposite orientation of the boundary of the 4-simplex the two partition functions
exchange their roles: the tetrahedra opposite to an even vertex now contribute `n` and the others
`p`, at the same labels. -/
theorem simplicialInvariant_scalarModel_sphere_opposite {k : Type u} [Field k] {I : Type v}
    (p n : I → I → I → I → I → I → k) (g : Fin 5 → Fin 5 → I) :
    simplicialInvariant (scalarModel p n) (skeleton (Fin 5) 3)
        {v | Function.Injective v ∧ v ∉ simplexBoundaryOrientation 4} (fun e => g e.1.1 e.1.2) =
      scalarAt n g 1 2 3 4 * scalarAt p g 0 2 3 4 * scalarAt n g 0 1 3 4 *
        scalarAt p g 0 1 2 4 * scalarAt n g 0 1 2 3 := by
  unfold scalarAt
  have hu : ∀ x y z : I, Unique (Fin (Module.finrank k ((scalarModel p n).H x y z))) :=
    fun _ _ _ => (finCongr (Module.finrank_self k)).unique
  rw [simplicialInvariant_eq_ite,
    if_pos ⟨isSingularManifold_skeleton (by simp), isOrientation_skeleton_opposite⟩]
  unfold Model.contraction
  rw [finsum_unique, finprod_ordTetrahedron_sphere]
  have h0 : (sphereTetrahedron 0).toFun ∉
      {v | Function.Injective v ∧ v ∉ simplexBoundaryOrientation 4} :=
    fun h => h.2 ((toFun_sphereTetrahedron_mem_iff 0).2 (by decide))
  have h1 : (sphereTetrahedron 1).toFun ∈
      {v | Function.Injective v ∧ v ∉ simplexBoundaryOrientation 4} :=
    ⟨OrdTetrahedron.toFun_injective _,
      fun h => absurd ((toFun_sphereTetrahedron_mem_iff 1).1 h) (by decide)⟩
  have h2 : (sphereTetrahedron 2).toFun ∉
      {v | Function.Injective v ∧ v ∉ simplexBoundaryOrientation 4} :=
    fun h => h.2 ((toFun_sphereTetrahedron_mem_iff 2).2 (by decide))
  have h3 : (sphereTetrahedron 3).toFun ∈
      {v | Function.Injective v ∧ v ∉ simplexBoundaryOrientation 4} :=
    ⟨OrdTetrahedron.toFun_injective _,
      fun h => absurd ((toFun_sphereTetrahedron_mem_iff 3).1 h) (by decide)⟩
  have h4 : (sphereTetrahedron 4).toFun ∉
      {v | Function.Injective v ∧ v ∉ simplexBoundaryOrientation 4} :=
    fun h => h.2 ((toFun_sphereTetrahedron_mem_iff 4).2 (by decide))
  unfold Model.tetrahedronWeight
  rw [if_neg h0, if_pos h1, if_neg h2, if_pos h3, if_neg h4]
  congr 1
  · congr 1
    · congr 1
      · congr 1
        · exact repr_tensorProduct_smul_id_of_subsingleton _ _ _ _ _ _ _
        · exact repr_tensorProduct_smul_id_of_subsingleton _ _ _ _ _ _ _
      · exact repr_tensorProduct_smul_id_of_subsingleton _ _ _ _ _ _ _
    · exact repr_tensorProduct_smul_id_of_subsingleton _ _ _ _ _ _ _
  · exact repr_tensorProduct_smul_id_of_subsingleton _ _ _ _ _ _ _

/-! ### A simplicial structure that comes from no order of the vertices -/

/-- The simplices of the join of the boundaries of the triangles `{0, 1, 2}` and `{3, 4, 5}` are
ordered by the relation `<` of its six vertices, in which `0 < 1 < 2 < 0`; this relation is not
transitive, so it is the relation `<` of no total order of the vertices. -/
theorem isVertexOrder_joinSphere_and_not_linearOrder :
    joinSphere.IsVertexOrder (· < ·) ∧
      ¬ ∃ o : LinearOrder JoinVertex, ∀ x y : JoinVertex, x < y ↔ o.lt x y :=
  ⟨IsOrdered.isVertexOrder, JoinVertex.not_exists_linearOrder⟩

/-- The simplicial invariant of the model of rank one on the join of the boundaries of two
triangles, with the cyclic orders of its simplices and the label `g x y` on the edge `x < y`:
the product over the nine ordered tetrahedra, each an edge of the first triangle in its cyclic
order `(01)`, `(12)`, `(20)` followed by an edge of the second, of the scalar of the labels,
which is `n` for the three tetrahedra through the edge `(35)` and `p` for the six through `(34)`
or `(45)`.  The tetrahedron on `0, 2, 3, 4` enters with its vertices in the order `(2034)`, not
`(0234)`. -/
theorem simplicialInvariant_scalarModel_joinSphere {k : Type u} [Field k] {I : Type v}
    (p n : I → I → I → I → I → I → k) (g : JoinVertex → JoinVertex → I) :
    simplicialInvariant (scalarModel p n) joinSphere joinSphereOrientation
        (fun e => g e.1.1 e.1.2) =
      scalarAt p g 0 1 3 4 * scalarAt p g 1 2 3 4 * scalarAt p g 2 0 3 4 *
        scalarAt n g 0 1 3 5 * scalarAt n g 1 2 3 5 * scalarAt n g 2 0 3 5 *
        scalarAt p g 0 1 4 5 * scalarAt p g 1 2 4 5 * scalarAt p g 2 0 4 5 := by
  unfold scalarAt
  have hu : ∀ x y z : I, Unique (Fin (Module.finrank k ((scalarModel p n).H x y z))) :=
    fun _ _ _ => (finCongr (Module.finrank_self k)).unique
  rw [simplicialInvariant_eq_ite,
    if_pos ⟨isSingularManifold_joinSphere, isOrientation_joinSphere⟩]
  unfold Model.contraction
  rw [finsum_unique, finprod_ordTetrahedron_joinSphere]
  have h0 : (joinTet 0).toFun ∈ joinSphereOrientation := (joinTet_toFun_mem 0).2 (by decide)
  have h1 : (joinTet 1).toFun ∈ joinSphereOrientation := (joinTet_toFun_mem 1).2 (by decide)
  have h2 : (joinTet 2).toFun ∈ joinSphereOrientation := (joinTet_toFun_mem 2).2 (by decide)
  have h3 : (joinTet 3).toFun ∉ joinSphereOrientation :=
    fun h => absurd ((joinTet_toFun_mem 3).1 h) (by decide)
  have h4 : (joinTet 4).toFun ∉ joinSphereOrientation :=
    fun h => absurd ((joinTet_toFun_mem 4).1 h) (by decide)
  have h5 : (joinTet 5).toFun ∉ joinSphereOrientation :=
    fun h => absurd ((joinTet_toFun_mem 5).1 h) (by decide)
  have h6 : (joinTet 6).toFun ∈ joinSphereOrientation := (joinTet_toFun_mem 6).2 (by decide)
  have h7 : (joinTet 7).toFun ∈ joinSphereOrientation := (joinTet_toFun_mem 7).2 (by decide)
  have h8 : (joinTet 8).toFun ∈ joinSphereOrientation := (joinTet_toFun_mem 8).2 (by decide)
  unfold Model.tetrahedronWeight
  rw [if_pos h0, if_pos h1, if_pos h2, if_neg h3, if_neg h4, if_neg h5, if_pos h6, if_pos h7,
    if_pos h8]
  congr 1
  · congr 1
    · congr 1
      · congr 1
        · congr 1
          · congr 1
            · congr 1
              · congr 1
                · exact repr_tensorProduct_smul_id_of_subsingleton _ _ _ _ _ _ _
                · exact repr_tensorProduct_smul_id_of_subsingleton _ _ _ _ _ _ _
              · exact repr_tensorProduct_smul_id_of_subsingleton _ _ _ _ _ _ _
            · exact repr_tensorProduct_smul_id_of_subsingleton _ _ _ _ _ _ _
          · exact repr_tensorProduct_smul_id_of_subsingleton _ _ _ _ _ _ _
        · exact repr_tensorProduct_smul_id_of_subsingleton _ _ _ _ _ _ _
      · exact repr_tensorProduct_smul_id_of_subsingleton _ _ _ _ _ _ _
    · exact repr_tensorProduct_smul_id_of_subsingleton _ _ _ _ _ _ _
  · exact repr_tensorProduct_smul_id_of_subsingleton _ _ _ _ _ _ _

/-! ### Vanishing -/

/-- If the state space of one labelled triangle of a complex is zero, there is no state, and the
contraction of the partition functions vanishes, in every family of bases and on every complex:
the sum over the states stands outside the product over the tetrahedra. -/
theorem contraction_eq_zero_of_subsingleton {k : Type u} [Field k] {I : Type v}
    (M : Model.{u, v, w} k I) {V : Type*} [LT V] [DecidableEq V]
    (K : PreAbstractSimplicialComplex V) [K.IsOrdered]
    (P : Set (Fin 4 → V)) (ℓ : K.OrdEdge → I) {ι : I → I → I → Type*}
    (b : ∀ x y z : I, Module.Basis (ι x y z) k (M.H x y z)) (t : K.OrdTriangle)
    (h : Subsingleton (M.H (ℓ t.edge0) (ℓ t.edge1) (ℓ t.edge2))) :
    M.contraction b K P ℓ = 0 := by
  have h0 : IsEmpty (∀ t : K.OrdTriangle, ι (ℓ t.edge0) (ℓ t.edge1) (ℓ t.edge2)) :=
    ⟨fun s => (b _ _ _).ne_zero (s t) (Subsingleton.elim _ _)⟩
  unfold Model.contraction
  exact finsum_of_isEmpty _

/-- If the state space of one labelled triangle of a complex is zero, there is no state, and the
simplicial invariant vanishes. -/
theorem simplicialInvariant_eq_zero_of_subsingleton {k : Type u} [Field k] {I : Type v}
    (M : Model.{u, v, w} k I) {V : Type*} [LT V] [DecidableEq V]
    (K : PreAbstractSimplicialComplex V) [K.IsOrdered]
    (P : Set (Fin 4 → V)) (ℓ : K.OrdEdge → I) (t : K.OrdTriangle)
    (h : Subsingleton (M.H (ℓ t.edge0) (ℓ t.edge1) (ℓ t.edge2))) :
    simplicialInvariant M K P ℓ = 0 := by
  rw [simplicialInvariant_eq_ite]
  split_ifs
  · exact contraction_eq_zero_of_subsingleton M K P ℓ _ t h
  · rfl

/-! ### The default -/

/-- The default outside the domain: if the set `P` of orderings is not an orientation of the
complex, the simplicial invariant is `0` by convention. -/
theorem simplicialInvariant_of_not_isOrientation {k : Type u} [Field k] {I : Type v}
    (M : Model.{u, v, w} k I) {V : Type*} [LT V] [DecidableEq V]
    {K : PreAbstractSimplicialComplex V} {P : Set (Fin 4 → V)} (ℓ : K.OrdEdge → I)
    (h : ¬ K.IsOrientation P) :
    simplicialInvariant M K P ℓ = 0 :=
  dif_neg fun hh => h hh.2.2

/-- The default outside the domain: on a complex that is not a singular manifold the simplicial
invariant is `0` by convention. -/
theorem simplicialInvariant_of_not_isSingularManifold {k : Type u} [Field k] {I : Type v}
    (M : Model.{u, v, w} k I) {V : Type*} [LT V] [DecidableEq V]
    {K : PreAbstractSimplicialComplex V} (P : Set (Fin 4 → V)) (ℓ : K.OrdEdge → I)
    (h : ¬ K.IsSingularManifold) :
    simplicialInvariant M K P ℓ = 0 :=
  dif_neg fun hh => h hh.2.1

/-- The default outside the domain: if the relation `<` is not a strict total order on every
simplex of the complex, so that the complex is no simplicial complex, the simplicial invariant
is `0` by convention. -/
theorem simplicialInvariant_of_not_isVertexOrder {k : Type u} [Field k] {I : Type v}
    (M : Model.{u, v, w} k I) {V : Type*} [LT V] [DecidableEq V]
    {K : PreAbstractSimplicialComplex V} (P : Set (Fin 4 → V)) (ℓ : K.OrdEdge → I)
    (h : ¬ K.IsVertexOrder (· < ·)) :
    simplicialInvariant M K P ℓ = 0 :=
  dif_neg fun hh => h hh.1

/-- The boundary of the 4-simplex on the vertices `0, …, 4` of the six vertices with
`0 < 1 < 2 < 0` is an oriented 3-sphere, but the relation is cyclic on its triangle `{0, 1, 2}`
and orders no tetrahedron through it: the simplicial invariant of every model is `0` by
convention, whereas on the join, whose simplices the same relation orders, the model of rank
one with `p = n = 1` has the value `1`. -/
theorem simplicialInvariant_cyclicSimplexBoundary {k : Type u} [Field k] {I : Type v}
    (M : Model.{u, v, w} k I) (ℓ : cyclicSimplexBoundary.OrdEdge → I) :
    cyclicSimplexBoundary.IsSingularManifold ∧
      cyclicSimplexBoundary.IsOrientation cyclicSimplexBoundaryOrientation ∧
      simplicialInvariant M cyclicSimplexBoundary cyclicSimplexBoundaryOrientation ℓ = 0 :=
  ⟨isSingularManifold_cyclicSimplexBoundary, isOrientation_cyclicSimplexBoundary,
    simplicialInvariant_of_not_isVertexOrder M _ ℓ not_isVertexOrder_cyclicSimplexBoundary⟩

/-- The empty set of orderings is not an orientation of the boundary of the 4-simplex, which has
tetrahedra: there the simplicial invariant of every model is `0` by convention. -/
theorem simplicialInvariant_sphere_empty {k : Type u} [Field k] {I : Type v}
    (M : Model.{u, v, w} k I) (ℓ : (skeleton (Fin 5) 3).OrdEdge → I) :
    simplicialInvariant M (skeleton (Fin 5) 3) ∅ ℓ = 0 :=
  simplicialInvariant_of_not_isOrientation M ℓ fun h =>
    absurd (((isOrientation_empty_iff (K := skeleton (Fin 5) 3)).1 h).2 {0, 1, 2, 3}
      ⟨Finset.insert_nonempty _ _, by decide⟩) (by decide)

/-- A single tetrahedron is not a closed manifold, each of its triangles lying in one tetrahedron
only: its simplicial invariant is `0` by convention, for every set of orderings, whereas the
contraction of its partition function depends on the bases (see below). -/
theorem simplicialInvariant_tetrahedron {k : Type u} [Field k] {I : Type v}
    (M : Model.{u, v, w} k I) (P : Set (Fin 4 → Fin 4)) (ℓ : (skeleton (Fin 4) 3).OrdEdge → I) :
    simplicialInvariant M (skeleton (Fin 4) 3) P ℓ = 0 :=
  simplicialInvariant_of_not_isSingularManifold M P ℓ
    (not_isSingularManifold_skeleton_of_card_eq_four (by simp))

/-! ### Inputs and outputs -/

open Classical in
/-- In an oriented singular manifold whose simplices are ordered, every ordered triangle is an
input of exactly one ordered tetrahedron, as its face `∂₁` or `∂₃` if the tetrahedron is positive
and as `∂₀` or `∂₂` if it is negative, and an output of exactly one, with the faces exchanged:
each triangle lies in two tetrahedra, once with each sign.  So the state space of every triangle
occurs once among the arguments and once among the values of the partition functions, whose
contraction is therefore a trace. -/
theorem existsUnique_input_and_existsUnique_output {V : Type*} [LT V] [DecidableEq V]
    {K : PreAbstractSimplicialComplex V} [K.IsOrdered] {P : Set (Fin 4 → V)}
    (hK : K.IsSingularManifold) (hP : K.IsOrientation P) (t : K.OrdTriangle) :
    (∃! σ : K.OrdTetrahedron,
        if σ.toFun ∈ P then t = σ.face1 ∨ t = σ.face3 else t = σ.face0 ∨ t = σ.face2) ∧
      ∃! σ : K.OrdTetrahedron,
        if σ.toFun ∈ P then t = σ.face0 ∨ t = σ.face2 else t = σ.face1 ∨ t = σ.face3 :=
  ⟨existsUnique_vectorSlot hK hP t, existsUnique_covectorSlot hK hP t⟩

/-! ### The bases -/

/-- **Basis independence.**  On an oriented singular manifold whose simplices are ordered, by a
total order of the vertices or by any relation that orders every simplex, the contraction of
the partition functions of a model is the same in every family of bases of the state spaces: it
is the simplicial invariant. -/
theorem contraction_eq_simplicialInvariant {k : Type u} [Field k] {I : Type v}
    (M : Model.{u, v, w} k I) {V : Type*} [LT V] [DecidableEq V]
    {K : PreAbstractSimplicialComplex V} [K.IsOrdered]
    {P : Set (Fin 4 → V)} (hK : K.IsSingularManifold) (hP : K.IsOrientation P)
    (ℓ : K.OrdEdge → I) {ι : I → I → I → Type*}
    (b : ∀ x y z : I, Module.Basis (ι x y z) k (M.H x y z)) :
    M.contraction b K P ℓ = simplicialInvariant M K P ℓ := by
  rw [simplicialInvariant_eq_ite, if_pos ⟨hK, hP⟩]
  exact finsum_finprod_repr_eq hK hP M.pos M.neg ℓ b fun x y z => Module.finBasis k (M.H x y z)

/-- On a single positively ordered tetrahedron `(0123)`, which is not a closed manifold, the
contraction depends on the bases.  For the model of rank one, with the basis vector `u a b c` in
the state space of the triangle whose edges `(12)`, `(02)`, `(01)` carry the labels `a, b, c`, it
is the scalar `p` of the six labels, times the basis vectors of the faces `(023)` and `(012)`,
the arguments of the partition function, divided by those of the faces `(123)` and `(013)`, in
which its value is expanded. -/
theorem contraction_scalarModel_tetrahedron_pos {k : Type u} [Field k] {I : Type v}
    (p n : I → I → I → I → I → I → k) (u : I → I → I → kˣ) (g : Fin 4 → Fin 4 → I)
    (P : Set (Fin 4 → Fin 4)) (hP : ![0, 1, 2, 3] ∈ P) :
    (scalarModel p n).contraction (fun x y z => unitBasis (u x y z)) (skeleton (Fin 4) 3) P
        (fun e => g e.1.1 e.1.2) =
      scalarAt p g 0 1 2 3 *
        (u (g 2 3) (g 0 3) (g 0 2) * u (g 1 2) (g 0 2) (g 0 1)) /
        (u (g 2 3) (g 1 3) (g 1 2) * u (g 1 3) (g 0 3) (g 0 1)) := by
  unfold scalarAt Model.contraction
  rw [finsum_unique, finprod_ordTetrahedron_simplex]
  unfold Model.tetrahedronWeight
  rw [if_pos (show simplexTetrahedron.toFun ∈ P from hP)]
  refine (repr_unitBasis_tensorProduct_smul_id _ _ _ _ _ _ _ _ _).trans ?_
  rw [Units.val_inv_eq_inv_val, Units.val_inv_eq_inv_val, ← mul_inv, ← div_eq_mul_inv,
    ← mul_div_assoc]
  rfl

/-- On a single negatively ordered tetrahedron `(0123)` the partition function goes the other
way: the contraction for the model of rank one is the scalar `n` of the six labels, times the
basis vectors of the faces `(123)` and `(013)`, divided by those of the faces `(023)` and
`(012)`. -/
theorem contraction_scalarModel_tetrahedron_neg {k : Type u} [Field k] {I : Type v}
    (p n : I → I → I → I → I → I → k) (u : I → I → I → kˣ) (g : Fin 4 → Fin 4 → I)
    (P : Set (Fin 4 → Fin 4)) (hP : ![0, 1, 2, 3] ∉ P) :
    (scalarModel p n).contraction (fun x y z => unitBasis (u x y z)) (skeleton (Fin 4) 3) P
        (fun e => g e.1.1 e.1.2) =
      scalarAt n g 0 1 2 3 *
        (u (g 2 3) (g 1 3) (g 1 2) * u (g 1 3) (g 0 3) (g 0 1)) /
        (u (g 2 3) (g 0 3) (g 0 2) * u (g 1 2) (g 0 2) (g 0 1)) := by
  unfold scalarAt Model.contraction
  rw [finsum_unique, finprod_ordTetrahedron_simplex]
  unfold Model.tetrahedronWeight
  rw [if_neg (show simplexTetrahedron.toFun ∉ P from hP)]
  refine (repr_unitBasis_tensorProduct_smul_id _ _ _ _ _ _ _ _ _).trans ?_
  rw [Units.val_inv_eq_inv_val, Units.val_inv_eq_inv_val, ← mul_inv, ← div_eq_mul_inv,
    ← mul_div_assoc]
  rfl

/-! ### The trace -/

open Classical in
/-- The endomorphism `Φ` of the tensor product of the state spaces of all triangles is the tensor
product of the partition functions of all tetrahedra: between a pure tensor of vectors `x t` and
one of linear forms `φ t` its coefficient is the product of those of the partition functions. A
positive tetrahedron `(0123)` has the vectors of its faces `(023)` and `(012)` and the forms of
`(123)` and `(013)`, and a negative one has the forms and vectors exchanged. -/
def IsTensorOfPartitionFunctions {k : Type u} [Field k] {I : Type v} (M : Model.{u, v, w} k I)
    {V : Type*} [LT V] [DecidableEq V] {K : PreAbstractSimplicialComplex V} [K.IsOrdered]
    [Finite K.OrdTriangle] (P : Set (Fin 4 → V)) (ℓ : K.OrdEdge → I)
    (Φ : Module.End k (⨂[k] t : K.OrdTriangle, M.H (ℓ t.edge0) (ℓ t.edge1) (ℓ t.edge2))) : Prop :=
  ∀ (x : ∀ t : K.OrdTriangle, M.H (ℓ t.edge0) (ℓ t.edge1) (ℓ t.edge2))
    (φ : ∀ t : K.OrdTriangle, Module.Dual k (M.H (ℓ t.edge0) (ℓ t.edge1) (ℓ t.edge2))),
    PiTensorProduct.dualDistrib (⨂ₜ[k] t, φ t) (Φ (⨂ₜ[k] t, x t)) =
      ∏ᶠ σ : K.OrdTetrahedron,
        if σ.toFun ∈ P then
          TensorProduct.dualDistrib k _ _ (φ σ.face0 ⊗ₜ[k] φ σ.face2)
            (M.pos (ℓ σ.face3.edge2) (ℓ σ.face3.edge1) (ℓ σ.face3.edge0)
              (ℓ σ.face0.edge0) (ℓ σ.face0.edge1) (ℓ σ.face1.edge1)
              (x σ.face1 ⊗ₜ[k] x σ.face3))
        else
          TensorProduct.dualDistrib k _ _ (φ σ.face1 ⊗ₜ[k] φ σ.face3)
            (M.neg (ℓ σ.face3.edge2) (ℓ σ.face3.edge1) (ℓ σ.face3.edge0)
              (ℓ σ.face0.edge0) (ℓ σ.face0.edge1) (ℓ σ.face1.edge1)
              (x σ.face0 ⊗ₜ[k] x σ.face2))

/-- **The simplicial invariant is a trace.**  On an oriented singular manifold with labelled edges,
whose simplices are ordered, exactly one endomorphism of the tensor product of the state spaces of
all triangles is the tensor product of the partition functions of all tetrahedra, and its trace is
the simplicial invariant. -/
theorem existsUnique_tensor_and_trace_eq {k : Type u} [Field k] {I : Type v}
    (M : Model.{u, v, w} k I) {V : Type*} [LT V] [DecidableEq V]
    {K : PreAbstractSimplicialComplex V} [K.IsOrdered] [Finite K.OrdTriangle]
    {P : Set (Fin 4 → V)} (hK : K.IsSingularManifold) (hP : K.IsOrientation P)
    (ℓ : K.OrdEdge → I) :
    (∃! Φ, IsTensorOfPartitionFunctions M P ℓ Φ) ∧ ∀ Φ, IsTensorOfPartitionFunctions M P ℓ Φ →
      LinearMap.trace k _ Φ = simplicialInvariant M K P ℓ := by
  obtain ⟨Φ, hΦ, ht⟩ :=
    ComplementaryLemmas.StateSum.exists_trace_eq_simplicialInvariant M hK hP ℓ
  have _ : Fintype K.OrdTriangle := Fintype.ofFinite _
  have huniq (Ψ) (hΨ : IsTensorOfPartitionFunctions M P ℓ Ψ) : Ψ = Φ := by
    refine PiTensorProduct.ext (MultilinearMap.ext fun x => ?_)
    apply TensorNetwork.tensorEvalEquiv.injective
    refine PiTensorProduct.ext (MultilinearMap.ext fun φ => ?_)
    simp only [LinearMap.compMultilinearMap_apply, TensorNetwork.tensorEvalEquiv_apply_tprod]
    exact (hΨ x φ).trans (hΦ x φ).symm
  exact ⟨⟨Φ, hΦ, huniq⟩, fun Ψ hΨ => huniq Ψ hΨ ▸ ht⟩

/-! ### Models of higher rank and with several labels -/

/-- A model with state spaces of dimension two on a closed manifold: for the model of the
projector onto the first axis exactly one of the states contributes, the one that selects the
first basis vector on every triangle, and the simplicial invariant of every oriented singular
manifold is `1`. -/
theorem simplicialInvariant_projectorModel {k : Type u} [Field k] {I : Type v} {V : Type*}
    [LT V] [DecidableEq V] {K : PreAbstractSimplicialComplex V} [K.IsOrdered]
    {P : Set (Fin 4 → V)}
    (hK : K.IsSingularManifold) (hP : K.IsOrientation P) (ℓ : K.OrdEdge → I) :
    simplicialInvariant (projectorModel k I) K P ℓ = 1 := by
  classical
  rw [← contraction_eq_simplicialInvariant (projectorModel k I) hK hP ℓ
    (fun _ _ _ => Pi.basisFun k (Fin 2))]
  have : Finite K.OrdTetrahedron := finite_ordTetrahedron hK.1
  have hw : ∀ (s : K.OrdTriangle → Fin 2) (σ : K.OrdTetrahedron),
      (projectorModel k I).tetrahedronWeight (fun _ _ _ => Pi.basisFun k (Fin 2)) P ℓ s σ =
        if s σ.face0 = 0 ∧ s σ.face1 = 0 ∧ s σ.face2 = 0 ∧ s σ.face3 = 0 then 1 else 0 := by
    intro s σ
    unfold Model.tetrahedronWeight
    split_ifs with h1 h2 h3
    · exact (repr_basisFun_tensorProduct_map_axisProjector k _ _ _ _).trans
        (if_pos ⟨h2.2.1, h2.2.2.2, h2.1, h2.2.2.1⟩)
    · refine (repr_basisFun_tensorProduct_map_axisProjector k _ _ _ _).trans (if_neg fun h => ?_)
      exact h2 ⟨h.2.2.1, h.1, h.2.2.2, h.2.1⟩
    · exact (repr_basisFun_tensorProduct_map_axisProjector k _ _ _ _).trans
        (if_pos ⟨h3.1, h3.2.2.1, h3.2.1, h3.2.2.2⟩)
    · refine (repr_basisFun_tensorProduct_map_axisProjector k _ _ _ _).trans (if_neg fun h => ?_)
      exact h3 ⟨h.1, h.2.2.1, h.2.1, h.2.2.2⟩
  have hprod : ∀ s : K.OrdTriangle → Fin 2,
      ∏ᶠ σ : K.OrdTetrahedron,
        (projectorModel k I).tetrahedronWeight (fun _ _ _ => Pi.basisFun k (Fin 2)) P ℓ s σ =
          if s = 0 then 1 else 0 := by
    intro s
    by_cases hs : s = 0
    · rw [if_pos hs]
      refine finprod_eq_one_of_forall_eq_one fun σ => ?_
      rw [hw, hs]
      exact if_pos ⟨rfl, rfl, rfl, rfl⟩
    · rw [if_neg hs]
      obtain ⟨t, ht⟩ := Function.ne_iff.1 hs
      obtain ⟨σ, hσ, -⟩ := existsUnique_vectorSlot hK hP t
      refine finprod_eq_zero _ σ ?_ (Set.toFinite _)
      rw [hw]
      refine if_neg fun h => ht ?_
      unfold TensorNetwork.IsVectorSlot at hσ
      split_ifs at hσ
      · rcases hσ with rfl | rfl
        · exact h.2.1
        · exact h.2.2.2
      · rcases hσ with rfl | rfl
        · exact h.1
        · exact h.2.2.1
  unfold Model.contraction
  simp only [hprod]
  rw [finsum_eq_single _ (0 : K.OrdTriangle → Fin 2) fun s hs => if_neg hs]
  exact if_pos rfl

/-- The model of the projector on the join of the boundaries of two triangles with its cyclic
orders of the simplices: the simplicial invariant is `1`, as on every oriented singular manifold
whose simplices are ordered. -/
theorem simplicialInvariant_projectorModel_joinSphere {k : Type u} [Field k] {I : Type v}
    (ℓ : joinSphere.OrdEdge → I) :
    simplicialInvariant (projectorModel k I) joinSphere joinSphereOrientation ℓ = 1 :=
  simplicialInvariant_projectorModel isSingularManifold_joinSphere isOrientation_joinSphere ℓ

/-- The simplicial invariant as a trace.  When all partition functions are the identity of
`k^r ⊗ k^r`, the composite of the partition functions of all tetrahedra is the operator on the
tensor product of the state spaces of all triangles that permutes the factors, sending for
every tetrahedron the factor of the face `∂₁` to that of `∂₀` and the factor of `∂₃` to that of
`∂₂`.  The trace of a permutation operator is the number of basis tensors that it fixes: the
simplicial invariant of an oriented singular manifold is the number of states that agree on the
faces `∂₀`, `∂₁` and on the faces `∂₂`, `∂₃` of every tetrahedron. -/
theorem simplicialInvariant_identityModel {k : Type u} [Field k] {I : Type v} {V : Type*}
    [LT V] [DecidableEq V] {K : PreAbstractSimplicialComplex V} [K.IsOrdered]
    {P : Set (Fin 4 → V)}
    (hK : K.IsSingularManifold) (hP : K.IsOrientation P) (ℓ : K.OrdEdge → I) (r : ℕ) :
    simplicialInvariant (identityModel k I r) K P ℓ =
      (Nat.card {s : K.OrdTriangle → Fin r //
        ∀ σ : K.OrdTetrahedron, s σ.face1 = s σ.face0 ∧ s σ.face3 = s σ.face2} : k) := by
  classical
  rw [← contraction_eq_simplicialInvariant (identityModel k I r) hK hP ℓ
    (fun _ _ _ => Pi.basisFun k (Fin r))]
  have : Finite K.OrdTriangle := finite_ordTriangle hK.1
  have : Finite K.OrdTetrahedron := finite_ordTetrahedron hK.1
  have hw : ∀ (s : K.OrdTriangle → Fin r) (σ : K.OrdTetrahedron),
      (identityModel k I r).tetrahedronWeight (fun _ _ _ => Pi.basisFun k (Fin r)) P ℓ s σ =
        if s σ.face1 = s σ.face0 ∧ s σ.face3 = s σ.face2 then 1 else 0 := by
    intro s σ
    unfold Model.tetrahedronWeight
    by_cases hσ : σ.toFun ∈ P
    · rw [if_pos hσ]
      exact repr_basisFun_tensorProduct_tmul k _ _ _ _
    · rw [if_neg hσ]
      exact (repr_basisFun_tensorProduct_tmul k _ _ _ _).trans
        (if_congr (and_congr eq_comm eq_comm) rfl rfl)
  unfold Model.contraction
  simp only [hw, finprod_ite_one_zero]
  exact finsum_ite_one_zero k _

/-- On the boundary of the 4-simplex the permutation of the ten triangles has three cycles, so
the simplicial invariant of the model of the identity of `k^r ⊗ k^r` is `r ^ 3`: the sum over the
states is not a product over the tetrahedra. -/
theorem simplicialInvariant_identityModel_sphere {k : Type u} [Field k] {I : Type v}
    (ℓ : (skeleton (Fin 5) 3).OrdEdge → I) (r : ℕ) :
    simplicialInvariant (identityModel k I r) (skeleton (Fin 5) 3) (simplexBoundaryOrientation 4)
      ℓ = (r : k) ^ 3 := by
  rw [simplicialInvariant_identityModel (isSingularManifold_skeleton (by simp))
    isOrientation_skeleton,
    Nat.card_congr (Equiv.subtypeEquivRight fun s => forall_face_eq_iff_sphere s),
    natCard_forall_eq_rep sphereTriangleClass sphereTriangleRep sphereTriangleClass_rep,
    Nat.card_fin, Nat.card_fin, Nat.cast_pow]

/-- The model of flat labellings on a closed manifold: if the labelling is flat, that is, the
labels of every ordered triangle `(xyz)` satisfy `ℓ (xz) = ℓ (yz) + ℓ (xy)`, every state space
is a line and the simplicial invariant of an oriented singular manifold is `1`. -/
theorem simplicialInvariant_flatModel_of_flat {k : Type u} [Field k] {G : Type v} [Add G]
    [DecidableEq G] {V : Type*} [LT V] [DecidableEq V] {K : PreAbstractSimplicialComplex V}
    [K.IsOrdered] {P : Set (Fin 4 → V)} (hK : K.IsSingularManifold) (hP : K.IsOrientation P)
    (ℓ : K.OrdEdge → G) (h : ∀ t : K.OrdTriangle, ℓ t.edge1 = ℓ t.edge0 + ℓ t.edge2) :
    simplicialInvariant (flatModel k G) K P ℓ = 1 := by
  rw [← contraction_eq_simplicialInvariant (flatModel k G) hK hP ℓ
    (fun a b c => Pi.basisFun k (Fin (if b = a + c then 1 else 0)))]
  have hu : ∀ t : K.OrdTriangle,
      Unique (Fin (if ℓ t.edge1 = ℓ t.edge0 + ℓ t.edge2 then 1 else 0)) := fun t => by
    rw [if_pos (h t)]
    infer_instance
  unfold Model.contraction
  rw [finsum_unique]
  refine finprod_eq_one_of_forall_eq_one fun σ => ?_
  unfold Model.tetrahedronWeight
  split_ifs
  · exact repr_basisFun_tensorProduct_onesMap k _ _ _ _ _ _ _ _
  · exact repr_basisFun_tensorProduct_onesMap k _ _ _ _ _ _ _ _

/-- The model of flat labellings vanishes on every labelling that is not flat: a triangle
`(xyz)` with `ℓ (xz) ≠ ℓ (yz) + ℓ (xy)` has the zero state space. -/
theorem simplicialInvariant_flatModel_of_not_flat {k : Type u} [Field k] {G : Type v} [Add G]
    [DecidableEq G] {V : Type*} [LT V] [DecidableEq V] (K : PreAbstractSimplicialComplex V)
    [K.IsOrdered] (P : Set (Fin 4 → V)) (ℓ : K.OrdEdge → G) (t : K.OrdTriangle)
    (h : ℓ t.edge1 ≠ ℓ t.edge0 + ℓ t.edge2) :
    simplicialInvariant (flatModel k G) K P ℓ = 0 := by
  refine simplicialInvariant_eq_zero_of_subsingleton (flatModel k G) K P ℓ t ?_
  change Subsingleton (Fin (if ℓ t.edge1 = ℓ t.edge0 + ℓ t.edge2 then 1 else 0) → k)
  rw [if_neg h]
  infer_instance

end StateSum.ModelSanity
