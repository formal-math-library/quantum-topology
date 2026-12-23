/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.StateSum.TraceInvariant
import Canon.StateSum.Model.Sanity
import Canon.Lemmas.StateSum.TraceForm
import Canon.Lemmas.StateSum.RankOneModel

/-!
# Tests for the simplicial invariant as a trace

The simplicial invariant `StateSum.Model.traceInvariant` is tested as follows.

* The endomorphism: the matrix coefficients of `StateSum.Model.partitionEnd` between pure
  tensors are the products over the tetrahedra of the matrix coefficients of the partition
  functions, so that it is the tensor product of all partition functions with the factors put
  back in their places.
* The link: the trace is the sum over states, in every family of bases of the state spaces, and
  it is the simplicial invariant `StateSum.simplicialInvariant`.
* Values on the boundary of the 4-simplex, a triangulated 3-sphere, with the orientation that
  it has as the boundary of the positively oriented simplex: the model of rank one
  (`StateSum.rankOneModel`) gives the
  product of the five scalars of the tetrahedra, the two partition functions alternating, and
  with the opposite orientation the two exchange their roles; the model of the identity of
  `k^r ⊗ k^r` gives `r ^ 3`; the model of flat labellings with the edges labelled by the
  coboundary `c v + c w` of a colouring `c` of the vertices by `ℤ/2` gives `1`, and `0` when
  all edges are labelled `1`.
* The model of the projector gives `1` on every oriented singular manifold.
* A finite set of points, oriented by the empty set of orderings, gives `1`: there `V(M)` is
  the empty tensor product.
* The default `0`: for a set of orderings that is no orientation, for a single tetrahedron, and
  for the boundary of a tetrahedron, which is a closed surface without tetrahedra.
-/

namespace StateSum.TraceInvariantSanity

open PreAbstractSimplicialComplex TensorNetwork ModelSanity
open scoped TensorProduct

universe u v w

section General

variable {k : Type u} [Field k] {I : Type v} (M : Model.{u, v, w} k I) {V : Type*}
  [LinearOrder V] {K : PreAbstractSimplicialComplex V} {P : Set (Fin 4 → V)}

open Classical in
/-- **The endomorphism.**  On an oriented singular manifold, which has finitely many triangles,
the matrix coefficient of the endomorphism of `V(M)` between a pure tensor of vectors `x t` and
a pure tensor of linear forms `φ t` is the product over the tetrahedra of the matrix
coefficients of their partition functions: a positively ordered tetrahedron takes the vectors
of its faces `∂₁`, `∂₃` and the forms of its faces `∂₀`, `∂₂`, a negatively ordered one the
vectors of `∂₀`, `∂₂` and the forms of `∂₁`, `∂₃`. -/
theorem dualDistrib_partitionEnd_tprod [Finite K.OrdTriangle] (hK : K.IsSingularManifold)
    (hP : K.IsOrientation P) (ℓ : K.OrdEdge → I)
    (x : ∀ t : K.OrdTriangle, M.H (ℓ t.edge0) (ℓ t.edge1) (ℓ t.edge2))
    (φ : ∀ t : K.OrdTriangle, Module.Dual k (M.H (ℓ t.edge0) (ℓ t.edge1) (ℓ t.edge2))) :
    PiTensorProduct.dualDistrib (⨂ₜ[k] t, φ t) (M.partitionEnd hK hP ℓ (⨂ₜ[k] t, x t)) =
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
              (x σ.face0 ⊗ₜ[k] x σ.face2)) := by
  have : Finite K.OrdTetrahedron := finite_ordTetrahedron hK.1
  let _ : Fintype K.OrdTriangle := Fintype.ofFinite _
  let _ : Fintype K.OrdTetrahedron := Fintype.ofFinite _
  unfold Model.partitionEnd
  rw [dualDistrib_formEnd_tprod, finprod_eq_prod_of_fintype]
  refine Finset.prod_congr rfl fun σ _ => ?_
  unfold weight
  split_ifs <;> rfl

/-- **The trace is the sum over states.**  On an oriented singular manifold the trace of the
endomorphism of `V(M)` is the contraction of the partition functions in any family of bases of
the state spaces: the sum over all states of the product over the tetrahedra of the matrix
coefficients. -/
theorem traceInvariant_eq_contraction (hK : K.IsSingularManifold) (hP : K.IsOrientation P)
    (ℓ : K.OrdEdge → I) {ι : I → I → I → Type*}
    (b : ∀ x y z : I, Module.Basis (ι x y z) k (M.H x y z)) :
    M.traceInvariant K P ℓ = M.contraction b K P ℓ := by
  classical
  have : Finite K.OrdTriangle := finite_ordTriangle hK.1
  have : Finite K.OrdTetrahedron := finite_ordTetrahedron hK.1
  let _ : Fintype K.OrdTriangle := Fintype.ofFinite _
  let _ : Fintype K.OrdTetrahedron := Fintype.ofFinite _
  rw [Model.traceInvariant, dif_pos ⟨hK, hP⟩]
  unfold Model.partitionEnd
  exact trace_formEnd_prodWeight_coeffForm _ M.pos M.neg ℓ _ _ b

/-- **The link.**  The trace is the simplicial invariant `StateSum.simplicialInvariant` of the
model, for every complex, every set of orderings and every labelling. -/
theorem traceInvariant_eq_simplicialInvariant (K : PreAbstractSimplicialComplex V)
    (P : Set (Fin 4 → V)) (ℓ : K.OrdEdge → I) :
    M.traceInvariant K P ℓ = simplicialInvariant M K P ℓ := by
  by_cases h : K.IsSingularManifold ∧ K.IsOrientation P
  · rw [traceInvariant_eq_contraction M h.1 h.2 ℓ (fun x y z => Module.finBasis k (M.H x y z)),
      simplicialInvariant_eq_ite, if_pos h]
  · rw [Model.traceInvariant, dif_neg h, simplicialInvariant_eq_ite, if_neg h]

/-- The default outside the domain: if the set `P` of orderings is not an orientation of the
complex, the value is `0` by convention. -/
theorem traceInvariant_of_not_isOrientation (ℓ : K.OrdEdge → I) (h : ¬ K.IsOrientation P) :
    M.traceInvariant K P ℓ = 0 :=
  dif_neg fun hh => h hh.2

/-- The default outside the domain: on a complex that is not a singular manifold the value is
`0` by convention. -/
theorem traceInvariant_of_not_isSingularManifold (P : Set (Fin 4 → V)) (ℓ : K.OrdEdge → I)
    (h : ¬ K.IsSingularManifold) : M.traceInvariant K P ℓ = 0 :=
  dif_neg fun hh => h hh.1

/-- If the state space of one labelled triangle is zero, so is `V(M)`, and the trace
vanishes. -/
theorem traceInvariant_eq_zero_of_subsingleton (K : PreAbstractSimplicialComplex V)
    (P : Set (Fin 4 → V)) (ℓ : K.OrdEdge → I) (t : K.OrdTriangle)
    (h : Subsingleton (M.H (ℓ t.edge0) (ℓ t.edge1) (ℓ t.edge2))) :
    M.traceInvariant K P ℓ = 0 :=
  (traceInvariant_eq_simplicialInvariant M K P ℓ).trans
    (simplicialInvariant_eq_zero_of_subsingleton M K P ℓ t h)

end General

section Values

variable {k : Type u} [Field k] {I : Type v}

/-- The model of rank one on the boundary of the 4-simplex, with the label `g x y` on the edge
`x < y`: the trace is the product over the five tetrahedra of the scalars of the labels of their
edges `(01), (02), (12), (23), (13), (03)`, the scalar being `p` for the tetrahedra `(1234)`,
`(0134)`, `(0123)` opposite to an even vertex, which are the positively ordered ones, and `n`
for `(0234)`, `(0124)`. -/
theorem traceInvariant_rankOneModel_sphere (p n : I → I → I → I → I → I → k)
    (g : Fin 5 → Fin 5 → I) :
    (rankOneModel p n).traceInvariant (skeleton (Fin 5) 3) (simplexBoundaryOrientation 4)
        (fun e => g e.1.1 e.1.2) =
      p (g 1 2) (g 1 3) (g 2 3) (g 3 4) (g 2 4) (g 1 4) *
        n (g 0 2) (g 0 3) (g 2 3) (g 3 4) (g 2 4) (g 0 4) *
        p (g 0 1) (g 0 3) (g 1 3) (g 3 4) (g 1 4) (g 0 4) *
        n (g 0 1) (g 0 2) (g 1 2) (g 2 4) (g 1 4) (g 0 4) *
        p (g 0 1) (g 0 2) (g 1 2) (g 2 3) (g 1 3) (g 0 3) :=
  (traceInvariant_eq_simplicialInvariant _ _ _ _).trans
    (simplicialInvariant_rankOneModel_sphere p n g)

/-- With the opposite orientation of the boundary of the 4-simplex the two partition functions
exchange their roles. -/
theorem traceInvariant_rankOneModel_sphere_opposite (p n : I → I → I → I → I → I → k)
    (g : Fin 5 → Fin 5 → I) :
    (rankOneModel p n).traceInvariant (skeleton (Fin 5) 3)
        {v | Function.Injective v ∧ v ∉ simplexBoundaryOrientation 4} (fun e => g e.1.1 e.1.2) =
      n (g 1 2) (g 1 3) (g 2 3) (g 3 4) (g 2 4) (g 1 4) *
        p (g 0 2) (g 0 3) (g 2 3) (g 3 4) (g 2 4) (g 0 4) *
        n (g 0 1) (g 0 3) (g 1 3) (g 3 4) (g 1 4) (g 0 4) *
        p (g 0 1) (g 0 2) (g 1 2) (g 2 4) (g 1 4) (g 0 4) *
        n (g 0 1) (g 0 2) (g 1 2) (g 2 3) (g 1 3) (g 0 3) :=
  (traceInvariant_eq_simplicialInvariant _ _ _ _).trans
    (simplicialInvariant_rankOneModel_sphere_opposite p n g)

/-- The invariant depends on the orientation: for the model of rank one over `ℚ` whose partition
functions are the multiplications by `2` and by `3`, the boundary of the 4-simplex has the
invariant `2 ^ 3 * 3 ^ 2 = 72`, and `3 ^ 3 * 2 ^ 2 = 108` with the opposite orientation. -/
theorem traceInvariant_rankOneModel_sphere_two_three :
    (rankOneModel (k := ℚ) (I := Unit) (fun _ _ _ _ _ _ => 2)
        (fun _ _ _ _ _ _ => 3)).traceInvariant (skeleton (Fin 5) 3)
        (simplexBoundaryOrientation 4) (fun _ => ()) = 72 ∧
      (rankOneModel (k := ℚ) (I := Unit) (fun _ _ _ _ _ _ => 2)
        (fun _ _ _ _ _ _ => 3)).traceInvariant (skeleton (Fin 5) 3)
        {v | Function.Injective v ∧ v ∉ simplexBoundaryOrientation 4} (fun _ => ()) = 108 := by
  constructor
  · rw [traceInvariant_rankOneModel_sphere _ _ (fun _ _ => ())]
    norm_num
  · rw [traceInvariant_rankOneModel_sphere_opposite _ _ (fun _ _ => ())]
    norm_num

/-- When all partition functions are the identity of `k^r ⊗ k^r`, the endomorphism of `V(M)`
permutes the factors of the tensor product, and on the boundary of the 4-simplex the permutation
of the ten triangles has three cycles: the trace is `r ^ 3`. -/
theorem traceInvariant_identityModel_sphere (ℓ : (skeleton (Fin 5) 3).OrdEdge → I) (r : ℕ) :
    (identityModel k I r).traceInvariant (skeleton (Fin 5) 3) (simplexBoundaryOrientation 4) ℓ =
      (r : k) ^ 3 :=
  (traceInvariant_eq_simplicialInvariant _ _ _ _).trans
    (simplicialInvariant_identityModel_sphere ℓ r)

/-- For the model whose partition functions all are the tensor square of a projector of rank
one, the endomorphism of `V(M)` has rank one and trace `1`, on every oriented singular
manifold. -/
theorem traceInvariant_projectorModel {V : Type*} [LinearOrder V]
    {K : PreAbstractSimplicialComplex V} {P : Set (Fin 4 → V)} (hK : K.IsSingularManifold)
    (hP : K.IsOrientation P) (ℓ : K.OrdEdge → I) :
    (projectorModel k I).traceInvariant K P ℓ = 1 :=
  (traceInvariant_eq_simplicialInvariant _ _ _ _).trans
    (simplicialInvariant_projectorModel hK hP ℓ)

/-- The boundary of the 4-simplex with its edges labelled by the coboundary `c v + c w` of a
colouring `c` of the vertices by `ℤ/2`: the labelling is flat, every state space of the model of
flat labellings is a line, and the trace is `1`. -/
theorem traceInvariant_flatModel_coboundary_sphere (c : Fin 5 → ZMod 2) :
    (flatModel k (ZMod 2)).traceInvariant (skeleton (Fin 5) 3) (simplexBoundaryOrientation 4)
      (fun e => c e.1.1 + c e.1.2) = 1 := by
  refine (traceInvariant_eq_simplicialInvariant _ _ _ _).trans
    (simplicialInvariant_flatModel_of_flat (isSingularManifold_skeleton (by simp))
      isOrientation_skeleton _ fun t => ?_)
  have h2 : ∀ a : ZMod 2, a + a = 0 := by decide
  change c t.1.1 + c t.1.2.2 = c t.1.2.1 + c t.1.2.2 + (c t.1.1 + c t.1.2.1)
  calc c t.1.1 + c t.1.2.2 = c t.1.1 + c t.1.2.2 + 0 := (add_zero _).symm
    _ = c t.1.1 + c t.1.2.2 + (c t.1.2.1 + c t.1.2.1) := by rw [h2]
    _ = c t.1.2.1 + c t.1.2.2 + (c t.1.1 + c t.1.2.1) := by ring

/-- The boundary of the 4-simplex with all edges labelled `1` in `ℤ/2`: the labelling is not
flat, the state spaces of the model of flat labellings are zero, and the trace is `0`. -/
theorem traceInvariant_flatModel_one_sphere :
    (flatModel k (ZMod 2)).traceInvariant (skeleton (Fin 5) 3) (simplexBoundaryOrientation 4)
      (fun _ => 1) = 0 := by
  refine (traceInvariant_eq_simplicialInvariant _ _ _ _).trans
    (simplicialInvariant_flatModel_of_not_flat _ _ _
      ⟨((0 : Fin 5), (1 : Fin 5), (2 : Fin 5)), by decide, by decide,
        ⟨Finset.insert_nonempty _ _, by decide⟩⟩ (by decide))

/-- A single tetrahedron is not a closed manifold: the value is `0` by convention. -/
theorem traceInvariant_tetrahedron (M : Model.{u, v, w} k I) (P : Set (Fin 4 → Fin 4))
    (ℓ : (skeleton (Fin 4) 3).OrdEdge → I) :
    M.traceInvariant (skeleton (Fin 4) 3) P ℓ = 0 :=
  traceInvariant_of_not_isSingularManifold M P ℓ
    (not_isSingularManifold_skeleton_of_card_eq_four (by simp))

/-- The boundary of a tetrahedron is a closed surface with four triangles and no tetrahedron,
not a 3-manifold: for every set of orderings and every labelling of its edges, such as a
coboundary `c v + c w` with values in `ℤ/2`, the value is `0` by convention. -/
theorem traceInvariant_boundary_tetrahedron (M : Model.{u, v, w} k I) (P : Set (Fin 4 → Fin 4))
    (ℓ : (skeleton (Fin 4) 2).OrdEdge → I) :
    M.traceInvariant (skeleton (Fin 4) 2) P ℓ = 0 :=
  traceInvariant_of_not_isSingularManifold M P ℓ
    (not_isSingularManifold_of_card_le_three ⟨{0, 1}, ⟨Finset.insert_nonempty _ _, by decide⟩,
      by decide⟩ fun s hs => hs.2)

/-- A finite set of points is a singular manifold without triangles and tetrahedra, oriented by
the empty set of orderings: `V(M)` is the ground field, the empty tensor product, the
endomorphism is the identity, and the trace is `1`. -/
theorem traceInvariant_points (M : Model.{u, v, w} k I) (V : Type*) [LinearOrder V] [Finite V]
    (ℓ : (skeleton V 0).OrdEdge → I) : M.traceInvariant (skeleton V 0) ∅ ℓ = 1 := by
  have h3 : ∀ s ∈ (skeleton V 0).faces, s.card ≠ 3 := fun s hs h => by
    have := hs.2
    omega
  have h4 : ∀ s ∈ (skeleton V 0).faces, s.card ≠ 4 := fun s hs h => by
    have := hs.2
    omega
  have := isEmpty_ordTriangle h3
  have := isEmpty_ordTetrahedron h4
  rw [traceInvariant_eq_contraction M isSingularManifold_skeleton_zero
    (isOrientation_empty_iff.2 ⟨isSingularManifold_skeleton_zero.1,
      fun s hs => hs.2.trans_lt (by omega)⟩) ℓ (fun x y z => Module.finBasis k (M.H x y z))]
  unfold Model.contraction
  rw [finsum_unique]
  exact finprod_of_isEmpty _

/-- The empty set of orderings is not an orientation of the boundary of the 4-simplex, which has
tetrahedra: the value is `0` by convention. -/
theorem traceInvariant_sphere_empty (M : Model.{u, v, w} k I)
    (ℓ : (skeleton (Fin 5) 3).OrdEdge → I) :
    M.traceInvariant (skeleton (Fin 5) 3) ∅ ℓ = 0 :=
  (traceInvariant_eq_simplicialInvariant _ _ _ _).trans (simplicialInvariant_sphere_empty M ℓ)

end Values

end StateSum.TraceInvariantSanity
