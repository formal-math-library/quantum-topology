import Canon.Published.StateSum.LocalWeights
import Canon.StateSum.Model
import Canon.Lemmas.StateSum.ModelBasis
import Canon.Lemmas.StateSum.SimplicialInvariant

/-!
# Tests for the state sum of a complex with local weights

* A state sum model of Barrett and Westbury gives weights, the matrix coefficients of its partition
  functions; the state sum with these weights is the weighted sum of the simplicial invariants of
  the labelled complex (`stateSum_model`).
* For a finite group `G`, with labels in `G` and a triangle having a state exactly when the labels
  of its edges fit together, the state sum of the 3-sphere is `1 / |G|` (`stateSum_flat_sphere`), the
  value of the invariant of Dijkgraaf and Witten.
* If the weights single out one state, the state sum is the weight of that state
  (`stateSum_single`); on one tetrahedron this shows which labels and states the weight of a
  tetrahedron receives in which place (`stateSum_tetrahedron`).
* On a graph the state sum is a product over vertices and edges (`stateSum_graph`), and constant
  weights count simplices, labels and states (`stateSum_const`, `stateSum_tetrahedron_const`).
-/

namespace Published.StateSum.Sanity

open PreAbstractSimplicialComplex
open scoped TensorProduct

universe u v w

section Single

variable {R : Type u} [CommSemiring R] {I : Type v} {V : Type*} [LT V] [DecidableEq V]
  {K : PreAbstractSimplicialComplex V} [K.IsOrdered]

/-- If the edge weights single out one labelling `g` and the triangle weights one choice `h` of
states, the state sum is the product of the weights of the vertices and of the tetrahedra in that
state. -/
theorem stateSum_single {T : Type w} (hK : K.faces.Finite) [DecidableEq I] [DecidableEq T]
    (ν : V → R) (g : K.OrdEdge → I) (h : K.OrdTriangle → T)
    (W : K.OrdTetrahedron → TetrahedronWeight R (fun _ _ _ : I => T)) :
    stateSum (S := fun _ _ _ => T) K ν (fun e a => if a = g e then 1 else 0)
        (fun t _ _ _ s => if s = h t then 1 else 0) W =
      (∏ᶠ v ∈ K.vertices, ν v) * ∏ᶠ σ : K.OrdTetrahedron,
        W σ (g σ.face3.edge2) (g σ.face3.edge1) (g σ.face1.edge1) (g σ.face3.edge0)
          (g σ.face0.edge1) (g σ.face0.edge0) (h σ.face0) (h σ.face1) (h σ.face2) (h σ.face3) := by
  have := finite_ordTriangle hK
  have := finite_ordEdge hK
  unfold stateSum
  rw [finsum_eq_single _ g, finsum_eq_single _ h]
  · simp
  · intro s hs
    obtain ⟨t, ht⟩ := Function.ne_iff.1 hs
    rw [finprod_eq_zero (fun t => if s t = h t then (1 : R) else 0) t (if_neg ht)
      (Set.toFinite _), zero_mul]
  · intro ℓ hℓ
    obtain ⟨e, he⟩ := Function.ne_iff.1 hℓ
    rw [finprod_eq_zero (fun e => if ℓ e = g e then (1 : R) else 0) e (if_neg he)
      (Set.toFinite _), zero_mul]

/-- On a graph the state sum is the product of the weights of the vertices and, for every edge, of
the sum of its weights over all labels. -/
theorem stateSum_graph [Finite I] {S : I → I → I → Type w} (hK : K.faces.Finite)
    (h : ∀ s ∈ K.faces, s.card ≤ 2) (ν : V → R) (μ : K.OrdEdge → I → R)
    (θ : K.OrdTriangle → ∀ a b c : I, S a b c → R) (W : K.OrdTetrahedron → TetrahedronWeight R S) :
    stateSum K ν μ θ W = (∏ᶠ v ∈ K.vertices, ν v) * ∏ᶠ e, ∑ᶠ a, μ e a := by
  classical
  have := finite_ordEdge hK
  have := Fintype.ofFinite K.OrdEdge
  have := Fintype.ofFinite I
  have : IsEmpty K.OrdTriangle := isEmpty_ordTriangle fun s hs => ((h s hs).trans_lt (by simp)).ne
  have : IsEmpty K.OrdTetrahedron :=
    isEmpty_ordTetrahedron fun s hs => ((h s hs).trans_lt (by simp)).ne
  unfold stateSum
  simp only [finsum_unique, finprod_of_isEmpty, mul_one, finprod_eq_prod_of_fintype,
    finsum_eq_sum_of_fintype]
  rw [Finset.prod_univ_sum, Fintype.piFinset_univ]

/-- With constant weights the state sum counts the simplices: every edge contributes the number of
labels, every triangle the number of states. -/
theorem stateSum_const {T : Type w} [Finite I] [Finite T] (hK : K.faces.Finite) (a b c d : R) :
    stateSum (S := fun _ _ _ : I => T) K (fun _ => a) (fun _ _ => b) (fun _ _ _ _ _ => c)
        (fun _ _ _ _ _ _ _ _ _ _ _ => d) =
      a ^ K.vertices.ncard * (Nat.card I * b) ^ Nat.card K.OrdEdge *
        (Nat.card T * c) ^ Nat.card K.OrdTriangle * d ^ Nat.card K.OrdTetrahedron := by
  classical
  have := finite_ordEdge hK
  have := finite_ordTriangle hK
  have := finite_ordTetrahedron hK
  have := Fintype.ofFinite K.OrdEdge
  have := Fintype.ofFinite K.OrdTriangle
  have := Fintype.ofFinite K.OrdTetrahedron
  have := Fintype.ofFinite I
  have := Fintype.ofFinite T
  have hv : K.vertices.Finite :=
    (hK.preimage Finset.singleton_injective.injOn : {v | {v} ∈ K.faces}.Finite)
  unfold stateSum
  rw [finprod_mem_eq_finite_toFinset_prod _ hv, Finset.prod_const, Set.ncard_eq_toFinset_card _ hv]
  simp only [finprod_eq_prod_of_fintype, finsum_eq_sum_of_fintype, Finset.prod_const,
    Finset.sum_const, Finset.card_univ, Fintype.card_fun, Nat.card_eq_fintype_card, nsmul_eq_mul,
    mul_pow, Nat.cast_pow]
  ring

end Single

/-- On the tetrahedron with vertices `0, 1, 2, 3`, let the edge `(ij)` carry the label `10 i + j` and
the triangle `(ijk)` the state `100 i + 10 j + k`.  The weight of the tetrahedron is evaluated at the
labels of `(01)`, `(02)`, `(03)`, `(12)`, `(13)`, `(23)` and the states of `(123)`, `(023)`, `(013)`,
`(012)`. -/
theorem stateSum_tetrahedron (f : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℤ) :
    stateSum (S := fun _ _ _ : ℕ => ℕ) (skeleton (Fin 4) 3) (fun v => (v : ℤ) + 1)
      (fun e a => if a = 10 * (e.1.1 : ℕ) + e.1.2 then 1 else 0)
      (fun t _ _ _ s => if s = 100 * (t.1.1 : ℕ) + 10 * t.1.2.1 + t.1.2.2 then 1 else 0)
      (fun _ => f) = 24 * f 1 2 3 12 13 23 123 23 13 12 := by
  have hv : (skeleton (Fin 4) 3).vertices = Set.univ := by
    ext v
    simp [vertices, mem_faces_skeleton]
  refine (stateSum_single (K := skeleton (Fin 4) 3) (Set.toFinite _) _
    (fun e => 10 * (e.1.1 : ℕ) + e.1.2) (fun t => 100 * (t.1.1 : ℕ) + 10 * t.1.2.1 + t.1.2.2)
    _).trans ?_
  rw [finprod_ordTetrahedron_simplex, hv, finprod_mem_univ, finprod_eq_prod_of_fintype]
  rfl

/-- The tetrahedron has four vertices, six edges, four triangles and one tetrahedron. -/
theorem stateSum_tetrahedron_const :
    stateSum (S := fun _ _ _ : Fin 2 => Fin 3) (skeleton (Fin 4) 3) (fun _ => (2 : ℤ)) (fun _ _ => 3)
      (fun _ _ _ _ _ => 5) (fun _ _ _ _ _ _ _ _ _ _ _ => 7) = 2 ^ 4 * 6 ^ 6 * 15 ^ 4 * 7 := by
  have hv : (skeleton (Fin 4) 3).vertices = Set.univ := by
    ext v
    simp [vertices, mem_faces_skeleton]
  have h1 : Nat.card (skeleton (Fin 4) 3).OrdEdge = 6 := by
    unfold OrdEdge
    simp only [mem_faces_skeleton]
    rw [Nat.card_eq_fintype_card]
    decide
  have h2 : Nat.card (skeleton (Fin 4) 3).OrdTriangle = 4 := by
    unfold OrdTriangle
    simp only [mem_faces_skeleton]
    rw [Nat.card_eq_fintype_card]
    decide
  have h3 : Nat.card (skeleton (Fin 4) 3).OrdTetrahedron = 1 :=
    Nat.card_eq_one_iff_exists.2 ⟨simplexTetrahedron, eq_simplexTetrahedron⟩
  rw [stateSum_const (Set.toFinite _), hv, Set.ncard_univ, h1, h2, h3]
  simp

section Flat

variable {G : Type u} [Group G]

/-- The labellings of the edges of the boundary of the 4-simplex by elements of a group for which the
label of `(xz)` is the product of those of `(xy)` and `(yz)` are given by the labels of the four
edges at the vertex `0`. -/
def flatEquiv : {ℓ : (skeleton (Fin 5) 3).OrdEdge → G //
    ∀ t : (skeleton (Fin 5) 3).OrdTriangle, ℓ t.edge1 = ℓ t.edge2 * ℓ t.edge0} ≃ (Fin 4 → G) where
  toFun ℓ i := ℓ.1 ⟨(0, i.succ), Fin.succ_pos i, Finset.insert_nonempty _ _,
    Finset.card_le_two.trans (by norm_num)⟩
  invFun g := ⟨fun e => ((Fin.cons 1 g : Fin 5 → G) e.1.1)⁻¹ * (Fin.cons 1 g : Fin 5 → G) e.1.2,
    fun t => by simp [OrdTriangle.edge0, OrdTriangle.edge1, OrdTriangle.edge2, mul_assoc]⟩
  left_inv ℓ := by
    ext ⟨⟨x, y⟩, hxy, he⟩
    dsimp only
    induction x using Fin.cases with
    | zero =>
      induction y using Fin.cases with
      | zero => exact absurd hxy (lt_irrefl _)
      | succ y => simp
    | succ x =>
      induction y using Fin.cases with
      | zero => exact absurd hxy (Fin.not_lt_zero _)
      | succ y =>
        have := ℓ.2 ⟨(0, x.succ, y.succ), Fin.succ_pos x, hxy, Finset.insert_nonempty _ _,
          Finset.card_le_three.trans (by norm_num)⟩
        simp only [Fin.cons_succ]
        exact inv_mul_eq_iff_eq_mul.2 this
  right_inv g := by
    ext i
    simp

/-- For a finite group `G` let a triangle `(xyz)` have one state if the label of `(xz)` is the
product of those of `(xy)` and `(yz)`, and none otherwise.  With the weight `1 / |G|` of every vertex
and all other weights `1`, the state sum of the boundary of the 4-simplex is `1 / |G|`. -/
theorem stateSum_flat_sphere [Finite G] :
    stateSum (S := fun a b c : G => PLift (b = c * a)) (skeleton (Fin 5) 3)
      (fun _ => (Nat.card G : ℚ)⁻¹) (fun _ _ => 1) (fun _ _ _ _ _ => 1)
      (fun _ _ _ _ _ _ _ _ _ _ _ => 1) = (Nat.card G : ℚ)⁻¹ := by
  classical
  have hfin : Finite (skeleton (Fin 5) 3).OrdEdge := finite_ordEdge (Set.toFinite _)
  have hs : ∀ ℓ : (skeleton (Fin 5) 3).OrdEdge → G,
      ∑ᶠ _ : ∀ t : (skeleton (Fin 5) 3).OrdTriangle, PLift (ℓ t.edge1 = ℓ t.edge2 * ℓ t.edge0),
        (1 : ℚ) = if ∀ t : (skeleton (Fin 5) 3).OrdTriangle, ℓ t.edge1 = ℓ t.edge2 * ℓ t.edge0
          then 1 else 0 := by
    intro ℓ
    split_ifs with h
    · have : Unique (∀ t : (skeleton (Fin 5) 3).OrdTriangle,
        PLift (ℓ t.edge1 = ℓ t.edge2 * ℓ t.edge0)) :=
        ⟨⟨fun t => ⟨h t⟩⟩, fun _ => funext fun _ => Subsingleton.elim _ _⟩
      exact finsum_unique _
    · have : IsEmpty (∀ t : (skeleton (Fin 5) 3).OrdTriangle,
        PLift (ℓ t.edge1 = ℓ t.edge2 * ℓ t.edge0)) := ⟨fun s => h fun t => (s t).down⟩
      exact finsum_of_isEmpty _
  have hv : (skeleton (Fin 5) 3).vertices = Set.univ := by
    ext v
    simp [vertices, mem_faces_skeleton]
  unfold stateSum
  simp only [finprod_one, one_mul, hs]
  rw [_root_.StateSum.finsum_ite_one_zero, Nat.card_congr flatEquiv, Nat.card_fun, hv,
    finprod_mem_univ, finprod_eq_prod_of_fintype]
  have hG : (Nat.card G : ℚ) ≠ 0 := by exact_mod_cast Nat.card_pos.ne'
  simp
  field_simp

end Flat

section Model

variable {k : Type u} [Field k] {I : Type v} (M : _root_.StateSum.Model.{u, v, w} k I)
  {ι : I → I → I → Type*} (b : ∀ x y z : I, Module.Basis (ι x y z) k (M.H x y z))

/-- The matrix coefficients of the partition functions of the positively oriented tetrahedron. -/
noncomputable def posCoeff : TetrahedronWeight k ι :=
  fun e01 e02 e03 e12 e13 e23 s123 s023 s013 s012 =>
    ((b _ _ _).tensorProduct (b _ _ _)).repr
      (M.pos e01 e02 e12 e23 e13 e03 (b _ _ _ s023 ⊗ₜ[k] b _ _ _ s012)) (s123, s013)

/-- The matrix coefficients of the partition functions of the negatively oriented tetrahedron. -/
noncomputable def negCoeff : TetrahedronWeight k ι :=
  fun e01 e02 e03 e12 e13 e23 s123 s023 s013 s012 =>
    ((b _ _ _).tensorProduct (b _ _ _)).repr
      (M.neg e01 e02 e12 e23 e13 e03 (b _ _ _ s123 ⊗ₜ[k] b _ _ _ s013)) (s023, s012)

open Classical in
/-- For a state sum model and bases of its state spaces, let the states of a triangle be the members
of the basis of its state space, and let the weight of a tetrahedron be the matrix coefficient of its
partition function.  On an oriented singular manifold `K` with `v` vertices the state sum is then
`cᵛ ∑_ℓ Z(K, ℓ) ∏_e μ(ℓ(e))`, the form in which Barrett and Westbury define their invariant. -/
theorem stateSum_model {V : Type*} [LT V] [DecidableEq V] {K : PreAbstractSimplicialComplex V}
    [K.IsOrdered] {P : Set (Fin 4 → V)} (hK : K.IsSingularManifold) (hP : K.IsOrientation P)
    (c : k) (μ : I → k) :
    stateSum K (fun _ => c) (fun _ => μ) (fun _ _ _ _ _ => 1)
        (fun σ => if σ.toFun ∈ P then posCoeff M b else negCoeff M b) =
      c ^ K.vertices.ncard *
        ∑ᶠ ℓ : K.OrdEdge → I, _root_.StateSum.simplicialInvariant M K P ℓ * ∏ᶠ e, μ (ℓ e) := by
  unfold stateSum
  congr 1
  · have hv : K.vertices.Finite :=
      (hK.1.preimage Finset.singleton_injective.injOn : {v | {v} ∈ K.faces}.Finite)
    rw [finprod_mem_eq_finite_toFinset_prod _ hv, Finset.prod_const,
      Set.ncard_eq_toFinset_card _ hv]
  · refine finsum_congr fun ℓ => ?_
    rw [mul_comm, _root_.StateSum.simplicialInvariant_eq_ite, if_pos ⟨hK, hP⟩]
    congr 1
    refine Eq.trans ?_ (_root_.StateSum.finsum_finprod_repr_eq hK hP M.pos M.neg ℓ b
      (fun x y z => Module.finBasis k (M.H x y z)))
    refine finsum_congr fun s => ?_
    rw [finprod_one, one_mul]
    refine finprod_congr fun σ => ?_
    by_cases h : σ.toFun ∈ P
    · refine (congrArg (fun W : TetrahedronWeight k ι => W _ _ _ _ _ _ (s σ.face0) (s σ.face1)
        (s σ.face2) (s σ.face3)) (if_pos h)).trans ?_
      exact (if_pos h).symm
    · refine (congrArg (fun W : TetrahedronWeight k ι => W _ _ _ _ _ _ (s σ.face0) (s σ.face1)
        (s σ.face2) (s σ.face3)) (if_neg h)).trans ?_
      exact (if_neg h).symm

end Model

end Published.StateSum.Sanity
