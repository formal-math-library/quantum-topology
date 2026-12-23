import Canon.Published3.Triangulation.CoveringBoundary
import Canon.Lemmas.Triangulation.TwistedCoveringRank
import Canon.Lemmas.Triangulation.TwistedFace

/-!
# Tests of the boundary matrices of a covering

* the boundary of a lifted simplex, face by face: only the face opposite the least vertex is moved,
  by the class of the loop along the first edge;
* the matrices of consecutive degrees have the product zero, for every group;
* a representation of the group over a field turns them into the twisted boundary matrices of the
  representation, and a homomorphism of groups into the matrices of the other covering;
* for a commutative group they are the matrices of the cellular chain complex of the covering over
  the group ring, in the bases of lifted simplices;
* for the boundary of a triangle and the covering by a line the matrix and its determinant `1 - t`
  are computed, and the double covering has a boundary operator that is not injective.
-/

namespace Published3

open AbstractSimplicialComplex TriangulationB

variable {X : Type*} [TopologicalSpace X] {x₀ : X} {G : Type*} [Group G]

/-- Property. An entry is an element of the group times the incidence number of two simplices. -/
theorem coveringBoundary_eq_single (T : TriangulationB X) (β : FundamentalGroup X x₀ →* G)
    (γ : ∀ x, Path.Homotopic.Quotient x₀ x) (n : ℕ) (p : T.Simplex n) (q : T.Simplex (n + 1)) :
    coveringBoundary T β γ n p q =
      MonoidAlgebra.single (β (T.edgeLoop γ (q.vertex 0) (p.vertex 0)))
        (∑ i : Fin (n + 2), if q.face i = p then (-1 : ℤ) ^ (i : ℕ) else 0) := by
  change _ = MonoidAlgebra.singleAddHom (β (T.edgeLoop γ (q.vertex 0) (p.vertex 0))) _
  rw [map_sum, coveringBoundary, Matrix.of_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  split_ifs with h
  · rfl
  · rw [map_zero]

/-- Property. The entry vanishes at a simplex that is not a face. -/
theorem coveringBoundary_of_forall_ne (T : TriangulationB X) (β : FundamentalGroup X x₀ →* G)
    (γ : ∀ x, Path.Homotopic.Quotient x₀ x) (n : ℕ) (p : T.Simplex n) (q : T.Simplex (n + 1))
    (h : ∀ i, q.face i ≠ p) : coveringBoundary T β γ n p q = 0 := by
  rw [coveringBoundary, Matrix.of_apply]
  exact Finset.sum_eq_zero fun i _ => if_neg (h i)

/-- The faces of a simplex are different. -/
theorem face_injective {T : TriangulationB X} {n : ℕ} (q : T.Simplex (n + 1)) :
    Function.Injective q.face := by
  intro i j h
  have h1 : q.1.erase (q.vertex i) = q.1.erase (q.vertex j) := congrArg Subtype.val h
  exact q.vertex.injective (Finset.erase_injOn _ (q.vertex_mem i) (q.vertex_mem j) h1)

/-- The incidence number of a simplex and its `i`-th face is `(-1) ^ i`. -/
theorem sum_face {T : TriangulationB X} {n : ℕ} (q : T.Simplex (n + 1)) (j : Fin (n + 2)) :
    (∑ i : Fin (n + 2), if q.face i = q.face j then (-1 : ℤ) ^ (i : ℕ) else 0) =
      (-1) ^ (j : ℕ) := by
  rw [Finset.sum_eq_single j (fun i _ hi => if_neg fun h => hi (face_injective q h))
    (fun h => absurd (Finset.mem_univ j) h), if_pos rfl]

/-- Property. The lift of the face of a simplex opposite its least vertex appears moved by the
class of the loop along the edge from the least vertex to the second one. -/
theorem coveringBoundary_face_zero (T : TriangulationB X) (β : FundamentalGroup X x₀ →* G)
    (γ : ∀ x, Path.Homotopic.Quotient x₀ x) (n : ℕ) (q : T.Simplex (n + 1)) :
    coveringBoundary T β γ n (q.face 0) q =
      MonoidAlgebra.of ℤ G (β (T.edgeLoop γ (q.vertex 0) (q.vertex 1))) := by
  rw [coveringBoundary_eq_single, sum_face, q.vertex_zero_face_zero]
  rfl

/-- Property. The lifts of the other faces of a simplex appear with alternating signs, and are not
moved. -/
theorem coveringBoundary_face_succ (T : TriangulationB X) (β : FundamentalGroup X x₀ →* G)
    (γ : ∀ x, Path.Homotopic.Quotient x₀ x) (n : ℕ) (q : T.Simplex (n + 1)) (m : Fin (n + 1)) :
    coveringBoundary T β γ n (q.face m.succ) q = (-1) ^ ((m : ℕ) + 1) := by
  rw [coveringBoundary_eq_single, sum_face, q.vertex_zero_face_succ, T.edgeLoop_self, map_one,
    Fin.val_succ]
  exact (map_pow (MonoidAlgebra.singleOneRingHom (R := ℤ) (M := G)) (-1) _).trans (by
    rw [map_neg, map_one])

/-- Property. A representation of `G` over a field turns the matrices over the group ring into the
twisted boundary matrices of the representation, block by block. -/
theorem twistedBoundary_eq_lift_coveringBoundary {F : Type*} [Field F] {k : ℕ}
    (T : TriangulationB X) (β : FundamentalGroup X x₀ →* G)
    (γ : ∀ x, Path.Homotopic.Quotient x₀ x) (ρ : G →* Matrix.GeneralLinearGroup (Fin k) F) (n : ℕ)
    (p : T.Simplex n) (q : T.Simplex (n + 1)) (i j : Fin k) :
    T.twistedBoundary (ρ.comp β) γ n (p, i) (q, j) =
      MonoidAlgebra.lift ℤ (Matrix (Fin k) (Fin k) F) G
        ((Units.coeHom (Matrix (Fin k) (Fin k) F)).comp ρ) (coveringBoundary T β γ n p q) i j := by
  by_cases h : ∃ m, q.face m = p
  · obtain ⟨m, rfl⟩ := h
    induction m using Fin.cases with
    | zero =>
      rw [T.twistedBoundary_face_zero, coveringBoundary_face_zero, MonoidAlgebra.lift_of]
      rfl
    | succ m =>
      rw [T.twistedBoundary_face_succ, coveringBoundary_face_succ, map_pow, map_neg, map_one]
      have h1 : (-1 : Matrix (Fin k) (Fin k) F) = Matrix.scalar (Fin k) (-1) := by
        rw [map_neg, map_one]
      rw [h1, ← map_pow, Matrix.scalar_apply, Matrix.diagonal_apply]
  · rw [coveringBoundary_of_forall_ne T β γ n p q fun m hm => h ⟨m, hm⟩, map_zero,
      Matrix.zero_apply]
    refine T.twistedBoundary_apply_of_forall_ne _ _ n _ _ fun v hv hvp => h ?_
    have hv' : v ∈ Set.range (q.1.orderEmbOfFin q.2.2) := by
      rw [Finset.range_orderEmbOfFin]
      exact hv
    obtain ⟨m, rfl⟩ := hv'
    exact ⟨m, Subtype.ext hvp⟩

/-- Property. The boundary of a boundary vanishes, for every group `G`. -/
theorem coveringBoundary_mul_coveringBoundary (T : TriangulationB X)
    (β : FundamentalGroup X x₀ →* G) (γ : ∀ x, Path.Homotopic.Quotient x₀ x) (n : ℕ) :
    coveringBoundary T β γ n * coveringBoundary T β γ (n + 1) = 0 := by
  -- the incidence numbers, from the trivial representation over the rational numbers
  let inc : ∀ {m : ℕ}, T.Simplex m → T.Simplex (m + 1) → ℤ := fun {m} p q =>
    ∑ i : Fin (m + 2), if q.face i = p then (-1 : ℤ) ^ (i : ℕ) else 0
  have hinc : ∀ {m : ℕ} (p : T.Simplex m) (q : T.Simplex (m + 1)),
      T.twistedBoundary (1 : FundamentalGroup X x₀ →* Matrix.GeneralLinearGroup (Fin 1) ℚ) γ m
        (p, 0) (q, 0) = inc p q := by
    intro m p q
    rw [T.twistedBoundary_one, if_pos rfl, Int.cast_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    change (if (q.face i).1 = p.1 then (-1 : ℚ) ^ (i : ℕ) else 0) = _
    by_cases hi : q.face i = p
    · rw [if_pos hi, if_pos (congrArg Subtype.val hi), Int.cast_pow, Int.cast_neg, Int.cast_one]
    · rw [if_neg hi, if_neg fun h => hi (Subtype.ext h), Int.cast_zero]
  ext1 u s
  have h0 : ∑ t : T.Simplex (n + 1), inc u t * inc t s = 0 := by
    have h := congrFun (congrFun (T.twistedBoundary_mul_twistedBoundary
      (1 : FundamentalGroup X x₀ →* Matrix.GeneralLinearGroup (Fin 1) ℚ) γ n) (u, 0)) (s, 0)
    rw [Matrix.mul_apply, Fintype.sum_prod_type] at h
    simp only [Fin.sum_univ_one, hinc, Matrix.zero_apply] at h
    exact_mod_cast h
  have hterm : ∀ t : T.Simplex (n + 1),
      coveringBoundary T β γ n u t * coveringBoundary T β γ (n + 1) t s =
        MonoidAlgebra.singleAddHom (β (T.edgeLoop γ (s.vertex 0) (u.vertex 0)))
          (inc u t * inc t s) := by
    intro t
    by_cases h1 : ∃ i, t.face i = u
    · by_cases h2 : ∃ j, s.face j = t
      · have hts : t.1 ⊆ s.1 := by
          obtain ⟨j, rfl⟩ := h2
          exact Finset.erase_subset _ _
        have hut : u.1 ⊆ t.1 := by
          obtain ⟨i, rfl⟩ := h1
          exact Finset.erase_subset _ _
        rw [coveringBoundary_eq_single, coveringBoundary_eq_single, MonoidAlgebra.single_mul_single,
          ← map_mul, T.edgeLoop_mul γ s.2.1 (s.vertex_mem 0) (hts (t.vertex_mem 0))
            (hts (hut (u.vertex_mem 0)))]
        rfl
      · have h3 : inc t s = 0 := Finset.sum_eq_zero fun j _ => if_neg fun h => h2 ⟨j, h⟩
        rw [coveringBoundary_of_forall_ne T β γ (n + 1) t s fun j h => h2 ⟨j, h⟩, h3, mul_zero,
          mul_zero, map_zero]
    · have h3 : inc u t = 0 := Finset.sum_eq_zero fun j _ => if_neg fun h => h1 ⟨j, h⟩
      rw [coveringBoundary_of_forall_ne T β γ n u t fun j h => h1 ⟨j, h⟩, h3, zero_mul,
        zero_mul, map_zero]
  rw [Matrix.mul_apply, Finset.sum_congr rfl fun t _ => hterm t, ← map_sum, h0, map_zero,
    Matrix.zero_apply]

/-- Property. A homomorphism from `G` to a group `H` carries the matrices of the covering with group
`G` to those of the covering with group `H`. -/
theorem map_coveringBoundary {H : Type*} [Group H] (T : TriangulationB X)
    (β : FundamentalGroup X x₀ →* G) (φ : G →* H) (γ : ∀ x, Path.Homotopic.Quotient x₀ x) (n : ℕ) :
    (coveringBoundary T β γ n).map (MonoidAlgebra.mapDomainRingHom ℤ φ) =
      coveringBoundary T (φ.comp β) γ n := by
  ext1 p q
  rw [Matrix.map_apply, coveringBoundary_eq_single, coveringBoundary_eq_single,
    MonoidAlgebra.mapDomainRingHom_apply, MonoidAlgebra.mapDomain_single]
  rfl

/-- Property. For a commutative group `G` the matrices are those of the chains of the covering.
Let `β` be onto, and the triangulated space a Hausdorff space. There are a regular covering
`p : E → X` with group `G` and path connected total space, a point `e₀` over the base point such
that the lift from `e₀` of every loop `ℓ` ends at `β ℓ • e₀`, and a lift `L n s` to `E` of every
simplex `s`, such that the classes of the lifted simplices form bases of the cellular chain complex
`C_*(E)` of modules over `ℤ[G]`, in which the differentials have the matrices
`coveringBoundary T β γ n`. -/
theorem exists_covering_basisMatrix_eq_coveringBoundary {X : Type} [TopologicalSpace X] [T2Space X]
    (T : TriangulationB X) {x₀ : X} {G : Type} [CommGroup G] (β : FundamentalGroup X x₀ →* G)
    (hβ : Function.Surjective β) (γ : ∀ x, Path.Homotopic.Quotient x₀ x) :
    letI := T.cwComplex
    ∃ (E : Type) (_ : TopologicalSpace E) (_ : MulAction G E) (_ : PathConnectedSpace E)
      (p : E → X) (hp : IsQuotientCoveringMap p G) (e₀ : p ⁻¹' {x₀})
      (L : ∀ n, T.Simplex n → C(stdSimplex ℝ (Fin (n + 1)), E)),
      (∀ ℓ : FundamentalGroup X x₀,
        hp.fundamentalGroupToMulOpposite e₀ ℓ = MulOpposite.op (β ℓ)) ∧
      (∀ n (s : T.Simplex n) (x : stdSimplex ℝ (Fin (n + 1))), p (L n s x) = s.toSingular x) ∧
      haveI := hp.toContinuousConstSMul
      ∀ {N : ℕ → ℕ} (e : ∀ n, T.Simplex n ≃ Fin (N n)),
        ∃ d : ∀ n, Module.Basis (Fin (N n)) (MonoidAlgebra ℤ G)
            ((Topology.CWComplex.coveringCellularChainComplex hp).X n),
          (∀ n (s : T.Simplex n), d n (e n s) =
            Topology.RelCWComplex.equivariantCellClass ℤ (Set.univ : Set X) G
              (fun g _ => hp.map_smul g) n (ballLift (L n s))) ∧
          ∀ n, Torsion.basisMatrix _ d n =
            (coveringBoundary T β γ n).submatrix (e n).symm (e (n + 1)).symm := by
  have h : ∀ n, coveringBoundary T β γ n = T.groupRingBoundary β γ n := by
    intro n
    ext1 p q
    rw [T.groupRingBoundary_apply, coveringBoundary, Matrix.of_apply]
    refine Finset.sum_congr rfl fun i _ => ?_
    split_ifs with hi
    · subst hi
      have hz : (-1 : MonoidAlgebra ℤ G) ^ (i : ℕ) =
          (((-1 : ℤ) ^ (i : ℕ) : ℤ) : MonoidAlgebra ℤ G) := by
        push_cast
        rfl
      rw [hz, ← zsmul_eq_mul, MonoidAlgebra.of_apply, MonoidAlgebra.smul_single, smul_eq_mul,
        mul_one]
    · rfl
  simp_rw [h]
  exact T.exists_covering_lift_basis_basisMatrix_eq β hβ γ

/-- Property. The boundary of a lifted edge: the lift of its greater vertex `b`, moved by the class
of the loop along the edge, minus the lift of its smaller vertex `a`. -/
theorem coveringBoundary_edge (T : TriangulationB X) (β : FundamentalGroup X x₀ →* G)
    (γ : ∀ x, Path.Homotopic.Quotient x₀ x) {a b : Fin T.numVertices} (hab : a < b)
    (q : T.Simplex 1) (hq : q.1 = {a, b}) (p : T.Simplex 0) :
    (p.1 = {b} → coveringBoundary T β γ 0 p q = MonoidAlgebra.of ℤ G (β (T.edgeLoop γ a b))) ∧
      (p.1 = {a} → coveringBoundary T β γ 0 p q = -1) := by
  have h0 : q.vertex 0 = a := Simplex.vertex_zero_of_eq_pair q hab hq
  have h1 : q.vertex 1 = b := by
    have h := q.vertex_mem 1
    rw [hq, Finset.mem_insert, Finset.mem_singleton] at h
    exact h.resolve_left fun h' => absurd (q.vertex.injective (h'.trans h0.symm)) (by decide)
  refine ⟨fun hp => ?_, fun hp => ?_⟩
  · have hf : q.face 0 = p := Subtype.ext (by
      change q.1.erase (q.vertex 0) = p.1
      rw [h0, hq, hp, Finset.erase_insert (by simpa using hab.ne)])
    rw [← hf, coveringBoundary_face_zero, h0, h1]
  · have hf : q.face (Fin.succ 0) = p := Subtype.ext (by
      change q.1.erase (q.vertex 1) = p.1
      rw [h1, hq, hp, Finset.pair_comm, Finset.erase_insert (by simpa using hab.ne')])
    rw [← hf, coveringBoundary_face_succ]
    simp

/-- Value. The boundary of a triangle with the vertices `0`, `1`, `2`, and its covering by a line,
whose group is generated by the loop `t` through `0`, `1`, `2`: for the lifts along the two edges at
the vertex `0`, the boundary matrix from the edges `{1, 2}`, `{0, 2}`, `{0, 1}` to the vertices. -/
theorem coveringBoundary_hollowTriangle (i j : Fin 3) :
    let t : MonoidAlgebra ℤ (Multiplicative ℤ) := MonoidAlgebra.of ℤ _ (Multiplicative.ofAdd 1)
    coveringBoundary hollowTriangle.toTriangulationB hollowTriangleWinding hollowTriangleSection 0
      (hollowTriangleVertexSimplex i) (hollowTriangleEdgeSimplex j) =
      !![0, -1, -1; -1, 0, 1; t, 1, 0] i j := by
  intro t
  have h12 : (hollowTriangleEdgeSimplex 0).1 = {1, 2} := by decide
  have h02 : (hollowTriangleEdgeSimplex 1).1 = {0, 2} := by decide
  have h01 : (hollowTriangleEdgeSimplex 2).1 = {0, 1} := by decide
  have hne : ∀ k : Fin 3, coveringBoundary hollowTriangle.toTriangulationB hollowTriangleWinding
      hollowTriangleSection 0 (hollowTriangleVertexSimplex k) (hollowTriangleEdgeSimplex k) = 0 :=
    fun k => coveringBoundary_of_forall_ne _ _ _ _ _ _ fun i hi => by
      have h : (hollowTriangleVertexSimplex k).1 ⊆ (hollowTriangleEdgeSimplex k).1 :=
        (congrArg Subtype.val hi).symm.subset.trans (Finset.erase_subset _ _)
      exact (by decide : ∀ k : Fin 3,
        ¬ (hollowTriangleVertexSimplex k).1 ⊆ (hollowTriangleEdgeSimplex k).1) k h
  have key := fun {a b : Fin 3} (hab : a < b) q hq p => coveringBoundary_edge
    hollowTriangle.toTriangulationB hollowTriangleWinding hollowTriangleSection (a := a) (b := b)
      hab q hq p
  have hone : ∀ b : Fin 3, MonoidAlgebra.of ℤ (Multiplicative ℤ) (hollowTriangleWinding
      (hollowTriangle.toTriangulationB.edgeLoop hollowTriangleSection 0 b)) = 1 := fun b => by
    rw [edgeLoop_hollowTriangle, hollowTriangleEdgeClass_zero_left, map_one, map_one]
  fin_cases i <;> fin_cases j
  · exact hne 0
  · exact (key (by decide) _ h02 _).2 rfl
  · exact (key (by decide) _ h01 _).2 rfl
  · exact (key (by decide) _ h12 _).2 rfl
  · exact hne 1
  · exact ((key (by decide) _ h01 _).1 rfl).trans (hone 1)
  · refine ((key (by decide) _ h12 _).1 rfl).trans ?_
    rw [edgeLoop_hollowTriangle, hollowTriangleWinding_edgeClass_one_two]
    rfl
  · exact ((key (by decide) _ h02 _).1 rfl).trans (hone 2)
  · exact hne 2

/-- Value. The coefficient of the vertex `0` in the boundary of the edge from `0` to `1` is `-1`. -/
theorem coveringBoundary_hollowTriangle_source :
    coveringBoundary hollowTriangle.toTriangulationB hollowTriangleWinding hollowTriangleSection 0
      (hollowTriangleVertexSimplex 0) (hollowTriangleEdgeSimplex 2) = -1 :=
  coveringBoundary_hollowTriangle 0 2

/-- Value. In the boundary of the edge from `1` to `2` the lift of the vertex `2` appears moved by
the generator `t`, the loop that runs through `0`, `1` and `2` in this order, and not by its
inverse. -/
theorem coveringBoundary_hollowTriangle_target :
    coveringBoundary hollowTriangle.toTriangulationB hollowTriangleWinding hollowTriangleSection 0
      (hollowTriangleVertexSimplex 2) (hollowTriangleEdgeSimplex 0) =
        MonoidAlgebra.of ℤ _ (Multiplicative.ofAdd 1) :=
  coveringBoundary_hollowTriangle 2 0

/-- Example. For the covering of the boundary of a triangle by a line the matrix has the determinant
`1 - t`, which is not `0`: a line has no cycles of dimension `1`. -/
theorem det_coveringBoundary_hollowTriangle :
    let A := (coveringBoundary hollowTriangle.toTriangulationB hollowTriangleWinding
      hollowTriangleSection 0).submatrix hollowTriangleVertexSimplex hollowTriangleEdgeSimplex
    A.det = 1 - MonoidAlgebra.of ℤ _ (Multiplicative.ofAdd 1) ∧ A.det ≠ 0 := by
  intro A
  have hA : A = !![0, -1, -1; -1, 0, 1; MonoidAlgebra.of ℤ _ (Multiplicative.ofAdd 1), 1, 0] := by
    ext1 i j
    exact coveringBoundary_hollowTriangle i j
  have hdet : A.det = 1 - MonoidAlgebra.of ℤ _ (Multiplicative.ofAdd 1) := by
    rw [hA, Matrix.det_fin_three]
    simp
    ring
  refine ⟨hdet, fun h => ?_⟩
  rw [hdet, sub_eq_zero] at h
  have h' := MonoidAlgebra.of_injective ((map_one (MonoidAlgebra.of ℤ (Multiplicative ℤ))).trans h)
  exact absurd h' (by decide)

/-- Non-example. For the trivial covering the determinant is `0`: the boundary of a triangle itself
has a cycle of dimension `1`. -/
theorem det_coveringBoundary_hollowTriangle_one :
    ((coveringBoundary hollowTriangle.toTriangulationB (1 : _ →* Multiplicative ℤ)
      hollowTriangleSection 0).submatrix hollowTriangleVertexSimplex
        hollowTriangleEdgeSimplex).det = 0 := by
  have h := map_coveringBoundary hollowTriangle.toTriangulationB hollowTriangleWinding
    (1 : Multiplicative ℤ →* Multiplicative ℤ) hollowTriangleSection 0
  rw [MonoidHom.one_comp] at h
  rw [← h, Matrix.submatrix_map, ← RingHom.mapMatrix_apply, ← RingHom.map_det,
    det_coveringBoundary_hollowTriangle.1, map_sub, map_one, MonoidAlgebra.of_apply,
    MonoidAlgebra.mapDomainRingHom_apply, MonoidAlgebra.mapDomain_single]
  exact sub_self _

end Published3
