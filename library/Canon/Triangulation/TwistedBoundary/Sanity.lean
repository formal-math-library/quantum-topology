/-
Tests for the vertices, edge loops and twisted boundary matrices of a triangulation.
-/
import Canon.Triangulation.TwistedBoundary
import Canon.Lemmas.Triangulation.TwistedBoundary
import Canon.Lemmas.Triangulation.HollowTriangle
import Canon.Lemmas.Triangulation.HollowTriangleShear
import Canon.Lemmas.Triangulation.TwistedFace
import Canon.Lemmas.Triangulation.TwistedBoundaryDiagonal
import Canon.Lemmas.Triangulation.TwistedBoundarySource
import Canon.Lemmas.Triangulation.TwistedCoveringRank
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.Notation

/-!
# Tests for `TriangulationB.twistedBoundary`, with its vertices and edge loops

Vertices: a vertex is the only point of its `0`-simplex, it lies in a simplex exactly when it is
one of its vertices, different vertices are different points, the vertices of the identity
triangulation of a complex are the basis vectors, and the midpoint of an interval is not a vertex.
The edge between two vertices stays in the simplex that they span and sweeps it out; for two
different vertices it is a simple arc.

Edge loops (the twist of the boundary matrices): trivial on degenerate edges and on the edges of
a tree along which the lifts are chosen, inverted by reversing the edge, multiplicative on the
edges of a simplex.  On the boundary of a triangle, with lifts along the two edges at the vertex
`0`, the third edge closes up to the loop of winding number `1`.

Twisted boundary matrices: the square of the boundary vanishes; an entry vanishes unless the row
simplex is a face of the column simplex; the boundary of an edge from `a` to `b` is `b`, after
the action of the edge loop, minus `a`; for the trivial representation the matrix is the
ordinary simplicial boundary; for the boundary of a triangle and the character with value `t` on
the generator the matrix is computed, with determinant `1 - t`.

In every degree the block at the face of a simplex opposite its least vertex is the image of the
loop class of its first edge, and the block at the face opposite its vertex number `m ≥ 1` is
`(-1) ^ m` times the identity.  When the generator of the fundamental group of the boundary of a
triangle acts by an invertible matrix `U`, the block of the one edge outside the spanning tree is
`U` itself; this is made explicit for a shear, which is neither symmetric nor its own inverse,
and for the regular representation of the quotient of order three.
A triangle with the vertices `a < b < c` has the boundary `ρ(g) [b, c] - [a, c] + [a, b]`, for
the loop class `g` of the edge from `a` to `b`.  For a diagonal representation the matrix is
the block sum of the matrices of the diagonal characters.
Other lifts give matrices that differ by a block diagonal change of basis of each chain space,
with blocks in the image of the representation.
For a representation that factors through a commutative quotient `G` of the fundamental group,
the matrices come from the cellular chains of the covering space with group `G`, in the bases
of lifted simplices: in rank one they are the matrices of the differentials of the chains
tensored with the field, and in any rank their blocks are the images under the representation
of the entries of the matrices of the differentials over the group ring `ℤ[G]`.

In the setting of tensor representations the matrices have entries in the group algebra inside
its field of fractions, the columns belong to the source simplices, and a representation of the
loop group in path order enters through inverses; the circle over `ℤ[t, t⁻¹]` is computed.
-/

namespace TwistedBoundarySanity

open AbstractSimplicialComplex

/-! ### Vertices and edges -/

/-- Property. The vertex `v` lies in the simplex spanned by `v` alone. -/
theorem vertex_mem_simplex {X : Type*} [TopologicalSpace X] (T : TriangulationB X)
    (v : Fin T.numVertices) : T.vertex v ∈ T.simplex {v} :=
  ⟨T.complex.vertex v, by
    change (T.complex.vertex v : Fin T.numVertices → ℝ) ∈ closedFace {v}
    rw [coe_vertex]
    exact single_mem_closedFace (Finset.mem_singleton_self v), rfl⟩

/-- Property. A vertex lies in a simplex exactly when it is one of the vertices spanning it. -/
theorem vertex_mem_simplex_iff {X : Type*} [TopologicalSpace X] (T : TriangulationB X)
    (s : Finset (Fin T.numVertices)) (v : Fin T.numVertices) :
    T.vertex v ∈ T.simplex s ↔ v ∈ s := by
  constructor
  · rintro ⟨x, hx, hxv⟩
    have h1 : x = T.complex.vertex v := T.toHomeomorph.injective hxv
    have h2 : (x : Fin T.numVertices → ℝ) ∈ closedFace s := hx
    rw [h1, coe_vertex] at h2
    exact mem_of_mem_closedFace_of_ne_zero h2 (by simp)
  · intro hv
    refine ⟨T.complex.vertex v, ?_, rfl⟩
    change (T.complex.vertex v : Fin T.numVertices → ℝ) ∈ closedFace s
    rw [coe_vertex]
    exact single_mem_closedFace hv

/-- Value. The simplex spanned by one vertex is that vertex. -/
theorem simplex_singleton {X : Type*} [TopologicalSpace X] (T : TriangulationB X)
    (v : Fin T.numVertices) : T.simplex {v} = {T.vertex v} := by
  ext y
  constructor
  · rintro ⟨x, hx, rfl⟩
    have h2 : (x : Fin T.numVertices → ℝ) ∈ closedFace {v} := hx
    have h3 : x = T.complex.vertex v := by
      apply Subtype.ext
      rw [coe_vertex]
      funext i
      by_cases hi : i = v
      · subst hi
        rw [Pi.single_eq_same, ← h2.1.2]
        exact (Finset.sum_eq_single i (fun j _ hj => h2.2 j (by simpa using hj))
          (fun h => absurd (Finset.mem_univ i) h)).symm
      · rw [Pi.single_eq_of_ne hi]
        exact h2.2 i (by simpa using hi)
    rw [h3]
    rfl
  · rintro rfl
    exact vertex_mem_simplex T v

/-- Property. Different vertices are different points of the space. -/
theorem vertex_injective {X : Type*} [TopologicalSpace X] (T : TriangulationB X) :
    Function.Injective T.vertex := by
  intro v w h
  have h1 : T.complex.vertex v = T.complex.vertex w := T.toHomeomorph.injective h
  have h2 := congrArg (fun x : T.complex.stdRealization => (x : Fin T.numVertices → ℝ) v) h1
  simp only [coe_vertex, Pi.single_eq_same] at h2
  by_contra hvw
  rw [Pi.single_eq_of_ne hvw] at h2
  exact one_ne_zero h2

/-- Example. The vertices of a complex that triangulates its own realisation are the basis
vectors. -/
theorem coe_vertex_toTriangulation {n : ℕ} (K : AbstractSimplicialComplex (Fin n)) (v : Fin n) :
    ((K.toTriangulationB.vertex v : K.stdRealization) : Fin n → ℝ) = Pi.single v 1 :=
  K.coe_vertex v

/-- Non-example. The midpoint of the interval, triangulated by one edge, is not a vertex. -/
theorem vertex_ne_midpoint (v : Fin 2) :
    (((⊤ : AbstractSimplicialComplex (Fin 2)).toTriangulationB.vertex v :
      (⊤ : AbstractSimplicialComplex (Fin 2)).stdRealization) : Fin 2 → ℝ) ≠ fun _ => 1 / 2 := by
  rw [coe_vertex_toTriangulation]
  intro h
  have h1 := congrFun h v
  rw [Pi.single_eq_same] at h1
  norm_num at h1

/-- Property. The edge between two vertices stays in the simplex that they span. -/
theorem edgePath_mem_simplex {X : Type*} [TopologicalSpace X] (T : TriangulationB X)
    {v w : Fin T.numVertices} (h : {v, w} ∈ T.complex.faces) (t : unitInterval) :
    T.edgePath h t ∈ T.simplex {v, w} :=
  ⟨_, T.linePath_vertex_mem_closedFace (T.segment_vertex_mem_realization h)
    (Finset.mem_insert_self v {w}) (Finset.mem_insert_of_mem (Finset.mem_singleton_self w)) t,
    rfl⟩

/-- Property. For two different vertices the edge is a simple arc: no point is passed twice. -/
theorem edgePath_injective {X : Type*} [TopologicalSpace X] (T : TriangulationB X)
    {v w : Fin T.numVertices} (h : {v, w} ∈ T.complex.faces) (hvw : v ≠ w) :
    Function.Injective (T.edgePath h) := by
  intro s t hst
  have h1 : T.complex.linePath (T.complex.vertex v) (T.complex.vertex w)
      (T.segment_vertex_mem_realization h) s =
      T.complex.linePath (T.complex.vertex v) (T.complex.vertex w)
        (T.segment_vertex_mem_realization h) t := T.toHomeomorph.injective hst
  have h2 := congrArg (fun x : T.complex.stdRealization => (x : Fin T.numVertices → ℝ) w) h1
  simp only [linePath_apply, coe_vertex, Pi.add_apply, Pi.smul_apply, Pi.single_eq_same,
    Pi.single_eq_of_ne hvw.symm, smul_eq_mul, mul_zero, mul_one, zero_add] at h2
  exact Subtype.ext h2

/-- Property. The edge from `v` to `w` sweeps out the whole simplex spanned by `v` and `w`. -/
theorem range_edgePath {X : Type*} [TopologicalSpace X] (T : TriangulationB X)
    {v w : Fin T.numVertices} (h : {v, w} ∈ T.complex.faces) :
    Set.range (T.edgePath h) = T.simplex {v, w} := by
  apply Set.Subset.antisymm
  · rintro _ ⟨t, rfl⟩
    exact ⟨_, T.linePath_vertex_mem_closedFace (T.segment_vertex_mem_realization h)
      (Finset.mem_insert_self v {w}) (Finset.mem_insert_of_mem (Finset.mem_singleton_self w)) t,
      rfl⟩
  · rintro _ ⟨x, hx, rfl⟩
    have hx' : (x : Fin T.numVertices → ℝ) ∈ closedFace {v, w} := hx
    have hw0 : 0 ≤ (x : Fin T.numVertices → ℝ) w := hx'.1.1 w
    have hw1 : (x : Fin T.numVertices → ℝ) w ≤ 1 := by
      rw [← hx'.1.2]
      exact Finset.single_le_sum (fun i _ => hx'.1.1 i) (Finset.mem_univ w)
    refine ⟨⟨(x : Fin T.numVertices → ℝ) w, hw0, hw1⟩, ?_⟩
    change T.toHomeomorph _ = T.toHomeomorph x
    congr 1
    apply Subtype.ext
    rw [linePath_apply, coe_vertex, coe_vertex]
    funext i
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    by_cases hiw : i = w
    · subst hiw
      by_cases hiv : i = v
      · subst hiv
        rw [Pi.single_eq_same, mul_one, mul_one, sub_add_cancel, ← hx'.1.2]
        exact Finset.sum_eq_single i (fun j _ hj => hx'.2 j (by simpa using hj))
          (fun hi => absurd (Finset.mem_univ i) hi)
      · simp [Pi.single_eq_of_ne hiv]
    · rw [Pi.single_eq_of_ne hiw, mul_zero, add_zero]
      by_cases hiv : i = v
      · subst hiv
        rw [Pi.single_eq_same, mul_one, ← hx'.1.2]
        have hsum : ∑ j, (x : Fin T.numVertices → ℝ) j =
            (x : Fin T.numVertices → ℝ) i + (x : Fin T.numVertices → ℝ) w := by
          rw [← Finset.sum_subset (Finset.subset_univ {i, w})
            (fun j _ hj => hx'.2 j hj), Finset.sum_pair hiw]
        rw [hsum]
        ring
      · rw [Pi.single_eq_of_ne hiv, mul_zero]
        exact (hx'.2 i (by simp [hiv, hiw])).symm

/-- Example. In a complex that triangulates its own realisation the edge from `v` to `w` is the
straight segment between the two basis vectors, run at constant speed. -/
theorem coe_edgePath_toTriangulation {n : ℕ} (K : AbstractSimplicialComplex (Fin n))
    {v w : Fin n} (h : {v, w} ∈ K.toTriangulationB.complex.faces) (t : unitInterval) :
    ((K.toTriangulationB.edgePath h t : K.stdRealization) : Fin n → ℝ) =
      (1 - (t : ℝ)) • Pi.single v (1 : ℝ) + (t : ℝ) • Pi.single w (1 : ℝ) := by
  rw [← K.coe_vertex v, ← K.coe_vertex w]
  rfl

/-! ### Edge loops -/

/-- Property. The loop class of a degenerate edge is trivial. -/
theorem edgeLoop_self {X : Type*} [TopologicalSpace X] (T : TriangulationB X) {x₀ : X}
    (γ : ∀ x, Path.Homotopic.Quotient x₀ x) (a : Fin T.numVertices) :
    T.edgeLoop γ a a = 1 :=
  T.edgeLoop_self γ a

/-- Property. The cocycle identity: for three vertices of one simplex, the loop class of the
edge from `a` to `b` followed by that of the edge from `b` to `c` is the loop class of the edge
from `a` to `c`. -/
theorem edgeLoop_mul {X : Type*} [TopologicalSpace X] (T : TriangulationB X) {x₀ : X}
    (γ : ∀ x, Path.Homotopic.Quotient x₀ x) {s : Finset (Fin T.numVertices)}
    (hs : s ∈ T.complex.faces) {a b c : Fin T.numVertices} (ha : a ∈ s) (hb : b ∈ s)
    (hc : c ∈ s) : T.edgeLoop γ b c * T.edgeLoop γ a b = T.edgeLoop γ a c :=
  T.edgeLoop_mul γ hs ha hb hc

/-- Property. Reversing an edge inverts its loop class. -/
theorem edgeLoop_inv {X : Type*} [TopologicalSpace X] (T : TriangulationB X) {x₀ : X}
    (γ : ∀ x, Path.Homotopic.Quotient x₀ x) {a b : Fin T.numVertices}
    (hab : {a, b} ∈ T.complex.faces) : (T.edgeLoop γ a b)⁻¹ = T.edgeLoop γ b a :=
  T.edgeLoop_inv γ hab

/-- Property. When the lift of `w` is the lift of `v` continued along the edge from `v` to `w`,
as for the edges of a tree along which the lifts are chosen, the loop class of the edge is
trivial. -/
theorem edgeLoop_eq_one_of_trans {X : Type*} [TopologicalSpace X] (T : TriangulationB X) {x₀ : X}
    (γ : ∀ x, Path.Homotopic.Quotient x₀ x) {v w : Fin T.numVertices}
    (h : {v, w} ∈ T.complex.faces)
    (hγ : γ (T.vertex w) = (γ (T.vertex v)).trans (Path.Homotopic.Quotient.mk (T.edgePath h))) :
    T.edgeLoop γ v w = 1 := by
  rw [T.edgeLoop_of_mem γ h, ← hγ, Path.Homotopic.Quotient.trans_symm]
  rfl

/-- Value. On the boundary of a triangle, with lifts along the two edges at the vertex `0`,
these two edges have trivial loop class, and the edge from `1` to `2` closes up to the loop of
winding number `1`; run backwards it has winding number `-1`. -/
theorem edgeLoop_hollowTriangle :
    hollowTriangle.toTriangulationB.edgeLoop hollowTriangleSection 0 1 = 1 ∧
    hollowTriangle.toTriangulationB.edgeLoop hollowTriangleSection 0 2 = 1 ∧
    hollowTriangleWinding
      (hollowTriangle.toTriangulationB.edgeLoop hollowTriangleSection 1 2) =
        Multiplicative.ofAdd 1 ∧
    hollowTriangleWinding
      (hollowTriangle.toTriangulationB.edgeLoop hollowTriangleSection 2 1) =
        Multiplicative.ofAdd (-1) := by
  simp only [TriangulationB.edgeLoop_hollowTriangle]
  exact ⟨hollowTriangleEdgeClass_zero_left 1, hollowTriangleEdgeClass_zero_left 2,
    hollowTriangleWinding_edgeClass_one_two, hollowTriangleWinding_edgeClass_two_one⟩

/-! ### Twisted boundary matrices -/

/-- Property. The twisted boundary squares to zero. -/
theorem twistedBoundary_mul_twistedBoundary {X : Type*} [TopologicalSpace X]
    (T : TriangulationB X) {x₀ : X} {F : Type*} [Field F] {k : ℕ}
    (ρ : FundamentalGroup X x₀ →* Matrix.GeneralLinearGroup (Fin k) F)
    (γ : ∀ x, Path.Homotopic.Quotient x₀ x) (n : ℕ) :
    T.twistedBoundary ρ γ n * T.twistedBoundary ρ γ (n + 1) = 0 :=
  T.twistedBoundary_mul_twistedBoundary ρ γ n

/-- Property. An entry of the twisted boundary matrix vanishes unless the row simplex is a face
of the column simplex. -/
theorem twistedBoundary_apply_of_not_subset {X : Type*} [TopologicalSpace X]
    (T : TriangulationB X) {x₀ : X} {F : Type*} [Field F] {k : ℕ}
    (ρ : FundamentalGroup X x₀ →* Matrix.GeneralLinearGroup (Fin k) F)
    (γ : ∀ x, Path.Homotopic.Quotient x₀ x) (n : ℕ) (p : T.Simplex n × Fin k)
    (q : T.Simplex (n + 1) × Fin k) (h : ¬ p.1.1 ⊆ q.1.1) : T.twistedBoundary ρ γ n p q = 0 :=
  T.twistedBoundary_apply_of_not_subset ρ γ n p q h

/-- Value. The boundary of an edge from `a` to `b`, at its source: the coefficient vector
arrives at the vertex `a` with the sign `-1`, whatever the representation. -/
theorem twistedBoundary_edge_source {X : Type*} [TopologicalSpace X] (T : TriangulationB X)
    {x₀ : X} {F : Type*} [Field F] {k : ℕ}
    (ρ : FundamentalGroup X x₀ →* Matrix.GeneralLinearGroup (Fin k) F)
    (γ : ∀ x, Path.Homotopic.Quotient x₀ x) {a b : Fin T.numVertices} (hab : a < b)
    (p : T.Simplex 0 × Fin k) (q : T.Simplex 1 × Fin k) (hq : q.1.1 = {a, b})
    (hp : p.1.1 = {a}) : T.twistedBoundary ρ γ 0 p q = if p.2 = q.2 then -1 else 0 :=
  T.twistedBoundary_edge_source ρ γ hab p q hq hp

/-- Value. The boundary of an edge from `a` to `b`, at its target: the coefficient vector
arrives at the vertex `b` after the action of the loop class of the edge. -/
theorem twistedBoundary_edge_target {X : Type*} [TopologicalSpace X] (T : TriangulationB X)
    {x₀ : X} {F : Type*} [Field F] {k : ℕ}
    (ρ : FundamentalGroup X x₀ →* Matrix.GeneralLinearGroup (Fin k) F)
    (γ : ∀ x, Path.Homotopic.Quotient x₀ x) {a b : Fin T.numVertices} (hab : a < b)
    (p : T.Simplex 0 × Fin k) (q : T.Simplex 1 × Fin k) (hq : q.1.1 = {a, b})
    (hp : p.1.1 = {b}) :
    T.twistedBoundary ρ γ 0 p q = (ρ (T.edgeLoop γ a b) : Matrix (Fin k) (Fin k) F) p.2 q.2 :=
  T.twistedBoundary_edge_target ρ γ hab p q hq hp

/-- Property. Every column of the boundary matrix from edges to vertices has a non-zero entry:
no edge has boundary zero. -/
theorem exists_twistedBoundary_ne_zero {X : Type*} [TopologicalSpace X] (T : TriangulationB X)
    {x₀ : X} {F : Type*} [Field F] {k : ℕ}
    (ρ : FundamentalGroup X x₀ →* Matrix.GeneralLinearGroup (Fin k) F)
    (γ : ∀ x, Path.Homotopic.Quotient x₀ x) (q) :
    ∃ p, T.twistedBoundary ρ γ 0 p q ≠ 0 := by
  have hlt : q.1.vertex 0 < q.1.vertex 1 := q.1.vertex.strictMono (by decide)
  have hq : q.1.1 = {q.1.vertex 0, q.1.vertex 1} := by
    rw [← Finset.map_orderEmbOfFin_univ q.1.1 q.1.2.2]
    ext x
    simp only [Finset.mem_map, Finset.mem_univ, true_and, RelEmbedding.coe_toEmbedding,
      Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨i, rfl⟩
      fin_cases i
      · exact Or.inl rfl
      · exact Or.inr rfl
    · rintro (rfl | rfl)
      · exact ⟨0, rfl⟩
      · exact ⟨1, rfl⟩
  refine ⟨(⟨{q.1.vertex 0}, T.complex.singleton_mem _, Finset.card_singleton _⟩, q.2), ?_⟩
  rw [T.twistedBoundary_edge_source ρ γ hlt _ q hq rfl, if_pos rfl]
  exact neg_ne_zero.2 one_ne_zero

/-- Property. For the trivial representation the twisted boundary is the ordinary simplicial
boundary on each coefficient: the face of `q` opposite its vertex number `m`, counted from `0`
in increasing order, appears with the sign `(-1) ^ m`. -/
theorem twistedBoundary_one {X : Type*} [TopologicalSpace X] (T : TriangulationB X) {x₀ : X}
    {F : Type*} [Field F] {k : ℕ} (γ : ∀ x, Path.Homotopic.Quotient x₀ x) (n : ℕ)
    (p : T.Simplex n × Fin k) (q : T.Simplex (n + 1) × Fin k) :
    T.twistedBoundary (1 : FundamentalGroup X x₀ →* Matrix.GeneralLinearGroup (Fin k) F) γ n p q =
      if p.2 = q.2 then
        ∑ m : Fin (n + 2), if q.1.1.erase (q.1.vertex m) = p.1.1 then (-1 : F) ^ (m : ℕ) else 0
      else 0 :=
  T.twistedBoundary_one γ n p q

/-- Example. The twisted boundary matrix of the boundary of a triangle, for the character in
which a loop of winding number `m` acts as `t ^ m` and the lifts along the two edges at the
vertex `0`: rows are the vertices `0, 1, 2`, columns the edges opposite to them. -/
theorem twistedBoundary_hollowTriangle {F : Type*} [Field F] (t : Fˣ) (i j : Fin 3) :
    hollowTriangle.toTriangulationB.twistedBoundary (hollowTriangleRep 1 t)
      hollowTriangleSection 0
      (hollowTriangleVertexSimplex i, 0) (hollowTriangleEdgeSimplex j, 0) =
      !![0, -1, -1; -1, 0, 1; (t : F), 1, 0] i j :=
  TriangulationB.twistedBoundary_hollowTriangle t i j

/-- Value. The twist: on the boundary of a triangle the edge from `1` to `2`, which closes up to
the loop of winding number `1`, arrives at the vertex `2` multiplied by `t`. -/
theorem twistedBoundary_hollowTriangle_twisted {F : Type*} [Field F] (t : Fˣ) :
    hollowTriangle.toTriangulationB.twistedBoundary (hollowTriangleRep 1 t)
      hollowTriangleSection 0
      (hollowTriangleVertexSimplex 2, 0) (hollowTriangleEdgeSimplex 0, 0) = (t : F) :=
  TriangulationB.twistedBoundary_hollowTriangle t 2 0

/-- Value. The boundary matrix of the boundary of a triangle, from edges to vertices in the
order of the enumeration, has determinant `1 - t`. -/
theorem det_twistedBoundary_hollowTriangle {F : Type*} [Field F] (t : Fˣ) :
    ((hollowTriangle.toTriangulationB.twistedBoundary (hollowTriangleRep 1 t)
      hollowTriangleSection 0).submatrix
        (hollowTriangleOrder 0).symm (hollowTriangleOrder 1).symm).det = 1 - (t : F) :=
  TriangulationB.det_twistedBoundary_hollowTriangle t

/-- Value. In every degree, the block at the face of a simplex opposite its least vertex is the
image under the representation of the loop class of the edge from the least vertex to the second
vertex, with the sign `+1`. -/
theorem twistedBoundary_face_zero {X : Type*} [TopologicalSpace X] (T : TriangulationB X)
    {x₀ : X} {F : Type*} [Field F] {k : ℕ}
    (ρ : FundamentalGroup X x₀ →* Matrix.GeneralLinearGroup (Fin k) F)
    (γ : ∀ x, Path.Homotopic.Quotient x₀ x) {n : ℕ} (q : T.Simplex (n + 1)) (i j : Fin k) :
    T.twistedBoundary ρ γ n (q.face 0, i) (q, j) =
      (ρ (T.edgeLoop γ (q.vertex 0) (q.vertex 1)) : Matrix (Fin k) (Fin k) F) i j :=
  T.twistedBoundary_face_zero ρ γ q i j

/-- Value. In every degree, the block at the face of a simplex opposite its vertex number
`m + 1`, which is not the least one, is `(-1) ^ (m + 1)` times the identity, whatever the
representation: only the face opposite the least vertex is twisted. -/
theorem twistedBoundary_face_succ {X : Type*} [TopologicalSpace X] (T : TriangulationB X)
    {x₀ : X} {F : Type*} [Field F] {k : ℕ}
    (ρ : FundamentalGroup X x₀ →* Matrix.GeneralLinearGroup (Fin k) F)
    (γ : ∀ x, Path.Homotopic.Quotient x₀ x) {n : ℕ} (q : T.Simplex (n + 1)) (m : Fin (n + 1))
    (i j : Fin k) :
    T.twistedBoundary ρ γ n (q.face m.succ, i) (q, j) =
      if i = j then (-1 : F) ^ ((m : ℕ) + 1) else 0 :=
  T.twistedBoundary_face_succ ρ γ q m i j

/-- Value. The boundary of a triangle with the vertices `a < b < c`, for any representation and
any lifts: the coefficient vector arrives at the edge `{b, c}`, opposite the least vertex, after
the action of the loop class of the edge from `a` to `b`; at the edge `{a, c}` with the sign
`-1`; and at the edge `{a, b}` unchanged. -/
theorem twistedBoundary_triangle {X : Type*} [TopologicalSpace X] (T : TriangulationB X)
    {x₀ : X} {F : Type*} [Field F] {k : ℕ}
    (ρ : FundamentalGroup X x₀ →* Matrix.GeneralLinearGroup (Fin k) F)
    (γ : ∀ x, Path.Homotopic.Quotient x₀ x) {a b c : Fin T.numVertices} (hab : a < b)
    (hbc : b < c) (p : T.Simplex 1 × Fin k) (q : T.Simplex 2 × Fin k) (hq : q.1.1 = {a, b, c}) :
    (p.1.1 = {b, c} → T.twistedBoundary ρ γ 1 p q =
        (ρ (T.edgeLoop γ a b) : Matrix (Fin k) (Fin k) F) p.2 q.2) ∧
      (p.1.1 = {a, c} → T.twistedBoundary ρ γ 1 p q = if p.2 = q.2 then -1 else 0) ∧
      (p.1.1 = {a, b} → T.twistedBoundary ρ γ 1 p q = if p.2 = q.2 then 1 else 0) :=
  T.twistedBoundary_triangle ρ γ hab hbc p q hq

/-- Value. Representations that are not by scalars: let the loop of winding number `m` on the
boundary of a triangle act as `U ^ m`, for any invertible matrix `U` of any size.  The edge from
`1` to `2`, which closes up to the loop of winding number `1`, arrives at the vertex `2` through
`U` itself: the entry in the row `i` of the vertex and the column `j` of the edge is the entry
`(i, j)` of `U`. -/
theorem twistedBoundary_hollowTriangle_zpowers {F : Type*} [Field F] {k : ℕ}
    (U : Matrix.GeneralLinearGroup (Fin k) F) (i j : Fin k) :
    hollowTriangle.toTriangulationB.twistedBoundary (hollowTriangleZPowersRep U)
      hollowTriangleSection 0
      (hollowTriangleVertexSimplex 2, i) (hollowTriangleEdgeSimplex 0, j) =
      (U : Matrix (Fin k) (Fin k) F) i j :=
  TriangulationB.twistedBoundary_hollowTriangle_zpowers U i j

/-- Value. The generator acts by the shear `!![1, 1; 0, 1]`, which is neither symmetric nor its
own inverse: the block at the twisted edge is the shear, not its transpose `!![1, 0; 1, 1]` and
not its inverse `!![1, -1; 0, 1]`. -/
theorem twistedBoundary_hollowTriangle_shear {F : Type*} [Field F] (i j : Fin 2) :
    hollowTriangle.toTriangulationB.twistedBoundary (hollowTriangleShearRep F)
      hollowTriangleSection 0
      (hollowTriangleVertexSimplex 2, i) (hollowTriangleEdgeSimplex 0, j) =
      (!![1, 1; 0, 1] : Matrix (Fin 2) (Fin 2) F) i j :=
  TriangulationB.twistedBoundary_hollowTriangle_shear i j

/-- Example. A homomorphism onto a finite group gives its regular representation: for the
quotient of order three of the fundamental group of the boundary of a triangle, the loop of
winding number `m` permutes the three group elements by `j ↦ j + m`.  The block at the twisted
edge is the matrix of left multiplication by the generator, with the entry `1` at `(j + 1, j)`. -/
theorem twistedBoundary_hollowTriangle_cyclic {F : Type*} [Field F] (i j : Fin 3) :
    hollowTriangle.toTriangulationB.twistedBoundary (hollowTriangleCyclicRep F)
      hollowTriangleSection 0
      (hollowTriangleVertexSimplex 2, i) (hollowTriangleEdgeSimplex 0, j) =
      if i = j + 1 then 1 else 0 :=
  TriangulationB.twistedBoundary_hollowTriangle_cyclic i j

/-- Property. A representation by diagonal matrices, with the characters `χ₁, …, χ_k` on the
diagonal: the twisted boundary matrix is the block sum of the twisted boundary matrices of the
characters.  The entry between `p ⊗ eᵢ` and `q ⊗ eⱼ` vanishes for `i ≠ j`, and for `i = j` it
is the entry between `p` and `q` of the matrix of `χᵢ`. -/
theorem twistedBoundary_apply_of_diagonal {X : Type*} [TopologicalSpace X]
    (T : TriangulationB X) {x₀ : X} {F : Type*} [Field F] {k : ℕ}
    (ρ : FundamentalGroup X x₀ →* Matrix.GeneralLinearGroup (Fin k) F)
    (χ : Fin k → FundamentalGroup X x₀ →* Matrix.GeneralLinearGroup (Fin 1) F)
    (hρ : ∀ g, (ρ g : Matrix (Fin k) (Fin k) F) =
      Matrix.diagonal fun i => (χ i g : Matrix (Fin 1) (Fin 1) F) 0 0)
    (γ : ∀ x, Path.Homotopic.Quotient x₀ x) (n : ℕ) (p : T.Simplex n × Fin k)
    (q : T.Simplex (n + 1) × Fin k) :
    T.twistedBoundary ρ γ n p q =
      if p.2 = q.2 then T.twistedBoundary (χ p.2) γ n (p.1, 0) (q.1, 0) else 0 :=
  T.twistedBoundary_apply_of_diagonal ρ χ hρ γ n p q

/-- Property. Another choice of lifts changes the bases of the chain spaces by block diagonal
matrices with blocks in the image of the representation.  For two families `γ` and `γ'` of
lifts there are matrices `P n` such that the block of `P n` at a simplex `s` is `ρ g` for a
loop class `g`, the blocks between different simplices vanish, and `P n * ∂' n = ∂ n * P (n + 1)`
for the twisted boundary matrices `∂` of `γ` and `∂'` of `γ'`.  The alternating product of the
determinants of `P 0, …, P m` is the determinant of `ρ g` for some loop class `g`: the factor by
which the torsion of the twisted complex can change. -/
theorem exists_blockDiagonal_mul_twistedBoundary {X : Type*} [TopologicalSpace X]
    (T : TriangulationB X) {x₀ : X} {F : Type*} [Field F] {k : ℕ}
    (ρ : FundamentalGroup X x₀ →* Matrix.GeneralLinearGroup (Fin k) F)
    (γ γ' : ∀ x, Path.Homotopic.Quotient x₀ x) :
    ∃ P : ∀ n, Matrix (T.Simplex n × Fin k) (T.Simplex n × Fin k) F,
      (∀ n (s : T.Simplex n), ∃ g : FundamentalGroup X x₀, ∀ (i : Fin k) (s' : T.Simplex n)
        (j : Fin k), P n (s, i) (s', j) =
          if s = s' then (ρ g : Matrix (Fin k) (Fin k) F) i j else 0) ∧
      (∀ n, P n * T.twistedBoundary ρ γ' n = T.twistedBoundary ρ γ n * P (n + 1)) ∧
      ∀ m, ∃ g : FundamentalGroup X x₀, (ρ g : Matrix (Fin k) (Fin k) F).det =
        ∏ i ∈ Finset.range (m + 1), (P i).det ^ ((-1 : ℤ) ^ i) :=
  ⟨fun n => T.liftChangeMatrix ρ γ γ' n,
    fun _ s => ⟨TriangulationB.liftChange γ γ' (T.vertex (s.vertex 0)), fun _ _ _ => rfl⟩,
    fun n => T.liftChangeMatrix_mul_twistedBoundary ρ γ γ' n,
    fun m => T.exists_det_eq_prod_det_liftChangeMatrix ρ γ γ' m⟩

/-- Property. The matrices are those of the chains of a covering space with twisted
coefficients, in the bases of lifted simplices.  Let `β` be a homomorphism from the fundamental
group of a triangulated Hausdorff space `X` onto a commutative group `G`, `ψ` a ring
homomorphism from `ℤ[G]` to a field `F`, and `ρ` the representation of rank one with
`ρ g = ψ (β g)`.  There are a regular covering `p : E → X` with group `G` and path connected
total space, a point `e₀` of `E` over the base point such that the lift from `e₀` of every loop
`ℓ` ends at `β ℓ • e₀`, and a lift `L n s` to `E` of every simplex `s`, such that for every
order `e` of the simplices the vectors `1 ⊗ [L n s]` form bases `d` of the complex
`F ⊗_ψ C_*(E)` of cellular chains of `E`, and in these bases the matrix of the differential
from degree `n + 1` to degree `n` is the twisted boundary matrix of `ρ`. -/
theorem exists_covering_lift_basisMatrix_eq_twistedBoundary {X : Type} [TopologicalSpace X]
    [T2Space X] (T : TriangulationB X) {x₀ : X} {G : Type} [CommGroup G] {F : Type} [Field F]
    (β : FundamentalGroup X x₀ →* G) (hβ : Function.Surjective β)
    (γ : ∀ x, Path.Homotopic.Quotient x₀ x) (ψ : MonoidAlgebra ℤ G →+* F)
    (ρ : FundamentalGroup X x₀ →* Matrix.GeneralLinearGroup (Fin 1) F)
    (hρ : ∀ g, (ρ g : Matrix (Fin 1) (Fin 1) F) 0 0 = ψ (MonoidAlgebra.of ℤ G (β g))) :
    letI := T.cwComplex
    ∃ (E : Type) (_ : TopologicalSpace E) (_ : MulAction G E) (_ : PathConnectedSpace E)
      (p : E → X) (hp : IsQuotientCoveringMap p G) (e₀ : p ⁻¹' {x₀})
      (L : ∀ n, T.Simplex n → C(stdSimplex ℝ (Fin (n + 1)), E)),
      (∀ ℓ : FundamentalGroup X x₀,
        hp.fundamentalGroupToMulOpposite e₀ ℓ = MulOpposite.op (β ℓ)) ∧
      (∀ n (s : T.Simplex n) (x : stdSimplex ℝ (Fin (n + 1))), p (L n s x) = s.toSingular x) ∧
      haveI := hp.toContinuousConstSMul
      ∀ {N : ℕ → ℕ} (e : ∀ n, T.Simplex n × Fin 1 ≃ Fin (N n)),
        ∃ d : ∀ n, Module.Basis (Fin (N n)) F ((ExtendScalars.complex ψ
            (Topology.CWComplex.coveringCellularChainComplex hp)).X n),
          (∀ n (s : T.Simplex n), d n (e n (s, 0)) = ExtendScalars.mk ψ
            (Topology.RelCWComplex.equivariantCellClass ℤ (Set.univ : Set X) G
              (fun g _ => hp.map_smul g) n (TriangulationB.ballLift (L n s)))) ∧
          ∀ n, Torsion.basisMatrix _ d n =
            (T.twistedBoundary ρ γ n).submatrix (e n).symm (e (n + 1)).symm :=
  T.exists_covering_lift_basisMatrix_eq_twistedBoundary β hβ γ ψ ρ hρ

/-- Property. In any rank the matrices are the images of the boundary matrices over the group
ring of a covering space.  Let `β` be a homomorphism from the fundamental group of a
triangulated Hausdorff space `X` onto a commutative group `G`.  There are a regular covering
`p : E → X` with group `G` and path connected total space, a point `e₀` of `E` over the base
point such that the lift from `e₀` of every loop `ℓ` ends at `β ℓ • e₀`, and a lift `L n s` to
`E` of every simplex `s`, such that for every order `e` of the simplices the classes `[L n s]`
form bases `d` of the cellular chain complex `C_*(E)` of modules over `ℤ[G]`, and for every
representation `ρ` of `G` of rank `k` over a field `F` the block at the simplices `a` and `b`
of the twisted boundary matrix of `ρ ∘ β` is the image, under the ring homomorphism from `ℤ[G]`
to the `k × k` matrices that extends `ρ`, of the entry at `a` and `b` of the matrix of the
differential of `C_*(E)` in the bases `d`. -/
theorem exists_covering_lift_twistedBoundary_eq_lift_basisMatrix {X : Type}
    [TopologicalSpace X] [T2Space X] (T : TriangulationB X) {x₀ : X} {G : Type} [CommGroup G]
    (β : FundamentalGroup X x₀ →* G) (hβ : Function.Surjective β)
    (γ : ∀ x, Path.Homotopic.Quotient x₀ x) :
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
              (fun g _ => hp.map_smul g) n (TriangulationB.ballLift (L n s))) ∧
          ∀ {F : Type} [Field F] {k : ℕ} (ρ : G →* Matrix.GeneralLinearGroup (Fin k) F) (n : ℕ)
            (a : T.Simplex n) (b : T.Simplex (n + 1)) (i j : Fin k),
            T.twistedBoundary (ρ.comp β) γ n (a, i) (b, j) =
              MonoidAlgebra.lift ℤ (Matrix (Fin k) (Fin k) F) G
                ((Units.coeHom (Matrix (Fin k) (Fin k) F)).comp ρ)
                (Torsion.basisMatrix _ d n (e n a) (e (n + 1) b)) i j :=
  T.exists_covering_lift_twistedBoundary_eq_lift_basisMatrix β hβ γ

/-- Property. Rows are targets and columns are sources, and blocks act on column vectors: the
chain with the coefficient vector `u` on the simplex `q` is sent to `ρ g u` on the face opposite
the least vertex of `q`, with `g` the loop class of the first edge, and to `(-1) ^ m u` on the
face opposite the vertex number `m ≥ 1`. -/
theorem mulVec_twistedBoundary_tensor {X : Type*} [TopologicalSpace X] (T : TriangulationB X)
    {x₀ : X} {F : Type*} [Field F] {k : ℕ}
    (ρ : FundamentalGroup X x₀ →* Matrix.GeneralLinearGroup (Fin k) F)
    (γ : ∀ x, Path.Homotopic.Quotient x₀ x) {n : ℕ} (q : T.Simplex (n + 1)) (u : Fin k → F)
    (i : Fin k) :
    (T.twistedBoundary ρ γ n).mulVec (fun c => if c.1 = q then u c.2 else 0) (q.face 0, i) =
        Matrix.mulVec (ρ (T.edgeLoop γ (q.vertex 0) (q.vertex 1)) : Matrix (Fin k) (Fin k) F)
          u i ∧
      ∀ m : Fin (n + 1),
        (T.twistedBoundary ρ γ n).mulVec (fun c => if c.1 = q then u c.2 else 0)
          (q.face m.succ, i) = (-1) ^ ((m : ℕ) + 1) * u i :=
  T.mulVec_twistedBoundary_tensor ρ γ q u i

/-- Property. The coefficient field of rational functions: let `α` be a representation over `R`,
`ψ` a homomorphism to a commutative group `G`, and `K` the field of fractions of `R[G]`.  Then
`g ↦ ψ g • α g` is a representation `ρ` over `K`, and its twisted boundary matrix is the image of
a matrix over `R[G]` with the block `ψ g • α g`, untransposed, at the twisted face of a simplex,
for the loop class `g` of its first edge. -/
theorem exists_map_eq_twistedBoundary_fractionField {X : Type*} [TopologicalSpace X]
    (T : TriangulationB X) {x₀ : X} {R G K : Type*} [CommRing R] [CommGroup G] [Field K]
    [Algebra (MonoidAlgebra R G) K] [IsFractionRing (MonoidAlgebra R G) K] {k : ℕ}
    (α : FundamentalGroup X x₀ →* Matrix.GeneralLinearGroup (Fin k) R)
    (ψ : FundamentalGroup X x₀ →* G) (γ : ∀ x, Path.Homotopic.Quotient x₀ x) (n : ℕ) :
    ∃ (ρ : FundamentalGroup X x₀ →* Matrix.GeneralLinearGroup (Fin k) K)
      (B : Matrix (T.Simplex n × Fin k) (T.Simplex (n + 1) × Fin k) (MonoidAlgebra R G)),
      (∀ g i j, (ρ g : Matrix (Fin k) (Fin k) K) i j = algebraMap (MonoidAlgebra R G) K
        (MonoidAlgebra.single (ψ g) ((α g : Matrix (Fin k) (Fin k) R) i j))) ∧
      T.twistedBoundary ρ γ n = B.map (algebraMap (MonoidAlgebra R G) K) ∧
      ∀ (q : T.Simplex (n + 1)) (i j : Fin k),
        B (q.face 0, i) (q, j) =
          MonoidAlgebra.single (ψ (T.edgeLoop γ (q.vertex 0) (q.vertex 1)))
            ((α (T.edgeLoop γ (q.vertex 0) (q.vertex 1)) : Matrix (Fin k) (Fin k) R) i j) :=
  let ⟨B, hB⟩ := T.exists_map_eq_twistedBoundary_tensor (K := K) α ψ γ n
  ⟨TriangulationB.tensorFractionRep K α ψ, B,
    fun g i j => TriangulationB.tensorFractionRep_apply K α ψ g i j, hB⟩

/-- Property. A representation `α` of loop classes with the product in path order enters as
`ρ g = α g⁻¹`: the block at the face of a simplex opposite its least vertex `a` is the value of
`α` at the loop that runs out along `γ` to the second vertex `b`, along the edge from `b` to `a`,
and back along `γ`. -/
theorem exists_twistedBoundary_pathOrder {X : Type*} [TopologicalSpace X] (T : TriangulationB X)
    {x₀ : X} {F : Type*} [Field F] {k : ℕ}
    (α : Path.Homotopic.Quotient x₀ x₀ → Matrix.GeneralLinearGroup (Fin k) F)
    (hα : ∀ p q, α (p.trans q) = α p * α q) (γ : ∀ x, Path.Homotopic.Quotient x₀ x) :
    ∃ ρ : FundamentalGroup X x₀ →* Matrix.GeneralLinearGroup (Fin k) F,
      (∀ p, ρ (FundamentalGroup.fromPath p) = α p.symm) ∧
      ∀ (n : ℕ) (q : T.Simplex (n + 1)) (h : {q.vertex 1, q.vertex 0} ∈ T.complex.faces)
        (i j : Fin k), T.twistedBoundary ρ γ n (q.face 0, i) (q, j) =
          (α (((γ (T.vertex (q.vertex 1))).trans (Path.Homotopic.Quotient.mk (T.edgePath h))).trans
            (γ (T.vertex (q.vertex 0))).symm) : Matrix (Fin k) (Fin k) F) i j :=
  ⟨TriangulationB.pathOrderRep α hα, fun _ => rfl,
    fun _ q h i j => T.twistedBoundary_pathOrderRep α hα γ q h i j⟩

/-- Example. The circle with coefficients in `Q(ℤ[t, t⁻¹])`: when the generator acts by `t` times
the shear `!![1, 1; 0, 1]`, the boundary matrix from edges to vertices has the determinant
`(t - 1) ^ 2`, the determinant of the generator minus the identity, which is not `0`. -/
theorem exists_det_twistedBoundary_hollowTriangle_laurent :
    let t := algebraMap (LaurentPolynomial ℤ) (FractionRing (LaurentPolynomial ℤ))
      (LaurentPolynomial.T 1)
    ∃ U : Matrix.GeneralLinearGroup (Fin 2) (FractionRing (LaurentPolynomial ℤ)),
      (U : Matrix (Fin 2) (Fin 2) (FractionRing (LaurentPolynomial ℤ))) = !![t, t; 0, t] ∧
      ((hollowTriangle.toTriangulationB.twistedBoundary (hollowTriangleZPowersRep U)
        hollowTriangleSection 0).submatrix
          (hollowTriangleOrderOf 2 0).symm (hollowTriangleOrderOf 2 1).symm).det = (t - 1) ^ 2 ∧
      (t - 1) ^ 2 ≠ 0 :=
  TriangulationB.exists_det_twistedBoundary_hollowTriangle_laurent

end TwistedBoundarySanity
