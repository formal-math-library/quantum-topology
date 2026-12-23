import Canon.PrincipalGraph.Norm
import Canon.Lemmas.Matrix.FinsuppOpNorm
import Canon.Lemmas.Matrix.PathKernel
import Canon.Lemmas.PrincipalGraph.PerronVectors

/-!
# Tests for the norm of a graph

The norm is the least constant that bounds the adjacency matrix on finitely supported vectors,
real or complex; it is the norm of any bounded operator on the square summable functions whose
matrix is the adjacency matrix; on a finite graph it is Mathlib's `ℓ²` operator norm of the
adjacency matrix and its largest eigenvalue. Values are computed for graphs that occur as
principal graphs of subfactors: the Dynkin diagrams `Aₙ`, whose norms are `2 cos (π / (n + 1))`,
the double edge and the half-line `A_∞`, both of norm `2`, and the Haagerup and Asaeda–Haagerup
graphs, whose squared norms are the indices `(5 + √13) / 2` and `(5 + √17) / 2`.
-/

namespace PointedGraph

open scoped ENNReal

universe u v

variable {V : Type u} {W : Type v}

/-! ### The norm as the least bound on finitely supported vectors -/

/-- The norm of `G` is at most `c` exactly when `c` bounds the adjacency matrix on finitely
supported vectors: for every vector `x` on a finite vertex set `s`, the square sum of `A x`
over any finite vertex set is at most `c ^ 2` times the square sum of `x`. -/
theorem graphNorm_le_iff (G : PointedGraph V) {c : ℝ} (hc : 0 ≤ c) :
    G.graphNorm ≤ ENNReal.ofReal c ↔ ∀ (s t : Finset V) (x : V → ℝ),
      ∑ w ∈ t, (∑ v ∈ s, (G.adj w v : ℝ) * x v) ^ 2 ≤ c ^ 2 * ∑ v ∈ s, x v ^ 2 :=
  FinsuppOpNorm.le_ofReal_iff (fun w v => (G.adj w v : ℝ)) G.graphNorm rfl hc

/-- Complex vectors give the same norm: `c` bounds the norm exactly when it bounds the
adjacency matrix on finitely supported complex vectors. -/
theorem graphNorm_le_iff_complex (G : PointedGraph V) {c : ℝ} (hc : 0 ≤ c) :
    G.graphNorm ≤ ENNReal.ofReal c ↔ ∀ (s t : Finset V) (z : V → ℂ),
      ∑ w ∈ t, ‖∑ v ∈ s, ((G.adj w v : ℝ) : ℂ) * z v‖ ^ 2 ≤ c ^ 2 * ∑ v ∈ s, ‖z v‖ ^ 2 :=
  FinsuppOpNorm.le_ofReal_iff_complex (fun w v => (G.adj w v : ℝ)) G.graphNorm rfl hc

/-- The norm is `∞` exactly when no real constant bounds the adjacency matrix on finitely
supported vectors. -/
theorem graphNorm_eq_top_iff (G : PointedGraph V) :
    G.graphNorm = ⊤ ↔ ∀ c : ℝ, ∃ (s t : Finset V) (x : V → ℝ),
      c ^ 2 * ∑ v ∈ s, x v ^ 2 < ∑ w ∈ t, (∑ v ∈ s, (G.adj w v : ℝ) * x v) ^ 2 :=
  FinsuppOpNorm.eq_top_iff (fun w v => (G.adj w v : ℝ)) G.graphNorm rfl

/-- The norm of `G` is the operator norm of every bounded operator on the Hilbert space of
square summable real functions on the vertices whose matrix, in the unit vectors, is the
adjacency matrix. -/
theorem graphNorm_eq_ofReal_opNorm_lp [DecidableEq V] (G : PointedGraph V)
    (T : lp (fun _ : V => ℝ) 2 →L[ℝ] lp (fun _ : V => ℝ) 2)
    (hT : ∀ v w, T (lp.single (E := fun _ : V => ℝ) 2 v (1 : ℝ)) w = G.adj w v) :
    G.graphNorm = ENNReal.ofReal ‖T‖ :=
  FinsuppOpNorm.eq_ofReal_opNorm_lp (fun w v => (G.adj w v : ℝ)) G.graphNorm rfl T hT

/-! ### Finite graphs -/

open scoped Matrix.Norms.L2Operator in
/-- On a finite graph the norm is the `ℓ²` operator norm, in Mathlib's sense, of the adjacency
matrix with real entries. -/
theorem graphNorm_eq_ofReal_l2_opNorm [Fintype V] [DecidableEq V] (G : PointedGraph V) :
    G.graphNorm = ENNReal.ofReal ‖(Matrix.of fun w v => (G.adj w v : ℝ) : Matrix V V ℝ)‖ :=
  FinsuppOpNorm.eq_ofReal_l2_opNorm (fun w v => (G.adj w v : ℝ)) G.graphNorm rfl

/-- On a finite nonempty graph the adjacency matrix with real entries is symmetric, and the norm
is its largest eigenvalue: an eigenvalue, in Mathlib's enumeration of the eigenvalues of a
Hermitian matrix, that is at least every other one. -/
theorem exists_graphNorm_eq_eigenvalues [Fintype V] [DecidableEq V] [Nonempty V]
    (G : PointedGraph V) :
    ∃ hH : (Matrix.of fun w v => (G.adj w v : ℝ) : Matrix V V ℝ).IsHermitian,
      ∃ i, G.graphNorm = ENNReal.ofReal (hH.eigenvalues i) ∧
        ∀ j, hH.eigenvalues j ≤ hH.eigenvalues i :=
  ⟨Matrix.IsHermitian.ext fun v w => by simp [G.adj_comm v w],
    FinsuppOpNorm.exists_eq_ofReal_eigenvalues (fun w v => (G.adj w v : ℝ)) G.graphNorm rfl
      (fun _ _ => Nat.cast_nonneg _) _⟩

/-- On a finite nonempty graph, a strictly positive eigenvector of the adjacency matrix has the
norm of the graph as its eigenvalue. -/
theorem graphNorm_eq_of_pos_eigenvector [Fintype V] [Nonempty V] (G : PointedGraph V)
    (d : V → ℝ) (hd : ∀ v, 0 < d v) {lam : ℝ}
    (h : ∀ v, ∑ w, (G.adj v w : ℝ) * d w = lam * d v) : G.graphNorm = ENNReal.ofReal lam :=
  FinsuppOpNorm.eq_ofReal_of_pos_eigenvector (fun w v => (G.adj w v : ℝ)) G.graphNorm rfl
    (fun _ _ => Nat.cast_nonneg _) (fun v w => by rw [G.adj_comm]) d hd h

/-! ### Bounds and invariance -/

/-- Schur's test, on a graph that may be infinite: a strictly positive function `d` on the
vertices whose finite partial sums over the neighbours of any vertex `v`, counted with
multiplicity, are at most `lam * d v`, bounds the norm by `lam`. -/
theorem graphNorm_le_of_pos (G : PointedGraph V) (d : V → ℝ) (hd : ∀ v, 0 < d v) {lam : ℝ}
    (hlam : 0 ≤ lam) (h : ∀ (v : V) (u : Finset V), ∑ w ∈ u, (G.adj v w : ℝ) * d w ≤ lam * d v) :
    G.graphNorm ≤ ENNReal.ofReal lam :=
  FinsuppOpNorm.le_ofReal_of_pos (fun w v => (G.adj w v : ℝ)) G.graphNorm rfl
    (fun _ _ => Nat.cast_nonneg _) (fun v w => by rw [G.adj_comm]) d hd hlam h

/-- The norm is at least the length of every column of the adjacency matrix: the square root of
the sum of the squares of the edge counts from a vertex `v` to the vertices of any finite
set. -/
theorem ofReal_sqrt_sum_sq_adj_le_graphNorm (G : PointedGraph V) (v : V) (t : Finset V) :
    ENNReal.ofReal (Real.sqrt (∑ w ∈ t, (G.adj w v : ℝ) ^ 2)) ≤ G.graphNorm :=
  FinsuppOpNorm.ofReal_sqrt_sum_sq_le (fun w v => (G.adj w v : ℝ)) G.graphNorm rfl v t

/-- The norm vanishes exactly for graphs without edges. -/
theorem graphNorm_eq_zero_iff (G : PointedGraph V) : G.graphNorm = 0 ↔ ∀ w v, G.adj w v = 0 :=
  (FinsuppOpNorm.eq_zero_iff (fun w v => (G.adj w v : ℝ)) G.graphNorm rfl).trans
    (forall₂_congr fun _ _ => Nat.cast_eq_zero)

/-- A vertex with infinitely many neighbours makes the norm `∞`. -/
theorem graphNorm_eq_top_of_infinite (G : PointedGraph V) (v : V)
    (h : {w | G.adj w v ≠ 0}.Infinite) : G.graphNorm = ⊤ := by
  refine FinsuppOpNorm.eq_top_of_infinite (fun w v => (G.adj w v : ℝ)) G.graphNorm rfl v
    (h.mono fun w hw => ?_)
  have h1 : 1 ≤ G.adj w v := Nat.one_le_iff_ne_zero.mpr hw
  simpa using (Nat.one_le_cast (α := ℝ)).mpr h1

/-- The norm is monotone: if an injection of vertices does not decrease edge counts, it does not
decrease the norm. In particular the norm of a subgraph is at most the norm of the graph. -/
theorem graphNorm_le_of_embedding (G : PointedGraph V) (H : PointedGraph W) (f : V ↪ W)
    (h : ∀ v w, G.adj v w ≤ H.adj (f v) (f w)) : G.graphNorm ≤ H.graphNorm :=
  FinsuppOpNorm.le_of_embedding (fun w v => (G.adj w v : ℝ)) G.graphNorm rfl
    (fun w v => (H.adj w v : ℝ)) H.graphNorm rfl f (fun _ _ => Nat.cast_nonneg _)
    fun v w => Nat.cast_le.mpr (h v w)

/-- Isomorphic pointed graphs have the same norm. -/
theorem Isomorphic.graphNorm_eq {G : PointedGraph V} {H : PointedGraph W} (h : G.Isomorphic H) :
    G.graphNorm = H.graphNorm := by
  obtain ⟨e, -, he⟩ := h
  refine le_antisymm (graphNorm_le_of_embedding G H e.toEmbedding fun v w => (he v w).ge)
    (graphNorm_le_of_embedding H G e.symm.toEmbedding fun v w => ?_)
  have := he (e.symm v) (e.symm w)
  simp only [Equiv.apply_symm_apply] at this
  exact this.le

/-! ### Values -/

/-- Two vertices joined by two edges, the extended Dynkin diagram of type `A₁`: the norm
is `2`. -/
theorem graphNorm_doubleEdge :
    graphNorm ({ adj := fun v w => if v = w then 0 else 2,
                 adj_comm := fun _ _ => if_congr eq_comm rfl rfl,
                 base := 0 } : PointedGraph (Fin 2)) = 2 := by
  rw [← ENNReal.ofReal_ofNat 2]
  refine graphNorm_eq_of_pos_eigenvector _ (fun _ => 1) (fun _ => one_pos) fun v => ?_
  fin_cases v <;> simp [Fin.sum_univ_two]

/-- The Dynkin diagram `Aₙ`, the path `0 - 1 - ⋯ - (n - 1)` with any base vertex, has norm
`2 cos (π / (n + 1))`. -/
theorem graphNorm_dynkinA (n : ℕ) (b : Fin n) :
    graphNorm (ofSimpleGraph (SimpleGraph.fromRel fun v w : Fin n => v.val + 1 = w.val) b)
      = ENNReal.ofReal (2 * Real.cos (Real.pi / (n + 1))) :=
  PathKernel.path_eq n b.pos _ (fun w v => by
    simp only [ofSimpleGraph, SimpleGraph.adjMatrix_apply, SimpleGraph.fromRel_adj,
      Nat.cast_ite, Nat.cast_one, Nat.cast_zero]
    refine if_congr ⟨fun h => h.2, fun h => ⟨fun e => ?_, h⟩⟩ rfl rfl
    subst e
    omega) _ rfl

/-- The path with three vertices, `A₃`, has norm `√2`. -/
theorem graphNorm_dynkinA_three :
    graphNorm (ofSimpleGraph (SimpleGraph.fromRel fun v w : Fin 3 => v.val + 1 = w.val) 0)
      = ENNReal.ofReal (Real.sqrt 2) := by
  rw [graphNorm_dynkinA 3 0]
  congr 1
  rw [show Real.pi / ((3 : ℕ) + 1 : ℝ) = Real.pi / 4 by norm_num, Real.cos_pi_div_four]
  ring

/-- The squares of the norms of the diagrams `Aₙ` are the numbers `4 cos² (π / (n + 1))`, the
values of the index of a subfactor below `4`. -/
theorem graphNorm_sq_dynkinA (n : ℕ) (b : Fin n) :
    graphNorm (ofSimpleGraph (SimpleGraph.fromRel fun v w : Fin n => v.val + 1 = w.val) b) ^ 2
      = ENNReal.ofReal (4 * Real.cos (Real.pi / (n + 1)) ^ 2) := by
  rw [graphNorm_dynkinA, ← ENNReal.ofReal_pow]
  · congr 1
    ring
  · have hn : (0 : ℝ) < (n : ℝ) + 1 := by positivity
    have h1 : Real.pi / (n + 1) ≤ Real.pi / 2 := by
      have : (2 : ℝ) ≤ (n : ℝ) + 1 := by
        have := b.pos
        have : (1 : ℝ) ≤ n := by exact_mod_cast this
        linarith
      exact div_le_div_of_nonneg_left Real.pi_pos.le (by norm_num) this
    have h2 : 0 ≤ Real.cos (Real.pi / (n + 1)) :=
      Real.cos_nonneg_of_mem_Icc ⟨by have := Real.pi_pos; have : 0 ≤ Real.pi / (n + 1) := by positivity
                                     linarith, h1⟩
    positivity

/-- The half-line `0 - 1 - 2 - ⋯`, the diagram `A_∞`, has norm `2`. -/
theorem graphNorm_halfLine :
    graphNorm (ofSimpleGraph (SimpleGraph.fromRel fun v w : ℕ => v + 1 = w) 0) = 2 :=
  PathKernel.halfLine_eq_two _ (fun w v => by
    simp only [ofSimpleGraph, SimpleGraph.adjMatrix_apply, SimpleGraph.fromRel_adj,
      Nat.cast_ite, Nat.cast_one, Nat.cast_zero]
    refine if_congr ⟨fun h => h.2, fun h => ⟨fun e => ?_, h⟩⟩ rfl rfl
    subst e
    omega) _ rfl

/-- The star with infinitely many rays, in which the vertex `0` is joined to every other natural
number, has norm `∞`. -/
theorem graphNorm_infiniteStar :
    graphNorm (ofSimpleGraph (SimpleGraph.fromRel fun v w : ℕ => v = 0 ∧ w ≠ 0) 0) = ⊤ := by
  have hinf : {w : ℕ | w ≠ 0}.Infinite :=
    Set.infinite_of_not_bddAbove (not_bddAbove_iff.mpr fun n =>
      ⟨n + 1, Nat.succ_ne_zero n, Nat.lt_succ_self n⟩)
  refine graphNorm_eq_top_of_infinite _ 0 (hinf.mono fun w hw => ?_)
  have hw' : w ≠ 0 := hw
  simp [ofSimpleGraph, SimpleGraph.adjMatrix_apply, SimpleGraph.fromRel_adj, hw']

/-! ### The Haagerup and Asaeda–Haagerup graphs -/

/-- The norm of the first Haagerup graph is `√((5 + √13) / 2)`. -/
theorem graphNorm_haagerup :
    haagerup.graphNorm = ENNReal.ofReal (Real.sqrt ((5 + Real.sqrt 13) / 2)) :=
  graphNorm_eq_of_pos_eigenvector haagerup haagerupPerron haagerupPerron_pos haagerup_adj_perron

/-- The norm of the second Haagerup graph is `√((5 + √13) / 2)`. -/
theorem graphNorm_haagerupDual :
    haagerupDual.graphNorm = ENNReal.ofReal (Real.sqrt ((5 + Real.sqrt 13) / 2)) :=
  graphNorm_eq_of_pos_eigenvector haagerupDual haagerupDualPerron haagerupDualPerron_pos
    haagerupDual_adj_perron

/-- The norm of the first Asaeda–Haagerup graph is `√((5 + √17) / 2)`. -/
theorem graphNorm_asaedaHaagerup :
    asaedaHaagerup.graphNorm = ENNReal.ofReal (Real.sqrt ((5 + Real.sqrt 17) / 2)) :=
  graphNorm_eq_of_pos_eigenvector asaedaHaagerup asaedaHaagerupPerron asaedaHaagerupPerron_pos
    asaedaHaagerup_adj_perron

/-- The norm of the second Asaeda–Haagerup graph is `√((5 + √17) / 2)`. -/
theorem graphNorm_asaedaHaagerupDual :
    asaedaHaagerupDual.graphNorm = ENNReal.ofReal (Real.sqrt ((5 + Real.sqrt 17) / 2)) :=
  graphNorm_eq_of_pos_eigenvector asaedaHaagerupDual asaedaHaagerupDualPerron
    asaedaHaagerupDualPerron_pos asaedaHaagerupDual_adj_perron

/-- The square of the norm of the Haagerup graph is the index `(5 + √13) / 2` of the Haagerup
subfactor. -/
theorem graphNorm_haagerup_sq :
    haagerup.graphNorm ^ 2 = ENNReal.ofReal ((5 + Real.sqrt 13) / 2) := by
  rw [graphNorm_haagerup, ← ENNReal.ofReal_pow (Real.sqrt_nonneg _),
    Real.sq_sqrt (by positivity)]

/-- The square of the norm of the Asaeda–Haagerup graph is the index `(5 + √17) / 2` of the
Asaeda–Haagerup subfactor. -/
theorem graphNorm_asaedaHaagerup_sq :
    asaedaHaagerup.graphNorm ^ 2 = ENNReal.ofReal ((5 + Real.sqrt 17) / 2) := by
  rw [graphNorm_asaedaHaagerup, ← ENNReal.ofReal_pow (Real.sqrt_nonneg _),
    Real.sq_sqrt (by positivity)]

/-- The square of the norm of the half-line `A_∞` is `4`. -/
theorem graphNorm_halfLine_sq :
    graphNorm (ofSimpleGraph (SimpleGraph.fromRel fun v w : ℕ => v + 1 = w) 0) ^ 2 = 4 := by
  rw [graphNorm_halfLine]
  norm_num

end PointedGraph
