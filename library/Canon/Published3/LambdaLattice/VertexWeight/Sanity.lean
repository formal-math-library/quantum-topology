import Canon.Published3.LambdaLattice.VertexWeight
import Canon.Lemmas.LambdaLattice.TorusLine
import Canon.Lemmas.LambdaLattice.VertexLevels

/-!
# Tests for the weights of the principal graph of a λ-lattice

* The weight can be read off every minimal projection in the class of the vertex.
* The weights are positive, the base vertex has weight `1`, and at each vertex the weights of the
  neighbours, counted with the number of edges, add up to `d` times the weight of the vertex: the
  Frobenius-Perron condition.
* All the vertices of the torus lattice, whose principal graph is the line, have weight `1`.
-/

namespace Published3.TracialLattice.VertexWeightSanity

open LambdaLattice

variable {𝔄 : Type*} [Ring 𝔄] [StarRing 𝔄] [Algebra ℂ 𝔄] [StarModule ℂ 𝔄] (L : LambdaLattice 𝔄)

/-- Property. The weight of the vertex of a minimal projection `p` of `A 0 k` is `d ^ k * tr p`. -/
theorem vertexWeight_mk (k : ℕ)
    (p : {p : 𝔄 // IsMinimalProjection (L.alg 0 k) p ∧ p ∉ L.basicIdeal k}) :
    (vertexWeight L ⟨k, Quot.mk _ p⟩ : ℂ) = L.modulus ^ k * L.tr p.1 := by
  have h1 := (L.projectionEquiv_out k p).tr_eq L
  obtain ⟨r, -, hr⟩ := L.exists_tr_eq_pos p.2.1.2.1 p.2.1.2.2.1
  unfold vertexWeight
  rw [← h1, hr, Complex.ofReal_re]
  push_cast
  rfl

/-- Property. The weights are positive. -/
theorem vertexWeight_pos (v : L.PrincipalVertex) : 0 < vertexWeight L v :=
  L.traceWeight_pos v

/-- Property. The base vertex has weight `1`. -/
theorem vertexWeight_base : vertexWeight L L.principalGraph.base = 1 := by
  have h : (vertexWeight L L.principalGraph.base : ℂ) = L.modulus ^ 0 * L.tr 1 :=
    vertexWeight_mk L 0 ⟨1, L.isMinimalProjection_one⟩
  rw [L.tr_one, pow_zero, mul_one] at h
  exact_mod_cast h

/-- Property. The weights of the neighbours of a vertex, counted with the number of edges, add up to
`d` times the weight of the vertex. -/
theorem sum_adj_mul_vertexWeight (v : L.PrincipalVertex) :
    ∑ᶠ w, (L.principalGraph.adj v w : ℝ) * vertexWeight L w = L.modulus * vertexWeight L v := by
  refine Eq.trans ?_ ((L.sum_adj_mul_traceWeight v (L.levelVertices (v.1 + 1))).2 fun w hw =>
    L.mem_levelVertices.2 (by rcases hw with h | h; exacts [⟨0, h⟩, ⟨1, by omega⟩]))
  refine finsum_eq_sum_of_support_subset _ fun w hw => Finset.mem_coe.2 (L.mem_levelVertices.2 ?_)
  by_contra h
  refine hw ?_
  show (L.principalGraph.adj v w : ℝ) * vertexWeight L w = 0
  rw [L.adj_eq_zero_of_fst (fun h' => h ⟨0, h'⟩) fun h' => h ⟨1, by omega⟩, Nat.cast_zero, zero_mul]

/-- Example. All the vertices of the torus lattice have weight `1`. -/
theorem vertexWeight_torusLattice (v : torusLattice.PrincipalVertex) :
    vertexWeight torusLattice v = 1 := by
  obtain ⟨ε, k, rfl⟩ := exists_eq_torusVertex v
  have h : (vertexWeight torusLattice (torusVertex ε k) : ℂ) =
      torusLattice.modulus ^ k * torusLattice.tr (torusAlt ε k) := vertexWeight_mk torusLattice k _
  rw [torusLattice_tr, torusLattice_modulus, torusAlt, TensorTower.tr_altProj] at h
  push_cast at h
  rw [← mul_pow, mul_inv_cancel₀ two_ne_zero, one_pow] at h
  exact_mod_cast h

end Published3.TracialLattice.VertexWeightSanity
