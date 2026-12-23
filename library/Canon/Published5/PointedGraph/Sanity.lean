import Canon.Lemmas.Links5.Connection.PerronFrobenius
import Canon.Lemmas.PerronFrobenius.Basic
import Canon.Published5.PointedGraph

/-!
# Tests for pointed graphs

* Existence: every finite connected bipartite graph with an edge and a base vertex is the graph of a
  pointed graph.
* Uniqueness: the graph and its base vertex determine the eigenvalue and the eigenvector.
* The eigenvalue is the largest absolute value of an eigenvalue of the graph.
* Values: stars, and two vertices with several edges.
* Non-examples: graphs with a loop or a triangle, and graphs that are not connected.
* Paths: their number, and the trace of the unit.
-/

namespace Published5.PointedGraphSanity

open PointedGraph

variable {K K' : PointedGraph}

/-- Existence. Every finite connected bipartite graph with at least one edge and with a base vertex
is the graph of a pointed graph. The number of edges between `x` and `y` is `A x y`, and `side` is
the bipartition. -/
theorem exists_pointedGraph {V : Type} [Fintype V] [DecidableEq V] (A : V → V → ℕ)
    (hA : ∀ x y, A x y = A y x) (side : V → Bool) (hs : ∀ x y, A x y ≠ 0 → side x ≠ side y) (b : V)
    (hc : ∀ x, Relation.ReflTransGen (fun u v => A u v ≠ 0) b x) (he : ∃ x y, A x y ≠ 0) :
    ∃ (K : PointedGraph) (e : K.Vertex ≃ V), e K.base = b ∧
      ∀ x y, Fintype.card (K.Edge x y) = A (e x) (e y) := by
  have hB : ∀ i j, 0 ≤ (Matrix.of fun x y => (A x y : ℝ)) i j := fun _ _ => Nat.cast_nonneg _
  have : Nonempty V := ⟨b⟩
  obtain ⟨v, hv, h⟩ := PerronFrobenius.exists_eigenvector_mem_stdSimplex hB
  set r := PerronFrobenius.perronRoot (Matrix.of fun x y => (A x y : ℝ))
  have h1 : ∀ x, ∑ y, (A x y : ℝ) * v y = r * v x := fun x => congrFun h x
  have h2 : ∀ x y, A x y ≠ 0 → v x = 0 → v y = 0 := fun x y hxy hx => by
    have h3 := h1 x
    rw [hx, mul_zero, Finset.sum_eq_zero_iff_of_nonneg
      fun y _ => mul_nonneg (Nat.cast_nonneg _) (hv.1 y)] at h3
    exact (mul_eq_zero.1 (h3 y (Finset.mem_univ y))).resolve_left (Nat.cast_ne_zero.2 hxy)
  have h3 : ∀ x, v b = 0 ↔ v x = 0 := fun x => by
    induction hc x with
    | refl => exact Iff.rfl
    | tail _ k ih => exact ih.trans ⟨h2 _ _ k, h2 _ _ (hA _ _ ▸ k)⟩
  have h4 : ∀ x, 0 < v x := fun x => (hv.1 x).lt_of_ne fun hx => zero_ne_one <|
    (Finset.sum_eq_zero fun y _ => (h3 y).1 ((h3 x).2 hx.symm)).symm.trans hv.2
  have h5 : 0 < r := by
    obtain ⟨x, y, hxy⟩ := he
    refine pos_of_mul_pos_left ((Finset.sum_pos' (fun y _ => mul_nonneg (Nat.cast_nonneg _)
      (h4 y).le) ⟨y, Finset.mem_univ y, ?_⟩).trans_eq (h1 x)) (h4 x).le
    exact mul_pos (Nat.cast_pos.2 (Nat.pos_of_ne_zero hxy)) (h4 y)
  exact ⟨{
    Vertex := V
    Edge x y := Fin (A x y)
    rev {x y} := Fin.cast (hA x y)
    rev_rev _ := rfl
    base := b
    odd x := side x ^^ side b
    odd_base := Bool.xor_self _
    odd_of_edge {x y} e := by
      have h6 := hs x y (Fin.pos e).ne'
      revert h6
      cases side x <;> cases side y <;> cases side b <;> simp
    connected x := Relation.ReflTransGen.mono
      (fun _ _ h => ⟨⟨0, Nat.pos_of_ne_zero h⟩⟩) b x (hc x)
    weight x := v x / v b
    weight_pos x := div_pos (h4 x) (h4 b)
    weight_base := div_self (h4 b).ne'
    norm := r
    norm_pos := h5
    sum_weight x := by
      simp only [Fintype.card_fin, ← mul_div_assoc, ← Finset.sum_div, h1] }, .refl V, rfl,
    fun x y => Fintype.card_fin _⟩

/-- Uniqueness. The graph and its base vertex determine the eigenvalue and the eigenvector. -/
theorem norm_eq_and_weight_eq (e : K.Vertex ≃ K'.Vertex) (hb : e K.base = K'.base)
    (h : ∀ x y, Fintype.card (K.Edge x y) = Fintype.card (K'.Edge (e x) (e y))) :
    K.norm = K'.norm ∧ ∀ x, K.weight x = K'.weight (e x) := by
  obtain ⟨h1, h2⟩ := Links5.eq_norm_and_eq_weight (K := K) (v := fun x => K'.weight (e x))
    (r := K'.norm) (fun x => K'.weight_pos _) (by rw [hb, K'.weight_base]) fun x => by
      simp only [h]
      rw [e.sum_comp fun y => (Fintype.card (K'.Edge (e x) y) : ℝ) * K'.weight y, K'.sum_weight]
  exact ⟨h1.symm, fun x => congrFun h2.symm x⟩

/-- The norm is an eigenvalue of the graph, and no other eigenvalue has a larger absolute value. -/
theorem norm_le_norm_of_eigenvalue {z : K.Vertex → ℂ} {μ : ℂ} (hz : z ≠ 0)
    (h : ∀ x, ∑ y, Fintype.card (K.Edge x y) * z y = μ * z x) : ‖μ‖ ≤ K.norm := by
  have hB : ∀ i j, 0 ≤ (Matrix.of fun x y => (Fintype.card (K.Edge x y) : ℝ)) i j :=
    fun _ _ => Nat.cast_nonneg _
  have : Nonempty K.Vertex := ⟨K.base⟩
  rw [PerronFrobenius.eq_perronRoot_of_pos_eigenvector hB K.weight_pos (funext K.sum_weight)]
  exact PerronFrobenius.norm_le_perronRoot_of_sum_eq hB hz fun i => (by simpa using h i)

/-! ### Examples -/

/-- Value. A star with `n` leaves has the norm `√n`. The vertex `none` is its centre. -/
theorem norm_of_star {n : ℕ} (e : K.Vertex ≃ Option (Fin n))
    (h : ∀ x y, Fintype.card (K.Edge x y) = if (e x).isSome = (e y).isSome then 0 else 1) :
    K.norm = √n := by
  have h1 : ∀ x, ∑ y, (if (e x).isSome = y.isSome then 0 else 1) * K.weight (e.symm y) =
      K.norm * K.weight x := fun x => by
    rw [← K.sum_weight, ← e.sum_comp]
    simp only [h, Equiv.symm_apply_apply, Nat.cast_ite, Nat.cast_zero, Nat.cast_one]
  have h2 : ∀ i, K.weight (e.symm none) = K.norm * K.weight (e.symm (some i)) := fun i => by
    simpa [Fintype.sum_option] using h1 (e.symm (some i))
  have h3 : ∑ i, K.weight (e.symm (some i)) = K.norm * K.weight (e.symm none) := by
    simpa [Fintype.sum_option] using h1 (e.symm none)
  refine (Real.sqrt_eq_iff_mul_self_eq (Nat.cast_nonneg n) K.norm_pos.le).2 ?_ |>.symm
  refine mul_right_cancel₀ (K.weight_pos (e.symm none)).ne' ?_
  rw [mul_assoc, ← h3, Finset.mul_sum, Finset.sum_congr rfl fun i _ => (h2 i).symm]
  simp

/-- Value. A graph with two vertices has the number of its edges as norm, and both vertices have the
weight `1`. -/
theorem norm_of_two_vertices {w : K.Vertex} (h : ∀ v, v = K.base ∨ v = w) :
    K.norm = Fintype.card (K.Edge K.base w) ∧ K.weight w = 1 := by
  have h1 : ∀ v : K.Vertex, Fintype.card (K.Edge v v) = 0 := fun v =>
    Fintype.card_eq_zero_iff.2 ⟨fun e => Bool.not_ne_self _ (K.odd_of_edge e).symm⟩
  have h2 : ∀ x, ∑ y, (Fintype.card (K.Edge x y) : ℝ) * 1 = Fintype.card (K.Edge K.base w) * 1 := by
    intro x
    obtain rfl | rfl := h x
    · exact Finset.sum_eq_single_of_mem w (Finset.mem_univ w) fun y _ hy => by
        rw [(h y).resolve_right hy, h1, Nat.cast_zero, zero_mul]
    · rw [Fintype.card_congr (revEquiv K.base x)]
      exact Finset.sum_eq_single_of_mem K.base (Finset.mem_univ _) fun y _ hy => by
        rw [(h y).resolve_left hy, h1, Nat.cast_zero, zero_mul]
  obtain ⟨h3, h4⟩ := Links5.eq_norm_and_eq_weight (fun _ => one_pos) rfl h2
  exact ⟨h3.symm, congrFun h4.symm w⟩

/-! ### Non-examples -/

/-- Non-example. A pointed graph has no loop. -/
theorem isEmpty_loop (x : K.Vertex) : IsEmpty (K.Edge x x) :=
  ⟨fun e => Bool.not_ne_self _ (K.odd_of_edge e).symm⟩

/-- Non-example. A pointed graph has no triangle. -/
theorem isEmpty_triangle (x y z : K.Vertex) : IsEmpty (K.Edge x y × K.Edge y z × K.Edge z x) :=
  ⟨fun e => by
    have h := K.odd_of_edge e.2.2
    rw [K.odd_of_edge e.2.1, K.odd_of_edge e.1, Bool.not_not] at h
    exact Bool.not_ne_self _ h.symm⟩

/-- Every vertex is the end of a path from the base vertex, so a graph that is not connected is no
pointed graph. -/
theorem exists_path (v : K.Vertex) : ∃ n, Nonempty (K.Path n v) :=
  PointedGraph.exists_path v

/-! ### Paths -/

/-- A closed path has an even length. -/
theorem even_of_path {n : ℕ} (p : K.Path n K.base) : Even n := by
  rw [Nat.even_iff, Nat.mod_two_of_bodd, ← odd_eq_bodd p, K.odd_base]
  rfl

/-- The paths of length `n + 1` are the paths of length `n` followed by an edge. -/
theorem card_path_succ (n : ℕ) (v : K.Vertex) : Fintype.card (K.Path (n + 1) v) =
    ∑ u, Fintype.card (K.Path n u) * Fintype.card (K.Edge u v) := by
  refine (Fintype.card_congr (Equiv.refl (Prolong (K.Path n) K.Edge v))).trans ?_
  simp only [Fintype.card_sigma, Fintype.card_prod]

/-- Value. A star with `n` leaves has `n ^ k` closed paths of length `2 k` from its centre. -/
theorem card_path_of_star {n : ℕ} (e : K.Vertex ≃ Option (Fin n))
    (h : ∀ x y, Fintype.card (K.Edge x y) = if (e x).isSome = (e y).isSome then 0 else 1)
    (hb : e K.base = none) (k : ℕ) : Fintype.card (K.Path (2 * k) K.base) = n ^ k := by
  induction k with
  | zero => exact Fintype.card_eq_one_iff.2 ⟨⟨rfl⟩, fun _ => rfl⟩
  | succ k ih =>
    have h1 : ∀ i, Fintype.card (K.Path (2 * k + 1) (e.symm (some i))) = n ^ k := fun i => by
      rw [card_path_succ, ← e.symm.sum_comp, Fintype.sum_option]
      simp [h, ← hb, ih]
    rw [Nat.mul_succ, card_path_succ, ← e.symm.sum_comp, Fintype.sum_option]
    simp [h, hb, h1, pow_succ']

/-- The weights are normalised: the unit matrices have the trace `1`. -/
theorem stringTrace_one (n : ℕ) :
    stringTrace n (fun v => (1 : Matrix (K.Path n v) (K.Path n v) ℂ)) = 1 :=
  PointedGraph.stringTrace_one n

end Published5.PointedGraphSanity
