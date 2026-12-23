/-
Tests for dimension functions on pointed graphs.
-/
import Canon.Lemmas.Subfactor.Gap.Graded
import Canon.PlanarAlgebra.GraphPlanarAlgebra
import Canon.PrincipalGraph.Dynkin
import Canon.Published2.PrincipalGraph.DimensionFunction
import Mathlib.Topology.Algebra.InfiniteSum.Order

/-!
# Tests for dimension functions

The principal graph of a standard λ-lattice; uniqueness on a finite connected graph; the
Perron–Frobenius vectors of the library; the diagram `A₃`; and the infinite diagram `A_∞`, where
every eigenvalue `q + q⁻¹` with `q > 1` occurs.
-/

namespace Published2.PrincipalGraph.DimensionFunctionSanity

open PointedGraph

variable {V : Type*} {G : PointedGraph V} {δ : ℝ} {dim : V → ℝ}

/-- Property. If the vertex `v` has finitely many neighbours, the eigenvalue equation is a finite
sum over any set that contains them. -/
theorem sum_eq (h : IsDimensionFunction G δ dim) (v : V) {s : Finset V}
    (hs : ∀ w, G.adj v w ≠ 0 → w ∈ s) : ∑ w ∈ s, (G.adj v w : ℝ) * dim w = δ * dim v :=
  (hasSum_sum_of_ne_finset_zero fun w hw => by
    rw [not_not.1 (mt (hs w) hw), Nat.cast_zero, zero_mul]).unique (h.eigen v)

/-- Example. For the principal graph of a standard λ-lattice, as it comes from a subfactor, the
weights `d ^ k * tr p` of the vertices, where `p` is a minimal projection of level `k` and `d` is
the square root of the index, form a dimension function with eigenvalue `d`.  All these dimensions
are at least one. -/
theorem isDimensionFunction_traceWeight {𝔄 : Type*} [Ring 𝔄] [StarRing 𝔄] [Algebra ℂ 𝔄]
    [StarModule ℂ 𝔄] (L : LambdaLattice 𝔄) (hL : L.IsStandard) :
    IsDimensionFunction L.principalGraph L.modulus L.traceWeight ∧ ∀ v, 1 ≤ L.traceWeight v := by
  have hG := L.isGraded_wgraph hL
  refine ⟨⟨hG.wt_base, L.traceWeight_pos, fun v => ?_⟩, hG.one_le_wt⟩
  have hfin : {w : L.PrincipalVertex | w.1 = v.1 + 1 ∨ v.1 = w.1 + 1}.Finite := by
    refine ((hG.finite_depth (v.1 + 1)).union (hG.finite_depth (v.1 - 1))).subset fun w hw => ?_
    rcases hw with h | h
    · exact Or.inl h
    · exact Or.inr (show w.1 = v.1 - 1 by omega)
  have he : ∑ w ∈ hfin.toFinset, (L.principalGraph.adj v w : ℝ) * L.traceWeight w =
      L.modulus * L.traceWeight v :=
    hG.eigen v hfin.toFinset fun w hw => hfin.mem_toFinset.2 hw
  rw [← he]
  refine hasSum_sum_of_ne_finset_zero fun w hw => ?_
  have h0 : L.principalGraph.adj v w = 0 := by
    rw [hfin.mem_toFinset] at hw
    simp only [Set.mem_ofPred_eq, not_or] at hw
    simp only [LambdaLattice.principalGraph, if_neg hw.1, if_neg hw.2]
  rw [h0, Nat.cast_zero, zero_mul]

/-- Link. On a finite bipartite graph the dimension functions with eigenvalue `δ > 0` are the
Perron–Frobenius vectors of the library with the value `1` at the distinguished vertex. -/
theorem isDimensionFunction_iff [Fintype V] (H : BipartiteMultigraph V) (b : V) (hδ : 0 < δ) :
    IsDimensionFunction ⟨H.adj, H.adj_comm, b⟩ δ dim ↔ H.IsPerronFrobenius δ dim ∧ dim b = 1 := by
  constructor
  · intro h
    exact ⟨⟨hδ, h.pos, fun v => sum_eq h v fun w _ => Finset.mem_univ w⟩, h.base⟩
  · rintro ⟨h, hb⟩
    exact ⟨hb, h.2.1, fun v => h.2.2 v ▸ hasSum_fintype _⟩

/-- Property. On a finite connected graph there is at most one dimension function, and its
eigenvalue is determined. -/
theorem unique [Finite V] (hG : G.IsConnected) {δ' : ℝ} {dim' : V → ℝ}
    (h : IsDimensionFunction G δ dim) (h' : IsDimensionFunction G δ' dim') :
    δ = δ' ∧ dim = dim' := by
  have := Fintype.ofFinite V
  have e1 : ∀ v, ∑ w, (G.adj v w : ℝ) * dim w = δ * dim v := fun v =>
    sum_eq h v fun w _ => Finset.mem_univ w
  have e2 : ∀ v, ∑ w, (G.adj v w : ℝ) * dim' w = δ' * dim' v := fun v =>
    sum_eq h' v fun w _ => Finset.mem_univ w
  -- the eigenvalues agree, because the adjacency matrix is symmetric
  have hδ : δ = δ' := by
    have h1 : ∑ v, δ * dim v * dim' v = ∑ v, δ' * dim' v * dim v := by
      simp only [← e1, ← e2, Finset.sum_mul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun v _ => Finset.sum_congr rfl fun w _ => ?_
      rw [G.adj_comm w v]
      ring
    have h2 : 0 < ∑ v, dim v * dim' v :=
      Finset.sum_pos (fun v _ => mul_pos (h.pos v) (h'.pos v)) ⟨G.base, Finset.mem_univ _⟩
    have h3 : δ * ∑ v, dim v * dim' v = δ' * ∑ v, dim v * dim' v := by
      rw [Finset.mul_sum, Finset.mul_sum]
      calc ∑ v, δ * (dim v * dim' v) = ∑ v, δ * dim v * dim' v := by simp only [mul_assoc]
        _ = ∑ v, δ' * (dim v * dim' v) := by
          rw [h1]
          exact Finset.sum_congr rfl fun v _ => by ring
    exact mul_right_cancel₀ h2.ne' h3
  refine ⟨hδ, ?_⟩
  -- at a vertex where the ratio is least, it is also least at the neighbours
  obtain ⟨v₀, -, hv₀⟩ := Finset.exists_min_image Finset.univ (fun v => dim v / dim' v)
    ⟨G.base, Finset.mem_univ _⟩
  set c := dim v₀ / dim' v₀ with hc
  have hle : ∀ v, 0 ≤ dim v - c * dim' v := fun v => by
    have := hv₀ v (Finset.mem_univ v)
    rw [le_div_iff₀ (h'.pos v)] at this
    linarith
  have hstep : ∀ v w, G.adj v w ≠ 0 → dim v - c * dim' v = 0 → dim w - c * dim' w = 0 := by
    intro v w hvw hv
    have h1 : ∑ w, (G.adj v w : ℝ) * (dim w - c * dim' w) = 0 := by
      have : ∀ w, (G.adj v w : ℝ) * (dim w - c * dim' w) =
          G.adj v w * dim w - c * (G.adj v w * dim' w) := fun w => by ring
      simp only [this, Finset.sum_sub_distrib, ← Finset.mul_sum, e1, e2, ← hδ]
      linear_combination δ * hv
    have h2 := (Finset.sum_eq_zero_iff_of_nonneg fun w _ =>
      mul_nonneg (Nat.cast_nonneg _) (hle w)).1 h1 w (Finset.mem_univ w)
    exact (mul_eq_zero.1 h2).resolve_left (Nat.cast_ne_zero.2 hvw)
  have hwalk : ∀ {v w} (_ : (SimpleGraph.fromRel fun v w => G.adj v w ≠ 0).Walk v w),
      dim v - c * dim' v = 0 → dim w - c * dim' w = 0 := by
    intro v w p
    induction p with
    | nil => exact id
    | cons hadj _ ih =>
      rw [SimpleGraph.fromRel_adj] at hadj
      exact fun hv => ih (hstep _ _ (hadj.2.elim id fun h => G.adj_comm _ _ ▸ h) hv)
  have hall : ∀ v, dim v - c * dim' v = 0 := by
    intro v
    obtain ⟨p⟩ := hG.preconnected v₀ v
    exact hwalk p (by rw [hc, div_mul_cancel₀ _ (h'.pos v₀).ne', sub_self])
  have hc1 : c = 1 := by
    have := hall G.base
    rw [h.base, h'.base] at this
    linarith
  funext v
  have := hall v
  rw [hc1] at this
  linarith

/-- The adjacency matrix of the diagram `A₃`. -/
theorem adj_dynkinThree (v w : Fin 3) :
    (dynkinTypeA 3).adj v w = ![![0, 1, 0], ![1, 0, 1], ![0, 1, 0]] v w := by
  fin_cases v <;> fin_cases w <;> rfl

/-- Example. The diagram `A₃` has the dimensions `1`, `√2`, `1`, with eigenvalue `√2`. -/
theorem isDimensionFunction_dynkinThree :
    IsDimensionFunction (V := Fin 3) (dynkinTypeA 3) √2 ![1, √2, 1] := by
  refine ⟨rfl, fun v => ?_, fun v => ?_⟩
  · fin_cases v <;> simp
  · have h : √2 * ![1, √2, 1] v = ∑ w : Fin 3, ((dynkinTypeA 3).adj v w : ℝ) * ![1, √2, 1] w := by
      simp only [adj_dynkinThree, Fin.sum_univ_three]
      fin_cases v <;> simp [one_add_one_eq_two]
    rw [h]
    exact hasSum_fintype _

/-- Non-example. The constant function is no dimension function of `A₃`, whatever the eigenvalue. -/
theorem not_isDimensionFunction_const :
    ¬ IsDimensionFunction (V := Fin 3) (dynkinTypeA 3) δ fun _ => 1 := by
  intro h
  have h0 := sum_eq h 0 fun w _ => Finset.mem_univ w
  have h1 := sum_eq h 1 fun w _ => Finset.mem_univ w
  simp only [adj_dynkinThree, Fin.sum_univ_three] at h0 h1
  simp at h0 h1
  linarith

/-- Non-example. Twice the dimension function of `A₃` is an eigenvector, but no dimension
function. -/
theorem not_isDimensionFunction_doubled :
    ¬ IsDimensionFunction (V := Fin 3) (dynkinTypeA 3) √2 ![2, 2 * √2, 2] := fun h => by
  have h0 : (2 : ℝ) = 1 := h.base
  norm_num at h0

/-- Non-example. The eigenvector `(1, 0, -1)` of `A₃` with the eigenvalue `0` is no dimension
function. -/
theorem not_isDimensionFunction_signed :
    ¬ IsDimensionFunction (V := Fin 3) (dynkinTypeA 3) 0 ![1, 0, -1] := fun h =>
  (h.pos 1).ne' rfl

/-- Example. On the infinite diagram `A_∞` there is a dimension function for every eigenvalue
`q + q⁻¹` with `q > 1`: the vertex `k` has the dimension
`(q ^ (k + 1) - q⁻¹ ^ (k + 1)) / (q - q⁻¹)`. So an infinite graph does not determine the
eigenvalue. -/
theorem isDimensionFunction_dynkinAInfty {q : ℝ} (hq : 1 < q) :
    IsDimensionFunction dynkinAInfty (q + q⁻¹)
      fun k => (q ^ (k + 1) - q⁻¹ ^ (k + 1)) / (q - q⁻¹) := by
  have hq0 : 0 < q := one_pos.trans hq
  have hq1 : q⁻¹ < 1 := inv_lt_one_of_one_lt₀ hq
  have hd : 0 < q - q⁻¹ := by linarith
  have hadj : ∀ k l : ℕ, dynkinAInfty.adj k l = if k + 1 = l ∨ l + 1 = k then 1 else 0 := by
    intro k l
    simp only [dynkinAInfty, ofSimpleGraph, SimpleGraph.adjMatrix_apply, SimpleGraph.fromRel_adj]
    congr 1
    exact propext ⟨fun h => h.2, fun h => ⟨by omega, h⟩⟩
  refine ⟨?_, fun k => ?_, fun k => ?_⟩
  · simp [dynkinAInfty, ofSimpleGraph, hd.ne']
  · exact div_pos (sub_pos.2 (pow_lt_pow_left₀ (by linarith) (inv_nonneg.2 hq0.le)
      (Nat.succ_ne_zero k))) hd
  · have hs : ∀ l ∉ ({k + 1, k - 1} : Finset ℕ), (dynkinAInfty.adj k l : ℝ) *
        ((q ^ (l + 1) - q⁻¹ ^ (l + 1)) / (q - q⁻¹)) = 0 := fun l hl => by
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hl
      rw [hadj, if_neg (by omega), Nat.cast_zero, zero_mul]
    suffices he : (q + q⁻¹) * ((q ^ (k + 1) - q⁻¹ ^ (k + 1)) / (q - q⁻¹)) =
        ∑ l ∈ ({k + 1, k - 1} : Finset ℕ), (dynkinAInfty.adj k l : ℝ) *
          ((q ^ (l + 1) - q⁻¹ ^ (l + 1)) / (q - q⁻¹)) by
      rw [he]
      exact hasSum_sum_of_ne_finset_zero hs
    rw [Finset.sum_pair (by omega), hadj, hadj, if_pos (Or.inl rfl)]
    rcases k with _ | k
    · rw [if_neg (by omega), Nat.cast_zero, zero_mul, add_zero, Nat.cast_one, one_mul,
        ← mul_div_assoc]
      congr 1
      ring
    · rw [if_pos (Or.inr (by omega))]
      simp only [Nat.add_sub_cancel, Nat.cast_one, one_mul]
      have h1 : q * q⁻¹ = 1 := mul_inv_cancel₀ hq0.ne'
      rw [← add_div, ← mul_div_assoc]
      congr 1
      linear_combination (q ^ (k + 1) - q⁻¹ ^ (k + 1)) * h1

end Published2.PrincipalGraph.DimensionFunctionSanity
