import Canon.Lemmas.Checks.PlanarAlgebra.LargestEigenvalue
import Canon.Lemmas.Links2.Paragroup.EssentialPath
import Canon.Lemmas.Links2.Paragroup.SimpleEdges
import Canon.Lemmas.SmallIndexSubfactors.GHJ.Connection
import Canon.Published2.Paragroup.GHJ
import Mathlib.Combinatorics.SimpleGraph.Hasse

/-!
# Tests for the four graphs of Goodman, de la Harpe and Jones

The vertical edges are counted for the end of a path and for the end of a long arm of `E₆`. The
weights of the four graphs satisfy the Perron–Frobenius condition for every vertex of every Dynkin
diagram. For `E₆` the index is `3 + √3`, and the four graphs carry a biunitary connection.
-/

namespace Published2.Paragroup.GHJSanity

open Polynomial Polynomial.Chebyshev

variable {V : Type} [Fintype V] [DecidableEq V] (G : BipartiteMultigraph V)

/-! ### The vertical edges -/

variable {G} in
/-- The numbers of vertical edges are determined by a recursion, the fusion rules with `V_1`: the
objects in `V_1 ⊗ V_(k+1) ⊗ M_a` are those in `V_(k+2) ⊗ M_a` and those in `V_k ⊗ M_a`. -/
theorem card_edge_eq {n : ℕ} {a : V} {μ : V → ℝ} (hμ : IsDynkinWeight G n μ) {t : ℕ → V → ℕ}
    (h0 : ∀ b, t 0 b = if a = b then 1 else 0) (h1 : ∀ b, t 1 b = G.adj a b)
    (h : ∀ k, k + 2 ≤ n → ∀ b, t (k + 2) b + t k b = ∑ c, t (k + 1) c * G.adj c b) (k : Fin n)
    (b : V) : Fintype.card ((ghjSquare G n a μ hμ).Edge k b) = t k b :=
  (Fintype.card_fin _).trans (EssentialPath.finrank_eq hμ.2.1 hμ.2.2.1
    (fun _ hj => (EssentialPath.eval_two_mul_cos_pos hj).ne') le_rfl h0 h1 h k.isLt.le b)

/-- The path with `n` vertices. -/
def path (n : ℕ) : BipartiteMultigraph (Fin n) where
  adj i j := if i.val + 1 = j.val ∨ j.val + 1 = i.val then 1 else 0
  adj_comm i j := if_congr Or.comm rfl rfl
  side i := i.val % 2 = 0
  side_ne i j h := by
    have : i.val + 1 = j.val ∨ j.val + 1 = i.val := by_contra fun hn => h (if_neg hn)
    simp only [ne_eq, decide_eq_decide]
    omega

/-- The end of a path gives the identity: there is one vertical edge at each vertex. -/
theorem card_edge_path {n : ℕ} {μ : Fin (n + 1) → ℝ} (hμ : IsDynkinWeight (path (n + 1)) (n + 1) μ)
    (k j : Fin (n + 1)) : Fintype.card ((ghjSquare (path (n + 1)) (n + 1) 0 μ hμ).Edge k j) =
      if k = j then 1 else 0 := by
  refine (card_edge_eq hμ (t := fun k j => if k = j.val then 1 else 0) ?_ ?_ ?_ k j).trans
    (if_congr Fin.ext_iff.symm rfl rfl)
  · exact fun b => if_congr (by rw [Fin.ext_iff]; rfl) rfl rfl
  · intro b
    simp [path, eq_comm]
  · intro k hk b
    rw [Finset.sum_eq_single ⟨k + 1, by omega⟩]
    · simp [path]
      split_ifs <;> omega
    · intro c _ hc
      rw [if_neg fun h => hc (Fin.ext h.symm), zero_mul]
    · exact fun h => absurd (Finset.mem_univ _) h

/-- The Dynkin diagram `E₆`: the path `0 - 1 - 2 - 3 - 4` and the vertex `5`, joined to `2`. -/
def treeSix : BipartiteMultigraph (Fin 6) where
  adj := ![![0, 1, 0, 0, 0, 0], ![1, 0, 1, 0, 0, 0], ![0, 1, 0, 1, 0, 1], ![0, 0, 1, 0, 1, 0],
    ![0, 0, 0, 1, 0, 0], ![0, 0, 1, 0, 0, 0]]
  adj_comm := by decide
  side := ![true, false, true, false, true, false]
  side_ne := by decide

/-- The numbers of vertical edges of `E₆` at the end of a long arm. -/
def tableSix : ℕ → Fin 6 → ℕ
  | 0 => ![1, 0, 0, 0, 0, 0]
  | 1 => ![0, 1, 0, 0, 0, 0]
  | 2 => ![0, 0, 1, 0, 0, 0]
  | 3 => ![0, 0, 0, 1, 0, 1]
  | 4 => ![0, 0, 1, 0, 1, 0]
  | 5 => ![0, 1, 0, 1, 0, 0]
  | 6 => ![1, 0, 1, 0, 0, 0]
  | 7 => ![0, 1, 0, 0, 0, 1]
  | 8 => ![0, 0, 1, 0, 0, 0]
  | 9 => ![0, 0, 0, 1, 0, 0]
  | 10 => ![0, 0, 0, 0, 1, 0]
  | _ => 0

theorem tableSix_add_two (k : ℕ) (hk : k + 2 ≤ 11) (b : Fin 6) :
    tableSix (k + 2) b + tableSix k b = ∑ c, tableSix (k + 1) c * treeSix.adj c b := by
  have : ∀ k < 10, ∀ b, tableSix (k + 2) b + tableSix k b =
      ∑ c, tableSix (k + 1) c * treeSix.adj c b := by decide
  exact this k (by omega) b

/-! ### The weights -/

/-- The Christoffel–Darboux formula for the polynomials `S_k`. -/
theorem sum_eval_mul (β : ℝ) (n : ℕ) :
    (C β - X) * ∑ k ∈ Finset.range n, C ((S ℝ k).eval β) * S ℝ k =
      C ((S ℝ n).eval β) * S ℝ (n - 1) - C ((S ℝ (n - 1)).eval β) * S ℝ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    have h1 : ((n + 1 : ℕ) : ℤ) - 1 = n := by push_cast; ring
    have h2 : ((n + 1 : ℕ) : ℤ) = n + 1 := by push_cast; ring
    rw [Finset.sum_range_succ, mul_add, ih, h1, h2, S_add_one, eval_sub, eval_mul, eval_X,
      Polynomial.C_sub, Polynomial.C_mul]
    ring

/-- The matrix of the numbers of essential paths, with real entries. -/
theorem aeval_real (k : ℕ) (a b : V) :
    aeval (Matrix.of fun v w => (G.adj v w : ℝ)) (S ℝ k) a b =
      (aeval (Matrix.of fun v w => (G.adj v w : ℤ)) (S ℤ k) a b : ℤ) := by
  induction k using Nat.twoStepInduction generalizing b with
  | zero => simp [Matrix.one_apply]
  | one => simp
  | more k ih ih' =>
    rw [Nat.cast_add, Nat.cast_two, S_add_two, S_add_two, mul_comm, mul_comm X, map_sub, map_sub,
      map_mul, map_mul, aeval_X, aeval_X, Matrix.sub_apply, Matrix.sub_apply, Matrix.mul_apply,
      Matrix.mul_apply, ih]
    push_cast at ih' ⊢
    simp [ih']

/-- The Perron–Frobenius eigenvector is an eigenvector of the numbers of essential paths. -/
theorem sum_aeval_mul {β : ℝ} {μ : V → ℝ} (h : G.IsPerronFrobenius β μ) (k : ℕ) (a : V) :
    ∑ b, aeval (Matrix.of fun v w => (G.adj v w : ℝ)) (S ℝ k) a b * μ b =
      (S ℝ k).eval β * μ a := by
  induction k using Nat.twoStepInduction generalizing a with
  | zero => simp [Matrix.one_apply]
  | one => simpa using h.2.2 a
  | more k ih ih' =>
    rw [Nat.cast_add, Nat.cast_two, S_add_two, map_sub, map_mul, aeval_X, eval_sub, eval_mul,
      eval_X]
    push_cast at ih'
    simp only [Matrix.sub_apply, Matrix.mul_apply, sub_mul, Finset.sum_sub_distrib, ih,
      Finset.sum_mul, Matrix.of_apply]
    rw [Finset.sum_comm]
    simp only [mul_assoc, ← Finset.mul_sum, ih']
    simp only [mul_left_comm _ (eval β _), ← Finset.mul_sum, h.2.2]

variable {G}

/-- The sum over all lengths of the numbers of essential paths, weighted by the quantum numbers. -/
theorem sum_eval_mul_aeval (hc : G.simpleGraph.Connected) {β : ℝ} {μ : V → ℝ}
    (h : G.IsPerronFrobenius β μ) {n : ℕ} (hβ : (S ℝ n).eval β = 0) {a : V}
    (h0 : ∀ b, aeval (Matrix.of fun v w => (G.adj v w : ℝ)) (S ℝ n) a b = 0)
    (hμ : ∑ v, μ v ^ 2 = ∑ k ∈ Finset.range n, (S ℝ k).eval β ^ 2) (b : V) :
    ∑ k ∈ Finset.range n, (S ℝ k).eval β *
      aeval (Matrix.of fun v w => (G.adj v w : ℝ)) (S ℝ k) a b = μ a * μ b := by
  set A : Matrix V V ℝ := Matrix.of fun v w => (G.adj v w : ℝ)
  set P := ∑ k ∈ Finset.range n, Polynomial.C ((S ℝ k).eval β) * S ℝ k
  have h1 (b : V) : β * aeval A P a b = (aeval A P * A) a b := by
    have h2 := congrFun₂ (congrArg (aeval A) (sum_eval_mul β n)) a b
    rw [hβ, Polynomial.C_0, zero_mul, zero_sub, ← neg_mul, ← Polynomial.C_neg, ← smul_eq_C_mul,
      map_smul, Matrix.smul_apply, h0, smul_zero, mul_comm, map_mul, map_sub, Polynomial.aeval_C,
      aeval_X, mul_sub, Matrix.sub_apply, sub_eq_zero, Algebra.algebraMap_eq_smul_one,
      mul_smul_comm, mul_one, Matrix.smul_apply, smul_eq_mul] at h2
    exact h2
  have h2 (b : V) : aeval A P a b =
      ∑ k ∈ Finset.range n, (S ℝ k).eval β * aeval A (S ℝ k) a b := by
    rw [map_sum, Matrix.sum_apply]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [← smul_eq_C_mul, map_smul, Matrix.smul_apply, smul_eq_mul]
  obtain ⟨c, hc⟩ := Checks.PerronFrobeniusPair.eq_smul_of_largest hc h (lam := aeval A P a)
    fun b => by
      rw [h1, Matrix.mul_apply]
      exact Finset.sum_congr rfl fun w _ => (congrArg (fun n : ℕ => (n : ℝ) * aeval A P a w)
        (G.adj_comm b w)).trans (mul_comm _ _)
  have h4 : ∑ b, aeval A P a b * μ b = (∑ v, μ v ^ 2) * μ a := by
    rw [hμ, Finset.sum_mul]
    simp only [h2, Finset.sum_mul, mul_assoc]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [← Finset.mul_sum, sum_aeval_mul G h, sq, mul_assoc]
  have h5 : 0 < ∑ v, μ v ^ 2 :=
    Finset.sum_pos (fun v _ => pow_pos (h.2.1 v) 2) ⟨b, Finset.mem_univ b⟩
  have h6 : c = μ a := by
    refine mul_left_cancel₀ h5.ne' (Eq.trans ?_ h4)
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun v _ => ?_
    rw [congrFun hc v, Pi.smul_apply, smul_eq_mul]
    ring
  rw [← h6, ← h2]
  exact congrFun hc b

omit [DecidableEq V] in
/-- The eigenvalue of `Aₙ` is positive if `n > 1`. -/
theorem isPerronFrobenius_of_isDynkinWeight {n : ℕ} (hn : 1 < n) {μ : V → ℝ}
    (hμ : IsDynkinWeight G n μ) : G.IsPerronFrobenius (2 * Real.cos (Real.pi / (n + 1))) μ := by
  refine ⟨mul_pos two_pos (Real.cos_pos_of_mem_Ioo ⟨?_, ?_⟩), hμ.2.1, hμ.2.2.1⟩
  · linarith [Real.pi_pos, div_pos Real.pi_pos (show (0 : ℝ) < n + 1 by positivity)]
  · exact div_lt_div_of_pos_left Real.pi_pos two_pos (by exact_mod_cast Nat.succ_lt_succ hn)

/-- The quantum numbers are the scaled Perron–Frobenius eigenvector of `Aₙ`. -/
theorem isDynkinWeight_of_adj {n : ℕ} (hn : 0 < n) {G : BipartiteMultigraph (Fin n)}
    (hG : ∀ i j, G.adj i j = if i.val + 1 = j.val ∨ j.val + 1 = i.val then 1 else 0) :
    IsDynkinWeight G n fun k =>
      Real.sin ((k + 1) * Real.pi / (n + 1)) / Real.sin (Real.pi / (n + 1)) := by
  have hc : G.simpleGraph = SimpleGraph.pathGraph n := by
    ext i j
    rw [SimpleGraph.pathGraph_adj]
    change G.adj i j ≠ 0 ↔ _
    simp only [hG, ne_eq, ite_eq_right_iff, one_ne_zero, imp_false, not_not]
  refine ⟨?_, fun k => ?_, fun i => ?_, rfl⟩
  · obtain ⟨m, rfl⟩ := Nat.exists_eq_add_one.2 hn
    exact hc ▸ SimpleGraph.pathGraph_connected m
  · have hk : (k : ℝ) + 1 < n + 1 := by exact_mod_cast Nat.succ_lt_succ k.isLt
    have h (x : ℝ) (h0 : 0 < x) (h1 : x < n + 1) : 0 < Real.sin (x * Real.pi / (n + 1)) :=
      Real.sin_pos_of_pos_of_lt_pi (by positivity) ((div_lt_iff₀ (by positivity)).2
        (by rw [mul_comm]; exact mul_lt_mul_of_pos_left h1 Real.pi_pos))
    exact div_pos (h _ (by positivity) hk)
      (by simpa using h 1 one_pos (by linarith [(Nat.cast_nonneg k.val : (0 : ℝ) ≤ k.val)]))
  · simp only [← EssentialPath.eval_two_mul_cos hn]
    set β := 2 * Real.cos (Real.pi / (n + 1)) with hβ
    have h1 (j : Fin n) : (G.adj i j : ℝ) * (S ℝ (j : ℕ)).eval β =
        (if i.val + 1 = j then (S ℝ (j : ℕ)).eval β else 0) +
          if j.val + 1 = i then (S ℝ (j : ℕ)).eval β else 0 := by
      rw [hG]
      split_ifs <;> first | omega | simp
    rw [Finset.sum_congr rfl fun j _ => h1 j, Finset.sum_add_distrib,
      Fin.sum_univ_eq_sum_range (fun j => if i.val + 1 = j then (S ℝ (j : ℕ)).eval β else 0),
      Fin.sum_univ_eq_sum_range (fun j => if j + 1 = i.val then (S ℝ (j : ℕ)).eval β else 0),
      Finset.sum_ite_eq]
    have h2 : (if i.val + 1 ∈ Finset.range n then (S ℝ (i.val + 1 : ℕ)).eval β else 0) =
        (S ℝ (i.val + 1 : ℕ)).eval β := by
      rw [ite_eq_left_iff, Finset.mem_range]
      intro h3
      rw [show i.val + 1 = n by omega, EssentialPath.eval_two_mul_cos_self hn]
    have h3 : (∑ j ∈ Finset.range n, if j + 1 = i.val then (S ℝ (j : ℕ)).eval β else 0) =
        (S ℝ (i.val - 1 : ℤ)).eval β := by
      obtain ⟨i, hi⟩ := i
      cases i with
      | zero => simp
      | succ i =>
        simp only [Nat.add_right_cancel_iff]
        rw [Finset.sum_ite_eq', if_pos (Finset.mem_range.2 (by omega))]
        push_cast
        rw [add_sub_cancel_right]
    rw [h2, h3, Nat.cast_add, Nat.cast_one, S_add_one, eval_sub, eval_mul, eval_X, sub_add_cancel]

omit [DecidableEq V] in
/-- The Coxeter number and the scaled Perron–Frobenius eigenvector are determined by the graph. -/
theorem isDynkinWeight_unique {n n' : ℕ} (hn : 1 < n) {μ μ' : V → ℝ} (h : IsDynkinWeight G n μ)
    (h' : IsDynkinWeight G n' μ') : n = n' ∧ μ = μ' := by
  have : Nonempty V := h.1.nonempty
  have h0 : 0 < ∑ v, μ v * μ' v :=
    Finset.sum_pos (fun v _ => mul_pos (h.2.1 v) (h'.2.1 v)) Finset.univ_nonempty
  have h1 : Real.cos (Real.pi / (n + 1)) = Real.cos (Real.pi / (n' + 1)) := by
    refine mul_right_cancel₀ h0.ne' (mul_left_cancel₀ two_ne_zero ?_)
    have e1 := Finset.sum_congr (s₁ := Finset.univ) rfl fun v _ =>
      congrArg (· * μ' v) (h.2.2.1 v)
    have e2 := Finset.sum_congr (s₁ := Finset.univ) rfl fun v _ =>
      congrArg (μ v * ·) (h'.2.2.1 v)
    simp only [Finset.sum_mul, Finset.mul_sum] at e1 e2 ⊢
    rw [Finset.sum_comm] at e1
    have e3 : ∑ v, ∑ w, (G.adj w v : ℝ) * μ v * μ' w = ∑ v, ∑ w, μ v * ((G.adj v w : ℝ) * μ' w) :=
      Finset.sum_congr rfl fun v _ => Finset.sum_congr rfl fun w _ => by
        rw [G.adj_comm w v]
        ring
    rw [e3, e2] at e1
    refine Eq.trans ?_ (e1.symm.trans ?_)
    all_goals exact Finset.sum_congr rfl fun v _ => by ring
  have hmem (m : ℕ) : Real.pi / (m + 1) ∈ Set.Icc 0 Real.pi :=
    ⟨by positivity, div_le_self Real.pi_pos.le (by linarith [(Nat.cast_nonneg m : (0 : ℝ) ≤ m)])⟩
  have h2 : n = n' := by
    have h3 := Real.injOn_cos (hmem n) (hmem n') h1
    rw [div_eq_div_iff (by positivity) (by positivity)] at h3
    have h4 := mul_left_cancel₀ Real.pi_pos.ne' h3
    exact_mod_cast (add_right_cancel h4).symm
  subst h2
  obtain ⟨c, rfl⟩ := Checks.PerronFrobeniusPair.eq_smul_of_largest h.1
    (isPerronFrobenius_of_isDynkinWeight hn h) h'.2.2.1
  obtain ⟨v⟩ := this
  have hc : 0 < c := pos_of_mul_pos_left (h'.2.1 v) (h.2.1 v).le
  have h3 : ∑ v, μ v ^ 2 = c ^ 2 * ∑ v, μ v ^ 2 := by
    rw [Finset.mul_sum, h.2.2.2, ← h'.2.2.2]
    exact Finset.sum_congr rfl fun v _ => mul_pow _ _ _
  have h4 : 0 < ∑ v, μ v ^ 2 :=
    Finset.sum_pos (fun v _ => pow_pos (h.2.1 v) 2) ⟨v, Finset.mem_univ v⟩
  have h5 : c = 1 := by
    refine (pow_eq_one_iff_of_nonneg hc.le two_ne_zero).1 (mul_right_cancel₀ h4.ne' ?_)
    rw [← h3, one_mul]
  exact ⟨rfl, by rw [h5, one_smul]⟩

/-- Arbitrary weights are not allowed: a single edge has the Coxeter number `3` and equal
weights. -/
theorem not_isDynkinWeight_edge : ¬ IsDynkinWeight (path 2) 7 ![1, 5] := by
  intro h
  have h0 := h.2.2.1 0
  have h1 := h.2.2.1 1
  simp [path, Fin.sum_univ_two] at h0 h1
  linarith

omit [DecidableEq V] in
/-- The weights satisfy the Perron–Frobenius condition. The vertical eigenvalue is the weight of the
chosen vertex. -/
theorem isPerronFrobenius_ghjSquare {n : ℕ} (hn : 1 < n) {a : V} {μ : V → ℝ}
    (hμ : IsDynkinWeight G n μ) :
    (ghjSquare G n a μ hμ).IsPerronFrobenius (2 * Real.cos (Real.pi / (n + 1))) (μ a) := by
  classical
  have hn' : 0 < n := by omega
  have h := isPerronFrobenius_of_isDynkinWeight hn hμ
  set β := 2 * Real.cos (Real.pi / (n + 1)) with hβ
  have hw (k : Fin n) : (ghjSquare G n a μ hμ).upperWeight k = (S ℝ (k : ℕ)).eval β :=
    (EssentialPath.eval_two_mul_cos hn' k).symm
  have hend : (S ℝ (n : ℕ)).eval β = 0 := EssentialPath.eval_two_mul_cos_self hn'
  have hS (j : ℕ) (hj : j < n) : (S ℝ j).eval β ≠ 0 := (EssentialPath.eval_two_mul_cos_pos hj).ne'
  have hcard (k : Fin n) (b : V) : (Fintype.card ((ghjSquare G n a μ hμ).Edge k b) : ℝ) =
      aeval (Matrix.of fun v w => (G.adj v w : ℝ)) (S ℝ (k : ℕ)) a b := by
    rw [aeval_real, ← EssentialPath.finrank_eq_aeval hμ.2.1 hμ.2.2.1 hS k.isLt.le]
    exact congrArg Nat.cast (Fintype.card_fin _)
  refine ⟨isPerronFrobenius_of_isDynkinWeight hn (isDynkinWeight_of_adj hn' fun _ _ => rfl), h,
    fun k => ?_, fun b => ?_⟩
  · simp only [hcard, hw]
    rw [mul_comm]
    exact sum_aeval_mul G h k a
  · simp only [hcard, hw]
    have h1 (b : V) : aeval (Matrix.of fun v w => (G.adj v w : ℝ)) (S ℝ n) a b = 0 := by
      rw [aeval_real, ← EssentialPath.finrank_eq_aeval hμ.2.1 hμ.2.2.1 hS le_rfl,
        EssentialPath.essentialPaths_eq_bot hμ.2.1 hμ.2.2.1 hS hend le_rfl, finrank_bot]
      simp
    refine Eq.trans ?_ (sum_eval_mul_aeval hμ.1 h hend h1 ?_ b)
    · rw [← Fin.sum_univ_eq_sum_range
        fun k => (S ℝ k).eval β * aeval (Matrix.of fun v w => (G.adj v w : ℝ)) (S ℝ k) a b]
      exact Finset.sum_congr rfl fun k _ => mul_comm _ _
    · rw [hμ.2.2.2, ← Fin.sum_univ_eq_sum_range fun k => (S ℝ k).eval β ^ 2]
      exact Finset.sum_congr rfl fun k _ => by
        rw [EssentialPath.eval_two_mul_cos hn']

/-! ### The subfactor of index `3 + √3` -/

theorem isConnected_treeSix : treeSix.simpleGraph.Connected := by
  have h (a b : Fin 6) (hab : treeSix.adj a b ≠ 0) : treeSix.simpleGraph.Reachable a b :=
    SimpleGraph.Adj.reachable hab
  have h2 (b : Fin 6) : treeSix.simpleGraph.Reachable 2 b := by
    fin_cases b
    · exact (h 2 1 (by decide)).trans (h 1 0 (by decide))
    · exact h 2 1 (by decide)
    · rfl
    · exact h 2 3 (by decide)
    · exact (h 2 3 (by decide)).trans (h 3 4 (by decide))
    · exact h 2 5 (by decide)
  exact ⟨fun a b => (h2 a).symm.trans (h2 b)⟩

/-- The common eigenvalue of `A₁₁` and `E₆`. -/
noncomputable def valueSix : ℝ := 2 * Real.cos (Real.pi / 12)

theorem valueSix_pos : 0 < valueSix := by
  have := Real.pi_pos
  exact mul_pos two_pos (Real.cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩)

theorem valueSix_sq : valueSix ^ 2 = 2 + √3 := by
  rw [valueSix, mul_pow, Real.cos_sq, show 2 * (Real.pi / 12) = Real.pi / 6 by ring,
    Real.cos_pi_div_six]
  ring

theorem valueSix_mul_sqrt_two : valueSix * √2 = 1 + √3 := by
  have := valueSix_pos
  refine (sq_eq_sq₀ (by positivity) (by positivity)).1 ?_
  rw [mul_pow, valueSix_sq, Real.sq_sqrt zero_le_two, add_sq, Real.sq_sqrt (by norm_num)]
  ring

theorem valueSix_mul_sub_one : valueSix * (√3 - 1) = √2 := by
  refine mul_left_cancel₀ (Real.sqrt_pos.2 two_pos).ne' ?_
  linear_combination (√3 - 1) * valueSix_mul_sqrt_two +
    Real.sq_sqrt (show (0 : ℝ) ≤ 3 by norm_num) - Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num)

/-- The weights of `E₆`. The first one is the square root of the index. -/
noncomputable def weightSix : Fin 6 → ℝ :=
  √(3 + √3) • ![1, valueSix, 1 + √3, valueSix, 1, √2]

theorem weightSix_pos (v : Fin 6) : 0 < weightSix v := by
  have := valueSix_pos
  fin_cases v <;> simp [weightSix] <;> positivity

/-- The weights of `A₁₁`. -/
noncomputable def quantumSix : Fin 11 → ℝ :=
  ![1, valueSix, 1 + √3, √3 * valueSix, 2 + √3, 2 * valueSix, 2 + √3, √3 * valueSix, 1 + √3,
    valueSix, 1]

theorem sin_div_sin_eq (k : Fin 11) :
    Real.sin ((k + 1) * Real.pi / ((11 : ℕ) + 1)) / Real.sin (Real.pi / ((11 : ℕ) + 1)) =
      quantumSix k := by
  have h3 : √3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hs : Real.sin ((k + 1) * Real.pi / ((11 : ℕ) + 1)) / Real.sin (Real.pi / ((11 : ℕ) + 1)) =
      (S ℝ (k : ℕ)).eval valueSix := by
    rw [valueSix, show (12 : ℝ) = (11 : ℕ) + 1 by norm_num]
    exact (EssentialPath.eval_two_mul_cos (n := 11) (by decide) k).symm
  have h6 (k : ℕ) : (S ℝ (k + 2 : ℕ)).eval valueSix =
      valueSix * (S ℝ (k + 1 : ℕ)).eval valueSix - (S ℝ k).eval valueSix := by
    rw [Nat.cast_add, Nat.cast_two, S_add_two, eval_sub, eval_mul, eval_X, Nat.cast_succ]
  have e0 : (S ℝ (0 : ℕ)).eval valueSix = 1 := by simp
  have e1 : (S ℝ (1 : ℕ)).eval valueSix = valueSix := by simp
  have e2 : (S ℝ (2 : ℕ)).eval valueSix = 1 + √3 := by
    rw [h6 0, e0, e1]; linear_combination valueSix_sq
  have e3 : (S ℝ (3 : ℕ)).eval valueSix = √3 * valueSix := by rw [h6 1, e1, e2]; ring
  have e4 : (S ℝ (4 : ℕ)).eval valueSix = 2 + √3 := by
    rw [h6 2, e2, e3]; linear_combination √3 * valueSix_sq + h3
  have e5 : (S ℝ (5 : ℕ)).eval valueSix = 2 * valueSix := by rw [h6 3, e3, e4]; ring
  have e6 : (S ℝ (6 : ℕ)).eval valueSix = 2 + √3 := by
    rw [h6 4, e4, e5]; linear_combination 2 * valueSix_sq
  have e7 : (S ℝ (7 : ℕ)).eval valueSix = √3 * valueSix := by rw [h6 5, e5, e6]; ring
  have e8 : (S ℝ (8 : ℕ)).eval valueSix = 1 + √3 := by
    rw [h6 6, e6, e7]; linear_combination √3 * valueSix_sq + h3
  have e9 : (S ℝ (9 : ℕ)).eval valueSix = valueSix := by rw [h6 7, e7, e8]; ring
  have e10 : (S ℝ (10 : ℕ)).eval valueSix = 1 := by
    rw [h6 8, e8, e9]; linear_combination valueSix_sq
  rw [hs]
  fin_cases k
  exacts [e0, e1, e2, e3, e4, e5, e6, e7, e8, e9, e10]

/-- The Coxeter number of `E₆` is `12`. -/
theorem isDynkinWeight_weightSix : IsDynkinWeight treeSix 11 weightSix := by
  have h3 : √3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have h2 : √2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hd : √(3 + √3) ^ 2 = 3 + √3 := Real.sq_sqrt (by positivity)
  refine ⟨isConnected_treeSix, weightSix_pos, fun v => ?_, ?_⟩
  · rw [show ((11 : ℕ) : ℝ) + 1 = 12 by norm_num]
    change _ = valueSix * _
    fin_cases v <;> simp [Fin.sum_univ_six, treeSix, weightSix]
    · ring
    · linear_combination (-√(3 + √3)) * valueSix_sq
    · linear_combination (-√(3 + √3)) * valueSix_mul_sub_one
    · linear_combination (-√(3 + √3)) * valueSix_sq
    · ring
    · linear_combination (-√(3 + √3)) * valueSix_mul_sqrt_two
  · refine Eq.trans ?_ (Finset.sum_congr rfl fun k _ => congrArg (· ^ 2) (sin_div_sin_eq k).symm)
    simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, Matrix.cons_val_zero, Matrix.cons_val_succ,
      weightSix, quantumSix, Pi.smul_apply, smul_eq_mul, add_zero]
    linear_combination (2 + 2 * valueSix ^ 2 + (1 + √3) ^ 2 + √2 ^ 2) * hd +
      (2 * (3 + √3) - 6 - 2 * √3 ^ 2) * valueSix_sq + (3 + √3) * h2 - (1 + √3) * h3

/-- The four graphs of `E₆` and the end of a long arm. -/
noncomputable abbrev squareSix : FourGraphs (Fin 11) (Fin 6) :=
  ghjSquare treeSix 11 0 weightSix isDynkinWeight_weightSix

theorem upperWeight_squareSix (k : Fin 11) : squareSix.upperWeight k = quantumSix k :=
  sin_div_sin_eq k

/-- The end of a long arm of `E₆` gives a subfactor of index `3 + √3`. -/
theorem isPerronFrobenius_squareSix : squareSix.IsPerronFrobenius valueSix √(3 + √3) := by
  have key := isPerronFrobenius_ghjSquare (n := 11) (by decide) (a := 0) isDynkinWeight_weightSix
  rwa [show ((11 : ℕ) : ℝ) + 1 = 12 by norm_num, show weightSix 0 = √(3 + √3) by simp [weightSix]]
    at key

/-! ### The connection of `E₆` -/

open SmallIndexSubfactors.GHJ
open scoped ComplexConjugate

/-- The vertical edge from a vertex of the path to a vertex of `E₆`. -/
def edgeSix (k : Fin 11) (b : Fin 6) : Fin 16 :=
  ((List.finRange 16).find? fun i => upper i = k ∧ lower i = b).getD 0

theorem edgeSix_upper_lower : ∀ i, edgeSix (upper i) (lower i) = i := by decide

theorem tableSix_eq : ∀ (k : Fin 11) (b : Fin 6), tableSix k b =
    if upper (edgeSix k b) = k ∧ lower (edgeSix k b) = b then 1 else 0 := by decide

/-- A sum over the vertical edges that end at `d`. -/
theorem sum_lower (F : Fin 16 → ℂ) (d : Fin 6) :
    ∑ b : Fin 11, (tableSix b d : ℂ) * F (edgeSix b d) = ∑ e, if lower e = d then F e else 0 := by
  rw [← Finset.sum_fiberwise Finset.univ upper]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [tableSix_eq]
  split_ifs with h
  · rw [Finset.sum_eq_single (edgeSix b d)]
    · simp [h.2]
    · intro e he hne
      rw [if_neg]
      rintro rfl
      obtain rfl := (Finset.mem_filter.1 he).2
      exact hne (edgeSix_upper_lower e).symm
    · intro hn
      refine absurd ?_ hn
      exact Finset.mem_filter.2 ⟨Finset.mem_univ _, h.1⟩
  · rw [Nat.cast_zero, zero_mul, Finset.sum_eq_zero]
    intro e he
    rw [if_neg]
    rintro rfl
    obtain rfl := (Finset.mem_filter.1 he).2
    exact h (by rw [edgeSix_upper_lower]; exact ⟨rfl, rfl⟩)

/-- A sum over the vertical edges that start at `a`. -/
theorem sum_upper (F : Fin 16 → ℂ) (a : Fin 11) :
    ∑ c : Fin 6, (tableSix a c : ℂ) * F (edgeSix a c) = ∑ e, if upper e = a then F e else 0 := by
  rw [← Finset.sum_fiberwise Finset.univ lower]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [tableSix_eq]
  split_ifs with h
  · rw [Finset.sum_eq_single (edgeSix a c)]
    · simp [h.1]
    · intro e he hne
      rw [if_neg]
      rintro rfl
      obtain rfl := (Finset.mem_filter.1 he).2
      exact hne (edgeSix_upper_lower e).symm
    · intro hn
      refine absurd ?_ hn
      exact Finset.mem_filter.2 ⟨Finset.mem_univ _, h.2⟩
  · rw [Nat.cast_zero, zero_mul, Finset.sum_eq_zero]
    intro e he
    rw [if_neg]
    rintro rfl
    obtain rfl := (Finset.mem_filter.1 he).2
    exact h (by rw [edgeSix_upper_lower]; exact ⟨rfl, rfl⟩)

theorem card_edge_squareSix (k : Fin 11) (b : Fin 6) :
    Fintype.card (squareSix.Edge k b) = tableSix k b :=
  card_edge_eq isDynkinWeight_weightSix (by decide) (by decide) tableSix_add_two k b

theorem isSimple_squareSix : squareSix.IsSimple where
  upper i j := by
    change (if i.val + 1 = j.val ∨ j.val + 1 = i.val then 1 else 0) ≤ 1
    split_ifs <;> omega
  lower := (by decide : ∀ a b, treeSix.adj a b ≤ 1)
  vertical k b := by
    rw [card_edge_squareSix, tableSix_eq]
    split_ifs <;> omega

theorem eigenvalue_eq : eigenvalue = valueSix := by
  refine (sq_eq_sq₀ eigenvalue_pos.le valueSix_pos.le).1 ?_
  rw [sq_eigenvalue, valueSix_sq, value_apply]
  norm_num

theorem source_μ (k : Fin 11) : source.μ k = squareSix.upperWeight k := by
  rw [upperWeight_squareSix]
  change value (sourceWeight k) * (if sourceStart k then 1 else eigenvalue) = quantumSix k
  rw [eigenvalue_eq, value_apply]
  fin_cases k <;> simp [sourceWeight, sourceStart, quantumSix]

theorem target_μ (b : Fin 6) : target.μ b = weightSix b := by
  have h : dimension = √(3 + √3) := by
    rw [dimension, value_apply]
    norm_num
  change dimension * (value (targetWeight b) * if targetStart b then 1 else eigenvalue) = _
  rw [eigenvalue_eq, value_apply, h, weightSix, Pi.smul_apply, smul_eq_mul]
  congr 1
  fin_cases b <;> simp [targetWeight, targetStart]
  linear_combination valueSix_mul_sub_one

theorem edgeSix_spec {k : Fin 11} {b : Fin 6} (h : tableSix k b ≠ 0) :
    upper (edgeSix k b) = k ∧ lower (edgeSix k b) = b := by
  rw [tableSix_eq] at h
  exact by_contra fun hn => h (if_neg hn)

theorem upper_adj_squareSix (a b : Fin 11) :
    squareSix.upper.adj a b = if sourceAdj a b then 1 else 0 := by
  change (if a.val + 1 = b.val ∨ b.val + 1 = a.val then 1 else 0) = _
  simp [sourceAdj]

theorem treeSix_adj : ∀ c d, treeSix.adj c d = if targetAdj c d then 1 else 0 := by
  decide

/-- The connection of Goodman, de la Harpe and Jones on the four graphs of `E₆`. -/
noncomputable def connectionSix : squareSix.Connection :=
  fun a b c d _ _ _ _ => connection.W (edgeSix a c) (edgeSix b d)

/-- The connection on the four graphs of `E₆` is biunitary. -/
theorem isBiunitary_connectionSix : connectionSix.IsBiunitary := by
  refine FourGraphs.isBiunitary_of_corners isSimple_squareSix _
    (fun a b c d => connection.W (edgeSix a c) (edgeSix b d)) (fun _ _ _ _ _ _ _ _ => rfl) ?_ ?_ ?_
  · intro a d c c' h h'
    change _ * treeSix.adj c d ≠ 0 at h
    change _ * treeSix.adj c' d ≠ 0 at h'
    rw [card_edge_squareSix, treeSix_adj] at h h'
    obtain ⟨h1, h2⟩ := edgeSix_spec (left_ne_zero_of_mul h)
    obtain ⟨h1', h2'⟩ := edgeSix_spec (left_ne_zero_of_mul h')
    have h3 : targetAdj c d = true := by_contra fun hn => h (by rw [if_neg hn, mul_zero])
    have h3' : targetAdj c' d = true := by_contra fun hn => h' (by rw [if_neg hn, mul_zero])
    have key := connection.unitary_left (edgeSix a c) (edgeSix a c') d (h1.trans h1'.symm)
      (show targetAdj (lower (edgeSix a c)) d = true by rwa [h2])
      (show targetAdj (lower (edgeSix a c')) d = true by rwa [h2'])
    have h4 : edgeSix a c = edgeSix a c' ↔ c = c' :=
      ⟨fun e => by rw [← h2, e, h2'], fun e => by rw [e]⟩
    rw [if_congr h4 rfl rfl] at key
    rw [← key]
    refine Eq.trans (Finset.sum_congr rfl fun b _ => ?_) (sum_lower (fun e' =>
      connection.W (edgeSix a c) e' * conj (connection.W (edgeSix a c') e')) d)
    rw [card_edge_squareSix, upper_adj_squareSix]
    by_cases ht : tableSix b d = 0
    · simp [ht]
    · by_cases hab : sourceAdj a b = true
      · simp [hab]
      · have h5 : connection.W (edgeSix a c) (edgeSix b d) = 0 :=
          connection.W_eq_zero _ _ fun hn => hab (by
            rw [← h1, ← (edgeSix_spec ht).1]
            exact hn.1)
        rw [h5, zero_mul, mul_zero, mul_zero]
  · intro a d b b' h h'
    rw [card_edge_squareSix, upper_adj_squareSix] at h h'
    obtain ⟨h1, h2⟩ := edgeSix_spec (right_ne_zero_of_mul h)
    obtain ⟨h1', h2'⟩ := edgeSix_spec (right_ne_zero_of_mul h')
    have h3 : sourceAdj a b = true := by_contra fun hn => h (by rw [if_neg hn, zero_mul])
    have h3' : sourceAdj a b' = true := by_contra fun hn => h' (by rw [if_neg hn, zero_mul])
    have key := connection.unitary_right (edgeSix b d) (edgeSix b' d) a (h2.trans h2'.symm)
      (show sourceAdj a (upper (edgeSix b d)) = true by rwa [h1])
      (show sourceAdj a (upper (edgeSix b' d)) = true by rwa [h1'])
    have h4 : edgeSix b d = edgeSix b' d ↔ b = b' :=
      ⟨fun e => by rw [← h1, e, h1'], fun e => by rw [e]⟩
    rw [if_congr h4 rfl rfl] at key
    rw [← key]
    refine Eq.trans (Finset.sum_congr rfl fun c _ => ?_) (sum_upper (fun e =>
      conj (connection.W e (edgeSix b d)) * connection.W e (edgeSix b' d)) a)
    change (_ * (treeSix.adj c d : ℂ)) * _ = _
    rw [card_edge_squareSix, treeSix_adj]
    by_cases ht : tableSix a c = 0
    · simp [ht]
    · by_cases hcd : targetAdj c d = true
      · simp [hcd]
      · have h5 : connection.W (edgeSix a c) (edgeSix b' d) = 0 :=
          connection.W_eq_zero _ _ fun hn => hcd (by
            rw [← h2', ← (edgeSix_spec ht).2]
            exact hn.2)
        rw [h5, mul_zero, mul_zero, mul_zero]
  · intro a b c d h
    rw [card_edge_squareSix, card_edge_squareSix] at h
    have h' := left_ne_zero_of_mul h
    obtain ⟨h1, h2⟩ := edgeSix_spec (right_ne_zero_of_mul (left_ne_zero_of_mul h'))
    obtain ⟨h3, h4⟩ := edgeSix_spec (right_ne_zero_of_mul h')
    have hw (v : Fin 6) : squareSix.lowerWeight v = target.μ v := (target_μ v).symm
    have key := connection.flip (edgeSix a c) (edgeSix b d)
    rw [show connection.s (edgeSix a c) = a from h1, show connection.t (edgeSix a c) = c from h2,
      show connection.s (edgeSix b d) = b from h3, show connection.t (edgeSix b d) = d from h4]
      at key
    rw [key, ← source_μ, ← source_μ, hw, hw]

end Published2.Paragroup.GHJSanity
