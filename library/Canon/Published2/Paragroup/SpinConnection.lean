import Canon.Published2.Paragroup.GHJ
import Canon.RepresentationTheory.QuantumGroup.SixJ.Unitary

/-!
# The connections of the representations of quantum `SU(2)`

The representations of quantum `SU(2)` at level `n - 1` have the simple objects `V_0, …, V_(n-1)`,
and the tensor product with `V_1` joins them to the Dynkin diagram `A_n`.  The tensor product with a
simple object `V_k` from the other side commutes with it up to associators.  Their entries are
quantum `6j`-symbols, and form a biunitary connection from `A_n` to itself.

## Main definitions

* `Published2.Paragroup.spinSquare n k`: the four graphs of the object `V_k`.
* `Published2.Paragroup.spinConnection n k`: the connection of the object `V_k`.
-/

namespace Published2.Paragroup

/-- The Dynkin diagram `A_n`, a path with the vertices `0, …, n - 1`. -/
def dynkinPath (n : ℕ) : BipartiteMultigraph (Fin n) where
  adj i j := if i.val + 1 = j.val ∨ j.val + 1 = i.val then 1 else 0
  adj_comm i j := if_congr Or.comm rfl rfl
  side i := decide (Odd i.val)
  side_ne i j h := by
    have : i.val + 1 = j.val ∨ j.val + 1 = i.val := by_contra fun hn => h (if_neg hn)
    rw [ne_eq, decide_eq_decide]
    rcases this with h | h <;> rw [← h, Nat.odd_add_one] <;> tauto

/-- The quantum dimension `[i + 1]` of the object `V_i`. -/
noncomputable def spinWeight (n : ℕ) (i : Fin n) : ℝ :=
  Real.sin ((i + 1) * Real.pi / (n + 1)) / Real.sin (Real.pi / (n + 1))

theorem spinWeight_pos (n : ℕ) (i : Fin n) : 0 < spinWeight n i := by
  have hn : (0 : ℝ) < n + 1 := by positivity
  have hi : (i : ℝ) + 1 < n + 1 := by exact_mod_cast Nat.succ_lt_succ i.isLt
  refine div_pos (Real.sin_pos_of_pos_of_lt_pi (by positivity) ?_)
    (Real.sin_pos_of_pos_of_lt_pi (by positivity) ?_)
  · rw [div_lt_iff₀ hn, mul_comm]
    exact mul_lt_mul_of_pos_left hi Real.pi_pos
  · exact div_lt_self Real.pi_pos (by linarith [(Nat.cast_nonneg i.val : (0 : ℝ) ≤ i.val)])

/-- The quantum dimensions are the Perron–Frobenius eigenvector of the Dynkin diagram `A_n`. -/
theorem isDynkinWeight_spinWeight {n : ℕ} (k : Fin n) :
    IsDynkinWeight (dynkinPath n) n (spinWeight n) := by
  have hr (i : ℕ) (hi : i < n) : (dynkinPath n).simpleGraph.Reachable ⟨0, k.pos⟩ ⟨i, hi⟩ := by
    induction i with
    | zero => rfl
    | succ i ih =>
      exact (ih (by omega)).trans
        (SimpleGraph.Adj.reachable ((if_pos (Or.inl rfl)).trans_ne one_ne_zero))
  have : Nonempty (Fin n) := ⟨k⟩
  refine ⟨⟨fun i j => (hr i i.isLt).symm.trans (hr j j.isLt)⟩, spinWeight_pos n, fun i => ?_, rfl⟩
  let f (m : ℕ) : ℝ := Real.sin (m * Real.pi / (n + 1)) / Real.sin (Real.pi / (n + 1))
  have hf (m : ℕ) : f m + f (m + 2) = 2 * Real.cos (Real.pi / (n + 1)) * f (m + 1) := by
    have h1 : (m + 2 : ℕ) * Real.pi / (n + 1) =
        (m + 1 : ℕ) * Real.pi / (n + 1) + Real.pi / (n + 1) := by
      push_cast
      ring
    have h2 : m * Real.pi / (n + 1) = (m + 1 : ℕ) * Real.pi / (n + 1) - Real.pi / (n + 1) := by
      push_cast
      ring
    simp only [f]
    rw [h1, h2, Real.sin_add, Real.sin_sub]
    ring
  have hw (j : Fin n) : spinWeight n j = f (j + 1) := by
    simp [spinWeight, f]
  have h0 : f 0 = 0 := by simp [f]
  have h1 : f (n + 1) = 0 := by
    simp only [f]
    rw [Nat.cast_add_one, mul_div_assoc, mul_div_cancel₀ _ (by positivity), Real.sin_pi, zero_div]
  calc ∑ j, ((dynkinPath n).adj i j : ℝ) * spinWeight n j
      = ∑ j : Fin n, ((if i.val + 1 = j then f (j + 1) else 0) +
          if j.val + 1 = i then f (j + 1) else 0) := by
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [hw]
        change ((if i.val + 1 = j.val ∨ j.val + 1 = i.val then 1 else 0 : ℕ) : ℝ) * _ = _
        split_ifs <;> first | omega | simp
    _ = f (i + 2) + f i := by
        rw [Finset.sum_add_distrib,
          Fin.sum_univ_eq_sum_range (fun j => if i.val + 1 = j then f (j + 1) else 0),
          Fin.sum_univ_eq_sum_range (fun j => if j + 1 = i.val then f (j + 1) else 0),
          Finset.sum_ite_eq]
        congr 1
        · split_ifs with h
          · rfl
          · rw [show i.val + 2 = n + 1 by simp at h; omega, h1]
        · obtain ⟨i, hi⟩ := i
          cases i with
          | zero => simp [h0]
          | succ i =>
            simp only [Nat.add_right_cancel_iff]
            rw [Finset.sum_ite_eq', if_pos (Finset.mem_range.2 (by omega))]
    _ = _ := by rw [hw, ← hf, add_comm]

/-- The four graphs of the object `V_k`: both horizontal graphs are the Dynkin diagram `A_n`, with
the quantum dimensions as weights, and a vertex `a` above and a vertex `c` below are joined by as
many edges as `V_c` occurs in `V_a ⊗ V_k`, that is by one edge or none. -/
noncomputable abbrev spinSquare (n : ℕ) (k : Fin n) : FourGraphs (Fin n) (Fin n) :=
  ghjSquare (dynkinPath n) n k (spinWeight n) (isDynkinWeight_spinWeight k)

/-- The **connection of the object `V_k`** on the Dynkin diagram `A_n`.  A cell with upper corners
`a`, `b` and lower corners `c`, `d` gives two ways to find `V_d` in `V_1 ⊗ V_a ⊗ V_k`, through
`V_1 ⊗ V_c` and through `V_b ⊗ V_k`.  Its value is the entry
`√([b + 1] [c + 1]) {k/2 a/2 c/2; 1/2 d/2 b/2}` of the associator between them.

See more: jones-morrison-snyder-index-5 p.11
See more: standard textbooks
Convention: the symbols are the unitary ones, so the values are real; other bases of the spaces of morphisms change the connection by a gauge. -/
noncomputable def spinConnection (n : ℕ) (k : Fin n) : (spinSquare n k).Connection :=
  fun a b c d _ _ _ _ => ↑(√(spinWeight n b * spinWeight n c) *
    QuantumGroup.unitarySixJ (n + 1) ![k / 2, a / 2, c / 2, 1 / 2, d / 2, b / 2])

end Published2.Paragroup
