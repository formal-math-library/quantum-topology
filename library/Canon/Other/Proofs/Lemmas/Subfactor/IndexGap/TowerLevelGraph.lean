import Canon.Other.Proofs.Lemmas.Subfactor.IndexGap.CommutantWeight
import Canon.Other.Proofs.Lemmas.Subfactor.IndexGap.RowLevelGraph

/-!
# The two rows of a tower as level graphs

With `δ = √[M : N]` the scaled traces of the vertices of the principal graph are at least one
when that graph is finite, and those of both rows are at least one when the subfactor is
irreducible. So the rows are level graphs, and they have the same dimensions.

## Main results

* `Canon.Subfactor.JonesTower.one_le_vertexWeight_evenRow_of_finite`
* `Canon.Subfactor.JonesTower.one_le_vertexWeight_of_irreducible`
* `Canon.Subfactor.JonesTower.finrank_oddRow`
-/

noncomputable section

open scoped ComplexOrder

universe u

namespace Canon.Subfactor.JonesTower

open FiniteVonNeumannAlgebra IndexGap

variable {M : Type u} [CStarAlgebra M] [FiniteVonNeumannAlgebra M] [IIOneFactor M]
  {N : Subfactor M} (T : N.JonesTower)

/-- The eigenvalue of the principal graph, the square root of the index. -/
abbrev delta (_ : N.JonesTower) : ℝ := √N.index.toReal

/-- The eigenvalue is positive. -/
theorem delta_pos : 0 < T.delta := Real.sqrt_pos.2 (inv_pos.1 T.inv_index_pos)

/-- The square of the eigenvalue is the index. -/
theorem delta_sq : T.delta ^ 2 = N.index.toReal :=
  Real.sq_sqrt (inv_pos.1 T.inv_index_pos).le

/-- The square of the eigenvalue cancels the inverse index. -/
theorem delta_sq_mul_inv : T.delta ^ 2 * N.index.toReal⁻¹ = 1 := by
  rw [T.delta_sq, mul_inv_cancel₀ (inv_pos.1 T.inv_index_pos).ne']

/-- The trace of the unit of `P_i′ ∩ P_i` is one. -/
theorem commutantTr_one (i : ℕ) : T.commutantTr (le_refl i) 1 = 1 :=
  tr_one (M := T.obj i)

variable [∀ k, Fintype (Quotient (equivalenceSetoid
  (A := T.evenRow) (fun j => T.commutantProj (Nat.zero_le j)) k))]

/-- On a finite principal graph the scaled traces are at least one. -/
theorem one_le_vertexWeight_evenRow_of_finite [Finite T.principalGraph.V] (k : ℕ)
    (x : Quotient (equivalenceSetoid (A := T.evenRow)
      (fun j => T.commutantProj (Nat.zero_le j)) k)) :
    1 ≤ IsRowData.vertexWeight T.delta (fun j => T.commutantTr (Nat.zero_le j))
      T.isRowData_evenRow.trace_mul_comm k x := by
  have := T.finiteDimensional_evenRow
  have h := T.isRowData_evenRow
  set ψ : ∀ j, T.evenRow j →ₗ[ℂ] ℂ := fun j => T.commutantWeight (Nat.zero_le j) with hψ
  have hcomm : ∀ j x y, ψ j (x * y) = ψ j (y * x) := fun j =>
    T.commutantWeight_mul_comm (Nat.zero_le j)
  have hpos : ∀ j x, x ≠ 0 → 0 < ψ j (star x * x) := fun j =>
    T.commutantWeight_star_mul_self_pos (Nat.zero_le j)
  have hmap : ∀ j x, ψ (j + 1) (T.commutantIncl (Nat.zero_le j) x) = ψ j x := fun j =>
    T.commutantWeight_incl (Nat.zero_le j)
  have hrefl : ∀ j r, ψ (j + 2) (T.commutantIncl (Nat.zero_le (j + 1))
      (T.commutantIncl (Nat.zero_le j) r) * T.commutantProj (Nat.zero_le j)) =
        ((N.index.toReal⁻¹ : ℝ) : ℂ) * ψ j r := fun j =>
    T.commutantWeight_reflect (Nat.zero_le j)
  have : Finite (Σ j, Quotient (equivalenceSetoid (A := T.evenRow)
      (fun j => T.commutantProj (Nat.zero_le j)) j)) := ‹Finite T.principalGraph.V›
  have h₀ := T.isMinimalProjection_one 0
  have heq := eq_of_eigenvectors (IsRowData.eq_mk_one h₀)
    (h.exists_edgeCount_ne_zero h₀)
    (w := IsRowData.vertexWeight T.delta (fun j => T.commutantTr (Nat.zero_le j)) h.trace_mul_comm)
    (w' := IsRowData.vertexWeight T.delta ψ hcomm)
    (IsRowData.vertexWeight_pos h.trace_pos _ T.delta_pos)
    (IsRowData.vertexWeight_pos hpos _ T.delta_pos)
    (by simp [IsRowData.vertexWeight, IsRowData.vertexTrace, hψ, T.commutantWeight_self_one,
      T.commutantTr_one])
    (h.delta_mul_vertexWeight_succ _ h.trace_pos _ h.trace_map
      (fun j r => by rw [h.markov, h.trace_map]) T.delta_sq_mul_inv)
    (h.delta_mul_vertexWeight_succ _ hpos _ hmap hrefl T.delta_sq_mul_inv) k x
  induction x using Quotient.ind with
  | _ q =>
    have h1 := T.one_le_pow_mul_trace_mul_commutantWeight (Nat.zero_le k) q.2.1.1 q.2.1.2.1
    rw [Nat.sub_zero, ← T.delta_sq, ← pow_mul, two_mul, pow_add] at h1
    have hw : IsRowData.vertexWeight T.delta ψ hcomm k (Quotient.mk _ q) =
        T.delta ^ k * (T.commutantWeight (Nat.zero_le k) q.1).re := rfl
    rw [hw] at heq
    have hv : IsRowData.vertexWeight T.delta (fun j => T.commutantTr (Nat.zero_le j))
        h.trace_mul_comm k (Quotient.mk _ q) = T.delta ^ k * (tr (q.1 : T.obj k)).re := rfl
    have hp : (0 : ℝ) < T.delta ^ k * (tr (q.1 : T.obj k)).re := hv ▸
      IsRowData.vertexWeight_pos h.trace_pos _ T.delta_pos k (Quotient.mk _ q)
    rw [hv] at heq ⊢
    nlinarith

omit [∀ k, Fintype (Quotient (equivalenceSetoid
  (A := T.evenRow) (fun j => T.commutantProj (Nat.zero_le j)) k))] in
/-- For an irreducible subfactor every non-zero projection of `P_i′ ∩ P_n` has trace at least the
index to the power `(i - n) / 2`. -/
theorem one_le_delta_pow_mul_trace {B : Finset M} (hB : N.IsPimsnerPopaBasis B)
    (hirr : ∀ x : M, x ∈ N.relativeCommutant → ∃ c : ℂ, x = c • 1) {i n : ℕ} (h : i ≤ n)
    {q : T.higherRelativeCommutant h} (hq : IsStarProjection q) (h0 : q ≠ 0) :
    1 ≤ T.delta ^ (n - i) * (tr (q : T.obj n)).re := by
  have h1 := T.one_le_pow_mul_trace_mul_commutantWeight h hq h0
  rw [T.commutantWeight_eq_tr_of_irreducible hB hirr h q, ← T.delta_sq, ← pow_mul, two_mul,
    pow_add] at h1
  have hqo : IsStarProjection (q : T.obj n) :=
    ⟨congrArg Subtype.val hq.isIdempotentElem, congrArg Subtype.val hq.isSelfAdjoint⟩
  nlinarith [mul_nonneg (pow_nonneg T.delta_pos.le (n - i))
    (Complex.nonneg_iff.1 (tr_projection_nonneg hqo)).1]

omit [∀ k, Fintype (Quotient (equivalenceSetoid
  (A := T.evenRow) (fun j => T.commutantProj (Nat.zero_le j)) k))] in
/-- For an irreducible subfactor the scaled traces of both rows are at least one. -/
theorem one_le_vertexWeight_of_irreducible {B : Finset M} (hB : N.IsPimsnerPopaBasis B)
    (hirr : ∀ x : M, x ∈ N.relativeCommutant → ∃ c : ℂ, x = c • 1) :
    (∀ k x, 1 ≤ IsRowData.vertexWeight (e := fun j => T.commutantProj (Nat.zero_le j)) T.delta
      (fun j => T.commutantTr (Nat.zero_le j)) T.isRowData_evenRow.trace_mul_comm k x) ∧
    ∀ k x, 1 ≤ IsRowData.vertexWeight (e := fun j => T.commutantProj (Nat.le_add_left 1 j)) T.delta
      (fun j => T.commutantTr (Nat.le_add_left 1 j)) T.isRowData_oddRow.trace_mul_comm k x := by
  refine ⟨fun k x => ?_, fun k x => ?_⟩ <;> induction x using Quotient.ind with
  | _ q =>
    have h1 := T.one_le_delta_pow_mul_trace hB hirr _ q.2.1.1 q.2.1.2.1
    simp only [Nat.sub_zero, Nat.add_sub_cancel] at h1
    exact h1

omit [∀ k, Fintype (Quotient (equivalenceSetoid
  (A := T.evenRow) (fun j => T.commutantProj (Nat.zero_le j)) k))] in
/-- The two rows have the same dimensions. -/
theorem finrank_oddRow {B : Finset M} (hB : N.IsPimsnerPopaBasis B) (k : ℕ) :
    Module.finrank ℂ (T.oddRow k) = Module.finrank ℂ (T.evenRow k) := by
  have key : ∀ n, n = 1 + k → ∀ h : 1 ≤ n,
      Module.finrank ℂ (T.higherRelativeCommutant h) = Module.finrank ℂ (T.evenRow k) := by
    rintro n rfl h
    exact (T.finrank_higherRelativeCommutant hB 1 k).2
  exact key (k + 1) (Nat.add_comm k 1) _

end Canon.Subfactor.JonesTower

end
