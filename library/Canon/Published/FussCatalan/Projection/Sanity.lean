/-
Tests for the projections that generate the Fuss–Catalan algebras.
-/
import Canon.Published.FussCatalan.Projection
import Canon.Lemmas.TemperleyLieb.FussCatalan.BlockGenerators
import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic.FieldSimp

/-!
# Tests for the projections of a Fuss–Catalan algebra

For nonzero loop values the elements are idempotents, decreasing in the number of arcs; with real
loop values they are fixed by the adjoint.  Those with all `k` arcs satisfy the relations of the
Jones projections, and the traces are the inverse squares of the loop values.  For two colours the
normalisation is spelled out.
-/

namespace Published.FussCatalan
namespace ProjectionSanity

open TemperleyLiebB TemperleyLiebB.FussCatalan TemperleyLiebB.FussCatalan.ColourModel
  TemperleyLiebB.ArcMatrix

universe u

variable {K : Type u} [Field K] {k : ℕ} [NeZero k] {n : ℕ}

open Classical in
/-- The loop values of the colours next to a boundary, counted by places and by colours. -/
theorem prod_isInvolved (a : Fin k → K) {j r : ℕ} (hr : r ≤ k) :
    ∏ i, a i ^ (if IsInvolved j r i then 1 else 0) =
      ∏ s ∈ Finset.range r, a (colour k (j * k + s)) := by
  have hk : 0 < k := Nat.pos_of_ne_zero (NeZero.ne k)
  have hd : ∀ s, s < k → (j * k + s) / k = j := fun s hs => by
    rw [Nat.add_comm, Nat.add_mul_div_right _ _ hk, Nat.div_eq_of_lt hs, Nat.zero_add]
  have hinj : Set.InjOn (fun s => colour k (j * k + s)) (Finset.range r) := by
    intro s hs t ht h
    rw [Finset.coe_range, Set.mem_Iio] at hs ht
    have := colour_injOn_block k (by rw [hd s (by omega), hd t (by omega)]) h
    omega
  have hmem : ∀ i : Fin k, IsInvolved j r i ↔
      i ∈ (Finset.range r).image fun s => colour k (j * k + s) := fun i => by
    simp [IsInvolved]
  rw [← Finset.prod_image (f := a) hinj]
  simp only [hmem, pow_ite, pow_one, pow_zero, Finset.prod_ite_mem, Finset.univ_inter]

/-- For nonzero loop values the loop values of the arcs do not multiply to zero. -/
theorem prod_ne_zero {a : Fin k → K} (ha : ∀ i, a i ≠ 0) (j r : ℕ) :
    ∏ s ∈ Finset.range r, a (colour k (j * k + s)) ≠ 0 :=
  Finset.prod_ne_zero_iff.2 fun _ _ => ha _

/-- The colours of the first `r` places after a boundary are among those of the first `r'`. -/
theorem isInvolved_mono {j r r' : ℕ} (h : r ≤ r') {i : Fin k} (hi : IsInvolved j r i) :
    IsInvolved j r' i :=
  hi.imp fun _ hs => ⟨hs.1.trans_le h, hs.2⟩

/-- At one boundary the projections decrease in the number of arcs: `p_r p_r' = p_r' = p_r' p_r`
for `r ≤ r'`.  With two colours, `p_j e_j = e_j`. -/
theorem projection_mul_projection {a : Fin k → K} (ha : ∀ i, a i ≠ 0) {j r r' : ℕ} (hj : 1 ≤ j)
    (hjn : j < n) (hrr : r ≤ r') (hr' : r' ≤ k) :
    projection a n j r hj hjn (hrr.trans hr') * projection a n j r' hj hjn hr' =
        projection a n j r' hj hjn hr' ∧
      projection a n j r' hj hjn hr' * projection a n j r hj hjn (hrr.trans hr') =
        projection a n j r' hj hjn hr' := by
  classical
  obtain ⟨D, hD, -, mD⟩ := exists_blockGen_eq_basis a hj hjn (hrr.trans hr')
  obtain ⟨E, hE, -, mE⟩ := exists_blockGen_eq_basis a hj hjn hr'
  have hm : ∀ i : Fin k, mat i n n D.1 * mat i n n E.1 =
      (2 : ℤ) ^ (if IsInvolved j r i then 1 else 0) • mat i n n E.1 ∧
      mat i n n E.1 * mat i n n D.1 =
      (2 : ℤ) ^ (if IsInvolved j r i then 1 else 0) • mat i n n E.1 := fun i => by
    rw [mD, mE]
    unfold genMat
    by_cases h : IsInvolved j r i
    · have := arcMat_mul_self (n := n) (s := j - 1) (by omega)
      simp only [h, isInvolved_mono hrr h, if_true, this, pow_one]
      exact ⟨rfl, rfl⟩
    · simp [h]
  have key : (∏ s ∈ Finset.range r, a (colour k (j * k + s)))⁻¹ *
      ∏ s ∈ Finset.range r, a (colour k (j * k + s)) = 1 := inv_mul_cancel₀ (prod_ne_zero ha j r)
  unfold projection
  rw [hD, hE]
  constructor
  · rw [smul_mul_smul_comm, basis_mul_basis_of_mat fun i => (hm i).1,
      prod_isInvolved a (hrr.trans hr'), smul_smul, mul_right_comm, key, one_mul]
  · rw [smul_mul_smul_comm, basis_mul_basis_of_mat fun i => (hm i).2,
      prod_isInvolved a (hrr.trans hr'), smul_smul, mul_assoc, key, mul_one]

/-- The projections are idempotents. -/
theorem isIdempotentElem_projection {a : Fin k → K} (ha : ∀ i, a i ≠ 0) {j r : ℕ} (hj : 1 ≤ j)
    (hjn : j < n) (hr : r ≤ k) : IsIdempotentElem (projection a n j r hj hjn hr) :=
  (projection_mul_projection ha hj hjn le_rfl hr).1

/-- The projection with all `k` arcs at one boundary, squeezed around one at the next boundary:
`e_j p_{j+1} e_j` is `e_j` divided by the squares of the loop values of the arcs of `p_{j+1}`.  With
`r = k` arcs this is the relation of the Jones projections of index `(∏ i, a i) ^ 2`. -/
theorem projection_mul_projection_mul_projection {a : Fin k → K} (ha : ∀ i, a i ≠ 0) {j r : ℕ}
    (hj : 1 ≤ j) (hjn : j + 1 < n) (hr : r ≤ k) :
    projection a n j k hj (j.lt_succ_self.trans hjn) le_rfl *
        projection a n (j + 1) r (j.succ_pos) hjn hr *
        projection a n j k hj (j.lt_succ_self.trans hjn) le_rfl =
      ((∏ s ∈ Finset.range r, a (colour k ((j + 1) * k + s))) ^ 2)⁻¹ •
        projection a n j k hj (j.lt_succ_self.trans hjn) le_rfl := by
  classical
  obtain ⟨E, hE, -, mE⟩ := exists_blockGen_eq_basis a hj (j.lt_succ_self.trans hjn) (le_refl k)
  obtain ⟨F, hF, -, mF⟩ := exists_blockGen_eq_basis a j.succ_pos hjn hr
  have hall : ∀ (l : ℕ) (i : Fin k), IsInvolved l k i := fun l i => exists_colour_eq i l
  have hm : ∀ i : Fin k, mat i n n E.1 * mat i n n F.1 * mat i n n E.1 =
      (2 : ℤ) ^ (if IsInvolved (j + 1) r i then 0 else 1) • mat i n n E.1 := fun i => by
    rw [mE, mF]
    unfold genMat
    obtain ⟨l, rfl⟩ : ∃ l, j = l + 1 := ⟨j - 1, by omega⟩
    rw [if_pos (hall _ i)]
    by_cases h : IsInvolved (l + 1 + 1) r i
    · simpa [h] using arcMat_braid_left (n := n) (s := l) (by omega)
    · simpa [h] using arcMat_mul_self (n := n) (s := l) (by omega)
  have hP : ∀ l, ∏ s ∈ Finset.range k, a (colour k (l * k + s)) = ∏ i, a i := fun l => by
    rw [← prod_isInvolved a (le_refl k)]
    exact Finset.prod_congr rfl fun i _ => by rw [if_pos (hall l i), pow_one]
  have hQ : (∏ s ∈ Finset.range r, a (colour k ((j + 1) * k + s))) *
      ∏ i, a i ^ (if IsInvolved (j + 1) r i then 0 else 1) = ∏ i, a i := by
    rw [← prod_isInvolved a hr, ← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun i _ => by split_ifs <;> simp
  have h0 := prod_ne_zero ha (j + 1) r
  have h1 : ∏ i, a i ≠ 0 := Finset.prod_ne_zero_iff.2 fun i _ => ha i
  unfold projection
  rw [hE, hF, smul_mul_smul_comm, smul_mul_smul_comm, basis_mul_basis_mul_basis_of_mat hm,
    smul_smul, smul_smul, hP]
  congr 1
  rw [← hQ] at h1 ⊢
  field_simp

/-- The trace of a projection is that of the identity, divided by the squares of the loop values of
its arcs. -/
theorem markovTrace_projection {a : Fin k → K} (ha : ∀ i, a i ≠ 0) {j r : ℕ} (hj : 1 ≤ j)
    (hjn : j < n) (hr : r ≤ k) :
    FussCatalan.markovTrace a n (projection a n j r hj hjn hr) =
      ((∏ s ∈ Finset.range r, a (colour k (j * k + s))) ^ 2)⁻¹ * (∏ i, a i) ^ n := by
  obtain ⟨D, hD, -, mD⟩ := exists_blockGen_eq_basis a hj hjn hr
  have h := prod_mul_markovTrace_mul_basis a hj hjn (D := ColouredDiagram.id (colour k) (n * k)) mD
    fun i => by
      rw [show (ColouredDiagram.id (colour k) (n * k)).1 = Diagram.id (n * k) from rfl, mat_id]
      exact isFreeAt_one _
  rw [basis_id, one_mul, prod_isInvolved a hr, TemperleyLiebB.FussCatalan.markovTrace_one] at h
  have h0 := prod_ne_zero ha j r
  unfold projection
  rw [map_smul, hD, smul_eq_mul, ← h]
  field_simp

/-- With real loop values the projections are fixed by the adjoint. -/
theorem adjoint_projection (a : Fin k → ℝ) {j r : ℕ} (hj : 1 ≤ j) (hjn : j < n) (hr : r ≤ k) :
    adjoint (fun i => (a i : ℂ)) n (projection (fun i => (a i : ℂ)) n j r hj hjn hr) =
      projection (fun i => (a i : ℂ)) n j r hj hjn hr := by
  obtain ⟨D, hD, hf, -⟩ := exists_blockGen_eq_basis (fun i => (a i : ℂ)) hj hjn hr
  unfold projection
  rw [hD, adjoint_smul_basis_apply, show ColouredDiagram.flip D = D from Subtype.ext hf]
  congr 1
  simp

/-- For two colours with the loop values `b` and `a`, the projection with two arcs is the diagram of
two nested caps and cups divided by `a b`. -/
theorem projection_two_two (a b : K) {j : ℕ} (hj : 1 ≤ j) (hjn : j < n) :
    projection ![b, a] n j 2 hj hjn le_rfl = (a * b)⁻¹ • blockGen ![b, a] n j 2 hj hjn le_rfl := by
  unfold projection
  congr 2
  rw [← prod_isInvolved _ le_rfl, Fin.prod_univ_two]
  simp [show ∀ i : Fin 2, IsInvolved j 2 i from fun i => exists_colour_eq i j, mul_comm]

/-- For two colours with the loop values `b` and `a`, the projection with one arc is the diagram of
one cap and cup divided by `a` for odd `j` and by `b` for even `j`. -/
theorem projection_two_one (a b : K) {j : ℕ} (hj : 1 ≤ j) (hjn : j < n) :
    projection ![b, a] n j 1 hj hjn one_le_two =
      (if Odd j then a else b)⁻¹ • blockGen ![b, a] n j 1 hj hjn one_le_two := by
  unfold projection
  congr 2
  rw [Finset.prod_range_one, add_zero]
  split_ifs with h
  · rw [show colour 2 (j * 2) = 1 from Fin.ext (colour_mul_of_odd 2 h)]
    rfl
  · rw [show colour 2 (j * 2) = 0 from Fin.ext (colour_mul_of_even 2 (Nat.not_odd_iff_even.1 h))]
    rfl

/-- With the loop values `2` and `3`, the projections with one arc are `1 / 3` times the diagram of
one cap and cup at the first boundary and `1 / 2` times the one at the second boundary, and those
with two arcs are `1 / 6` times the diagram of two nested caps and cups. -/
theorem projection_two_three :
    projection ![(2 : ℚ), 3] 3 1 1 le_rfl (by norm_num) one_le_two =
        (3 : ℚ)⁻¹ • blockGen ![(2 : ℚ), 3] 3 1 1 le_rfl (by norm_num) one_le_two ∧
      projection ![(2 : ℚ), 3] 3 2 1 one_le_two (by norm_num) one_le_two =
        (2 : ℚ)⁻¹ • blockGen ![(2 : ℚ), 3] 3 2 1 one_le_two (by norm_num) one_le_two ∧
      projection ![(2 : ℚ), 3] 3 2 2 one_le_two (by norm_num) le_rfl =
        (6 : ℚ)⁻¹ • blockGen ![(2 : ℚ), 3] 3 2 2 one_le_two (by norm_num) le_rfl := by
  refine ⟨?_, ?_, ?_⟩
  · rw [projection_two_one, if_pos odd_one]
  · rw [projection_two_one, if_neg (by decide)]
  · rw [projection_two_two]
    norm_num

end ProjectionSanity
end Published.FussCatalan
