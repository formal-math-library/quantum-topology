import Canon.Other.Proofs.Lemmas.QuantumGroup.QuantumSeed.Frame
import Canon.Other.Proofs.Lemmas.QuantumGroup.ToricFrame.Exchange

/-!
# Existence, uniqueness and involutivity of mutations of quantum seeds

For a seed and a mutable index `i` we construct the mutated seed: its frame is the toric frame
exchanged at `i` along the two exponents of the exchange relation.
-/

namespace Canon.QuantumSeed

open Matrix

variable {ι : Type*} [DecidableEq ι] [Fintype ι] {ex : Finset ι}
  {k : Type*} [CommRing k] {v : kˣ} {F : Type*} [DivisionRing F] [Algebra k F]
  (S : QuantumSeed v F ex) (i : ex)

/-- The data of the exchange relation of a seed at a mutable index. -/
abbrev exchange : S.toricFrame.Exchange where
  index := i
  pos := S.exchangePos i
  neg := S.exchangeNeg i
  pos_index := S.exchangePos_apply_self i
  neg_index := S.exchangeNeg_apply_self i
  pos_ne_neg := S.exchangePos_ne_exchangeNeg i
  pairing_pos α h := by
    change S.pairing α _ = S.pairing α _
    rw [pairing_exchangePos, h, zero_mul, add_zero]

/-- The sum of the two monomials of the exchange relation at `i`. -/
abbrev exchangeSum : F :=
  (S.exchange i).sum

/-- The linear map of exponents that fixes the vectors without `i`-th component and sends `e i` to
the exponent of the second monomial of the exchange relation. -/
abbrev exchangeMap (γ : ι → ℤ) : ι → ℤ :=
  (S.exchange i).map γ

/-- The compatibility matrix of the mutation at `i`. -/
abbrev mutatedMatrix : Matrix ι ι ℤ :=
  (S.exchange i).matrix

/-- The frame of the mutation at `i`. -/
abbrev mutatedFrame (γ : ι → ℤ) : F :=
  (S.exchange i).frame γ

lemma exchangeSum_eq : S.exchangeSum i = S.M (S.exchangePos i) + S.M (S.exchangeNeg i) :=
  rfl

lemma exchangeMap_def (γ : ι → ℤ) :
    S.exchangeMap i γ = γ + γ i • (S.exchangeNeg i - Pi.single (i : ι) 1) :=
  rfl

lemma mutatedFrame_def (γ : ι → ℤ) : S.mutatedFrame i γ =
    ((v ^ (-(γ i * S.pairing (γ - γ i • Pi.single (i : ι) 1) (S.exchangeNeg i))) : kˣ) : k) •
      (S.M (γ - γ i • Pi.single (i : ι) 1) * S.exchangeSum i ^ γ i) :=
  rfl

lemma exchangeMap_apply_self (γ : ι → ℤ) : S.exchangeMap i γ i = -γ i :=
  (S.exchange i).map_apply_self γ

lemma exchangeMap_of_eq_zero {γ : ι → ℤ} (h : γ i = 0) : S.exchangeMap i γ = γ :=
  (S.exchange i).map_of_eq_zero h

lemma exchangeMap_single : S.exchangeMap i (Pi.single (i : ι) 1) = S.exchangeNeg i :=
  (S.exchange i).map_single

lemma dotProduct_mutatedMatrix_mulVec (γ δ : ι → ℤ) :
    γ ⬝ᵥ (S.mutatedMatrix i *ᵥ δ) = S.pairing (S.exchangeMap i γ) (S.exchangeMap i δ) :=
  (S.exchange i).dotProduct_matrix_mulVec γ δ

lemma mutatedMatrix_apply (j l : ι) :
    S.mutatedMatrix i j l =
      S.pairing (S.exchangeMap i (Pi.single j 1)) (S.exchangeMap i (Pi.single l 1)) :=
  (S.exchange i).matrix_apply j l

lemma exchangeMap_mutate_col {l : ex} (hl : l ≠ i) :
    S.exchangeMap i (fun j => mutateExchangeMatrix S.B i j l) =
      (fun j => S.B j l) + max (S.B i l) 0 • fun j => S.B j i := by
  ext j
  simp only [exchangeMap_def, Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul,
    mutateExchangeMatrix_apply_row]
  by_cases hj : j = i
  · subst hj; simp [mutateExchangeMatrix_apply_row]; ring
  · simp only [mutateExchangeMatrix_apply_of_ne _ hj hl, exchangeNeg, Pi.add_apply, Pi.neg_apply,
      Pi.single_eq_of_ne hj, neg_zero, zero_add, sub_zero]
    rcases le_total 0 (S.B i l) with h | h <;> rcases le_total 0 (S.B j i) with h' | h' <;>
      simp only [max_eq_left, max_eq_right, h, h', neg_nonneg.2, neg_nonpos.2] <;> ring

lemma compatDiag_eq_of_ne_zero {l : ex} (h : S.B i l ≠ 0) :
    S.compatDiag l = S.compatDiag i := by
  have h1 := S.pairing_col (fun j => S.B j i) l
  have h2 := S.pairing_col (fun j => S.B j l) i
  rw [pairing_comm, h2, S.B_skew l i, neg_mul, neg_inj] at h1
  exact (mul_left_cancel₀ h h1).symm

lemma mutatedMatrix_compatible : ∃ d : ι → ℤ, (∀ j, 0 < d j) ∧ ∀ (j : ι) (l : ex),
    (S.mutatedMatrix i * mutateExchangeMatrix S.B i) j l = if j = l then d j else 0 := by
  refine ⟨S.compatDiag, S.compatDiag_pos, fun j l => ?_⟩
  have key : (S.mutatedMatrix i * mutateExchangeMatrix S.B i) j l =
      Pi.single j 1 ⬝ᵥ (S.mutatedMatrix i *ᵥ fun m => mutateExchangeMatrix S.B i m l) := by
    simp only [single_dotProduct, one_mul]
    rfl
  rw [key, dotProduct_mutatedMatrix_mulVec]
  by_cases hl : l = i
  · subst hl
    have hcol : (fun m => mutateExchangeMatrix S.B l m l) = -fun m => S.B m l := by
      ext m; simp [mutateExchangeMatrix_apply_col]
    rw [hcol, exchangeMap_of_eq_zero (γ := -fun m => S.B m l) _ _ (by simp), pairing_neg_right,
      pairing_col, exchangeMap_apply_self, Pi.single_apply]
    by_cases h : j = l
    · subst h; simp
    · simp [h, Ne.symm h]
  · rw [exchangeMap_mutate_col _ _ hl, pairing_add_right, pairing_smul_right, pairing_col,
      pairing_col, exchangeMap_apply_self]
    have hli : (l : ι) ≠ i := fun h => hl (Subtype.ext h)
    simp only [exchangeMap_def, exchangeNeg, Pi.add_apply, Pi.smul_apply, Pi.sub_apply,
      Pi.neg_apply, smul_eq_mul, Pi.single_eq_of_ne hli, neg_zero, zero_add, sub_zero]
    rw [S.B_skew l i, neg_neg]
    rcases le_or_gt (S.B i l) 0 with h | h
    · rw [max_eq_right h]
      by_cases hj : j = l
      · subst hj; simp
      · simp [hj]
    · rw [S.compatDiag_eq_of_ne_zero i h.ne']
      by_cases hj : j = l
      · subst hj; simp [hli.symm, S.compatDiag_eq_of_ne_zero i h.ne']
      · simp [hj]; ring

lemma exchangeSum_ne_zero : S.exchangeSum i ≠ 0 :=
  (S.exchange i).sum_ne_zero

lemma M_mul_exchangeSum {α : ι → ℤ} (h : α i = 0) :
    S.M α * S.exchangeSum i =
      ((v ^ (2 * S.pairing α (S.exchangeNeg i)) : kˣ) : k) • (S.exchangeSum i * S.M α) :=
  (S.exchange i).M_mul_sum h

lemma mutatedFrame_of_eq_zero {α : ι → ℤ} (h : α i = 0) : S.mutatedFrame i α = S.M α :=
  (S.exchange i).frame_of_eq_zero h

lemma mutatedFrame_single : S.mutatedFrame i (Pi.single (i : ι) 1) = S.exchangeSum i :=
  (S.exchange i).frame_single

lemma inv_exchangeSum_eq : (S.exchangeSum i)⁻¹ = S.mutatedFrame i (-Pi.single (i : ι) 1) :=
  (S.exchange i).inv_sum_eq

lemma M_mem_span_mutatedFrame (n : ℕ) : ∀ δ : ι → ℤ, δ i = n →
    S.M δ ∈ Submodule.span k (Set.range (S.mutatedFrame i)) :=
  (S.exchange i).M_mem_span_frame n

/-- The mutation of a seed at a mutable index. -/
def mutate : QuantumSeed v F ex where
  B := mutateExchangeMatrix S.B i
  Λ := S.mutatedMatrix i
  M := S.mutatedFrame i
  B_skew := mutateExchangeMatrix_skew S.B S.B_skew i
  Λ_skew := (S.exchange i).matrix_skew
  compatible := S.mutatedMatrix_compatible i
  M_mul := (S.exchange i).frame_mul
  linearIndependent_M := (S.exchange i).linearIndependent_frame
  exists_fraction := (S.exchange i).exists_fraction_frame

lemma isMutationAt_mutate : IsMutationAt i S (S.mutate i) where
  exchangeMatrix_eq := rfl
  eq_of_apply_eq_zero _ := S.mutatedFrame_of_eq_zero i
  clusterRelation := S.mutatedFrame_single i
  compatibilityMatrix_eq_of_ne j l hj hl := by
    change S.mutatedMatrix i j l = _
    rw [mutatedMatrix_apply, exchangeMap_of_eq_zero _ _ (by simp [Pi.single_eq_of_ne hj.symm]),
      exchangeMap_of_eq_zero _ _ (by simp [Pi.single_eq_of_ne hl.symm]), pairing_single_single]
  compatibilityMatrix_eq j hj := by
    change S.mutatedMatrix i j i = _
    rw [mutatedMatrix_apply, exchangeMap_of_eq_zero _ _ (by simp [Pi.single_eq_of_ne hj.symm]),
      exchangeMap_single, pairing_single_left]

variable {S i}

lemma IsMutationAt.eq_mutate {S' : QuantumSeed v F ex} (h : IsMutationAt i S S') :
    S' = S.mutate i := by
  have h₀ := S.isMutationAt_mutate i
  have hΛ : S'.Λ = (S.mutate i).Λ := by
    ext j l
    by_cases hj : j = i <;> by_cases hl : l = i
    · subst hj hl
      have := S'.Λ_skew i i
      have := (S.mutate i).Λ_skew i i
      omega
    · subst hj
      rw [S'.Λ_skew, (S.mutate i).Λ_skew, h.compatibilityMatrix_eq l hl,
        h₀.compatibilityMatrix_eq l hl]
    · subst hl
      rw [h.compatibilityMatrix_eq j hj, h₀.compatibilityMatrix_eq j hj]
    · rw [h.compatibilityMatrix_eq_of_ne j l hj hl, h₀.compatibilityMatrix_eq_of_ne j l hj hl]
  refine QuantumSeed.ext h.exchangeMatrix_eq hΛ (funext fun γ => ?_)
  rw [S'.M_eq_smul_mul_zpow i γ, (S.mutate i).M_eq_smul_mul_zpow i γ, h.clusterRelation,
    h₀.clusterRelation, h.eq_of_apply_eq_zero _ (by simp), h₀.eq_of_apply_eq_zero _ (by simp),
    pairing, pairing, hΛ]

theorem existsUnique_isMutationAt (S : QuantumSeed v F ex) (i : ex) :
    ∃! S', IsMutationAt i S S' :=
  ⟨S.mutate i, S.isMutationAt_mutate i, fun _ h => h.eq_mutate⟩

theorem IsMutationAt.symm {S' : QuantumSeed v F ex} (h : IsMutationAt i S S') :
    IsMutationAt i S' S := by
  have hpos : S'.exchangePos i = S.exchangeNeg i := by
    ext j; simp [exchangePos, exchangeNeg, h.exchangeMatrix_eq, mutateExchangeMatrix_apply_col]
  have hneg : S'.exchangeNeg i = S.exchangePos i := by
    ext j; simp [exchangePos, exchangeNeg, h.exchangeMatrix_eq, mutateExchangeMatrix_apply_col]
  have hne : ∀ j : ι, j ≠ i → S.exchangeMap i (Pi.single j 1) = Pi.single j 1 := fun j hj =>
    exchangeMap_of_eq_zero _ _ (by simp [Pi.single_eq_of_ne hj.symm])
  obtain rfl := h.eq_mutate
  refine ⟨(mutateExchangeMatrix_involutive S.B i).symm, fun α hα =>
    (h.eq_of_apply_eq_zero α hα).symm, ?_, fun j l hj hl =>
    (h.compatibilityMatrix_eq_of_ne j l hj hl).symm, fun j hj => ?_⟩
  · rw [hpos, hneg]
    refine mul_right_cancel₀ (S.exchangeSum_ne_zero i) ?_
    have hp : ∀ a : ι → ℤ, a i = -1 → S.mutatedFrame i a * S.exchangeSum i =
        ((v ^ S.pairing (a + Pi.single (i : ι) 1) (S.exchangeNeg i) : kˣ) : k) •
          S.M (a + Pi.single (i : ι) 1) := fun a ha => by
      have hX := S.exchangeSum_ne_zero i
      simp [mutatedFrame_def, ha, mul_assoc, inv_mul_cancel₀ hX]
    change S.M (Pi.single (i : ι) 1) * S.exchangeSum i =
      (S.mutatedFrame i _ + S.mutatedFrame i _) * S.exchangeSum i
    rw [add_mul, hp _ (S.exchangeNeg_apply_self i), hp _ (S.exchangePos_apply_self i),
      exchangeSum_eq, mul_add, M_mul_M, M_mul_M, add_comm (Pi.single (i : ι) 1),
          add_comm (Pi.single (i : ι) 1)]
    rw [add_comm]
    congr 4
    · rw [pairing_add_left, pairing_self, zero_add]
    · rw [pairing_add_left, ← neg_eq_iff_eq_neg.2 (S.pairing_comm (S.exchangePos i) _)]
      have h1 := S.pairing_exchangePos (Pi.single (i : ι) 1) i
      have h2 := S.pairing_exchangePos (S.exchangePos i) i
      rw [pairing_self, exchangePos_apply_self] at h2
      rw [Pi.single_eq_same] at h1
      have h3 := S.pairing_comm (S.exchangePos i) (Pi.single (i : ι) 1)
      simp only [one_mul, neg_mul] at h1 h2
      omega
  · change S.Λ j i = (S.mutatedMatrix i *ᵥ (S.mutate i).exchangeNeg i) j
    rw [hneg, ← pairing_single_single, ← one_mul ((S.mutatedMatrix i *ᵥ S.exchangePos i) j),
      ← single_dotProduct, dotProduct_mutatedMatrix_mulVec, hne j hj, exchangeMap_def,
      exchangePos_apply_self, pairing_add_right, pairing_smul_right, pairing_sub_right,
      pairing_exchangePos, Pi.single_eq_of_ne hj.symm]
    ring

end Canon.QuantumSeed
