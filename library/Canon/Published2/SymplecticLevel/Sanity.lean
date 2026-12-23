import Canon.AffineSl2.ModularInvariant
import Canon.Lemmas.Links2.SymplecticLevel.GlobalDimension
import Canon.Published2.SymplecticLevel

/-!
# Tests for the symplectic fusion category at a level

* The shifted weight of the empty diagram is `(n, n - 1, …, 1)`, and its values at the simple
  coroots are those of the weight plus one.
* The quantum dimension is a product over the positive roots; that of the unit object is one.
* The row of the vector representation in the matrix `S` is that of the unit object times the
  eigenvalues, and the quantum dimension of the vector representation is the eigenvalue at the unit.
* For `sp(2) = sl(2)` the matrix `S` is the one of affine `sl(2)`, and at level two the vector
  representation has dimension `√2`.
* The global dimension of the even part has a closed formula; at level zero it is one.
-/

namespace Published2.SymplecticLevel.Sanity

open Real Finset

/-- The angles `π l_i / (k + n + 1)`. -/
private noncomputable def angle (n k : ℕ) (μ : YoungDiagram) (i : Fin n) : ℝ :=
  π * shiftedWeight n μ i / (k + n + 1)

/-- For the empty diagram the shifted weight is `ρ = (n, n - 1, …, 1)`. -/
theorem shiftedWeight_empty (n : ℕ) (i : Fin n) : shiftedWeight n ⊥ i = n - i :=
  shiftedWeight_bot n i

/-- The values at the simple coroots are those of the weight plus one. -/
theorem shiftedWeight_sub (n : ℕ) (μ : YoungDiagram) (i : ℕ) (hi : i + 1 < n) :
    (shiftedWeight n μ ⟨i, by omega⟩ : ℤ) - shiftedWeight n μ ⟨i + 1, hi⟩ =
      μ.rowLen i - μ.rowLen (i + 1) + 1 := by
  simp only [shiftedWeight]
  omega

private theorem det_sineMatrix_bot (n k : ℕ) (μ : YoungDiagram) :
    (sineMatrix n k μ ⊥).det = (Equiv.Perm.sign (Fin.revPerm (n := n)) : ℝ) *
      ((∏ i, sin (angle n k μ i)) *
        ∏ i, ∏ j ∈ Ioi i, (2 * cos (angle n k μ j) - 2 * cos (angle n k μ i))) := by
  rw [← TensorCat.SymplecticLevel.sineDet_succ_eq_prod, ← Matrix.det_permute,
    ← Matrix.det_transpose]
  congr 1
  ext i j
  simp only [sineMatrix, shiftedWeight_bot, angle, Matrix.transpose_apply, Matrix.of_apply,
    Matrix.submatrix_apply, Fin.revPerm_apply, id_eq, Fin.val_rev]
  congr 1
  have h := i.isLt
  rw [Nat.cast_sub h.le, Nat.cast_sub h]
  push_cast
  ring

private theorem angle_bot_mem (n k : ℕ) (i : Fin n) : angle n k ⊥ i ∈ Set.Ioo 0 π := by
  have h := i.isLt
  have h0 : (0 : ℝ) < k + n + 1 := by positivity
  have h1 : 0 < (shiftedWeight n ⊥ i : ℝ) := by
    rw [shiftedWeight_bot]
    exact_mod_cast Nat.sub_pos_of_lt h
  refine ⟨by unfold angle; positivity, ?_⟩
  rw [angle, div_lt_iff₀ h0]
  refine mul_lt_mul_of_pos_left ?_ pi_pos
  rw [shiftedWeight_bot]
  have : ((n - i : ℕ) : ℝ) ≤ n := by exact_mod_cast Nat.sub_le _ _
  have hk : (0 : ℝ) ≤ k := k.cast_nonneg
  linarith

private theorem angle_bot_lt (n k : ℕ) {i j : Fin n} (hij : i < j) :
    angle n k ⊥ j < angle n k ⊥ i := by
  have h0 : (0 : ℝ) < k + n + 1 := by positivity
  unfold angle
  gcongr
  rw [shiftedWeight_bot, shiftedWeight_bot]
  exact Nat.sub_lt_sub_left i.isLt hij

/-- The entry of the matrix `S` at two empty diagrams is not zero before the normalisation. -/
theorem det_sineMatrix_ne_zero (n k : ℕ) : (sineMatrix n k ⊥ ⊥).det ≠ 0 := by
  rw [det_sineMatrix_bot]
  refine mul_ne_zero (by simp) (mul_ne_zero ?_ ?_)
  · exact prod_ne_zero_iff.2 fun i _ => (sin_pos_of_mem_Ioo (angle_bot_mem n k i)).ne'
  · refine prod_ne_zero_iff.2 fun i _ => prod_ne_zero_iff.2 fun j hj => ?_
    have h := strictAntiOn_cos (Set.Ioo_subset_Icc_self (angle_bot_mem n k j))
      (Set.Ioo_subset_Icc_self (angle_bot_mem n k i)) (angle_bot_lt n k (mem_Ioi.1 hj))
    linarith

/-- The unit object has dimension one. -/
theorem quantumDimension_bot (n k : ℕ) : quantumDimension n k ⊥ = 1 :=
  div_self (det_sineMatrix_ne_zero n k)

/-- **The product formula**: the quantum dimension is the product of
`[(λ + ρ, α)] / [(ρ, α)]` over the positive roots `α`, which are `2 e_i` and `e_i ± e_j`. -/
theorem quantumDimension_eq_prod (n k : ℕ) (μ : YoungDiagram) :
    let s (x : ℝ) : ℝ := sin (π * x / (2 * (k + n + 1)))
    let l (i : Fin n) : ℝ := shiftedWeight n μ i
    let r (i : Fin n) : ℝ := shiftedWeight n ⊥ i
    quantumDimension n k μ = (∏ i, s (2 * l i) / s (2 * r i)) *
      ∏ i, ∏ j ∈ Ioi i, s (l i - l j) / s (r i - r j) * (s (l i + l j) / s (r i + r j)) := by
  intro s l r
  have h0 : (k : ℝ) + n + 1 ≠ 0 := by positivity
  have h1 : ∀ (ν : YoungDiagram) (i : Fin n), sin (angle n k ν i) = s (2 * shiftedWeight n ν i) :=
    fun ν i => by
      simp only [s, angle]
      congr 1
      field_simp
  have h2 : ∀ (ν : YoungDiagram) (i j : Fin n),
      2 * cos (angle n k ν j) - 2 * cos (angle n k ν i) =
        4 * (s (shiftedWeight n ν i - shiftedWeight n ν j) *
          s (shiftedWeight n ν i + shiftedWeight n ν j)) := fun ν i j => by
    rw [← mul_sub, cos_sub_cos]
    have e1 : (angle n k ν j + angle n k ν i) / 2 =
        π * (shiftedWeight n ν i + shiftedWeight n ν j) / (2 * (k + n + 1)) := by
      simp only [angle]
      field_simp
      ring
    have e2 : (angle n k ν j - angle n k ν i) / 2 =
        -(π * (shiftedWeight n ν i - shiftedWeight n ν j) / (2 * (k + n + 1))) := by
      simp only [angle]
      field_simp
      ring
    rw [e1, e2, sin_neg]
    simp only [s]
    ring
  have h3 : (Equiv.Perm.sign (Fin.revPerm (n := n)) : ℝ) ≠ 0 := by simp
  rw [quantumDimension, sMatrix, det_sineMatrix_bot, det_sineMatrix_bot, mul_div_mul_left _ _ h3,
    mul_div_mul_comm, ← prod_div_distrib, ← prod_div_distrib]
  congr 1
  · exact prod_congr rfl fun i _ => by rw [h1, h1]
  · refine prod_congr rfl fun i _ => ?_
    rw [← prod_div_distrib]
    refine prod_congr rfl fun j _ => ?_
    rw [h2, h2, mul_div_mul_left _ _ four_ne_zero, mul_div_mul_comm]

/-- The diagram of the vector representation. -/
abbrev oneBox : YoungDiagram :=
  YoungDiagram.ofRowLens [1] (by decide)

private theorem rowLen_oneBox (i : ℕ) : oneBox.rowLen i = if i = 0 then 1 else 0 := by
  rw [YoungDiagram.rowLen, Nat.find_eq_iff]
  split_ifs with h <;> simp [YoungDiagram.mem_ofRowLens, h]

private theorem det_sineMatrix_eq (n k : ℕ) (μ ν : YoungDiagram) :
    (sineMatrix n k μ ν).det = TensorCat.SymplecticLevel.sineDet (angle n k ν)
      fun b => (shiftedWeight n μ b : ℝ) := by
  rw [← Matrix.det_transpose]
  unfold TensorCat.SymplecticLevel.sineDet
  congr 1
  ext i j
  simp only [sineMatrix, angle, Matrix.transpose_apply, Matrix.of_apply]
  congr 1
  ring

/-- **The eigenvalues**: the row of the vector representation in the matrix `S` is that of the unit
object multiplied by the eigenvalues. -/
theorem sMatrix_oneBox (n k : ℕ) (ν : YoungDiagram) :
    sMatrix (n + 1) k oneBox ν = vectorEigenvalue (n + 1) k ν * sMatrix (n + 1) k ⊥ ν := by
  let θ : Fin (n + 1) → ℝ := angle (n + 1) k ν
  let c : Fin (n + 1) → ℝ := fun b => shiftedWeight (n + 1) ⊥ b
  have hc : ∀ b : Fin (n + 1), c b = n + 1 - b := fun b => by
    simp only [c, shiftedWeight_bot]
    rw [Nat.cast_sub b.isLt.le]
    push_cast
    ring
  have hminus : ∀ b : Fin (n + 1),
      TensorCat.SymplecticLevel.sineDet θ (Function.update c b (c b - 1)) = 0 := fun b => by
    rcases eq_or_ne b (Fin.last n) with rfl | hb
    · refine TensorCat.SymplecticLevel.sineDet_eq_zero_of_sin_eq_zero (i := Fin.last n) fun a => ?_
      simp [hc]
    · have hb' : (b : ℕ) + 1 < n + 1 := by
        have := Fin.val_lt_last hb
        omega
      have hne : (⟨b + 1, hb'⟩ : Fin (n + 1)) ≠ b := fun e => by simpa using congrArg Fin.val e
      refine TensorCat.SymplecticLevel.sineDet_eq_zero_of_eq (i := b) (j := ⟨b + 1, hb'⟩) hne.symm ?_
      rw [Function.update_self, Function.update_of_ne hne, hc, hc]
      push_cast
      ring
  have hplus : ∀ b : Fin (n + 1), b ≠ 0 →
      TensorCat.SymplecticLevel.sineDet θ (Function.update c b (c b + 1)) = 0 := fun b hb => by
    have hb0 : 0 < (b : ℕ) := Nat.pos_of_ne_zero fun h => hb (Fin.ext h)
    have hb' : (b : ℕ) - 1 < n + 1 := by omega
    have hne : (⟨b - 1, hb'⟩ : Fin (n + 1)) ≠ b := fun e => by
      have := congrArg Fin.val e
      simp only at this
      omega
    refine TensorCat.SymplecticLevel.sineDet_eq_zero_of_eq (i := b) (j := ⟨b - 1, hb'⟩) hne.symm ?_
    rw [Function.update_self, Function.update_of_ne hne, hc, hc]
    rw [Nat.cast_sub hb0]
    push_cast
    ring
  have h := TensorCat.SymplecticLevel.sum_sineDet_shift θ c
  rw [Finset.sum_eq_single 0 (fun b _ hb => by rw [hplus b hb, hminus, add_zero]) (by simp),
    hminus, add_zero] at h
  have hbox : (fun b => (shiftedWeight (n + 1) oneBox b : ℝ)) = Function.update c 0 (c 0 + 1) := by
    funext b
    rcases eq_or_ne b 0 with rfl | hb
    · rw [Function.update_self, hc]
      simp [shiftedWeight, rowLen_oneBox]
      ring
    · rw [Function.update_of_ne hb]
      have : (b : ℕ) ≠ 0 := fun h => hb (Fin.ext h)
      simp only [c, shiftedWeight_bot]
      simp [shiftedWeight, rowLen_oneBox, this]
  rw [sMatrix, sMatrix, ← mul_div_assoc, det_sineMatrix_eq _ _ oneBox, hbox,
    det_sineMatrix_eq _ _ ⊥ ν]
  exact congrArg (· / _) h

/-- The quantum dimension of the vector representation. -/
theorem quantumDimension_oneBox (n k : ℕ) :
    quantumDimension (n + 1) k (YoungDiagram.ofRowLens [1] (by decide)) =
      vectorEigenvalue (n + 1) k ⊥ := by
  have h := sMatrix_oneBox n k ⊥
  rwa [← quantumDimension, ← quantumDimension, quantumDimension_bot, mul_one] at h

/-- **Rank one**: for `sp(2) = sl(2)` the matrix `S` is that of affine `sl(2)`, normalised. -/
theorem sMatrix_one (k : ℕ) (a b : Fin (k + 1)) {μ ν : YoungDiagram} (hμ : μ.rowLen 0 = a)
    (hν : ν.rowLen 0 = b) :
    (sMatrix 1 k μ ν : ℂ) = AffineSl2.sMatrix k a b / AffineSl2.sMatrix k 0 0 := by
  have h0 : ((Real.sqrt (2 / (k + 2)) : ℝ) : ℂ) ≠ 0 := by
    have : (0 : ℝ) < 2 / (k + 2) := by positivity
    exact_mod_cast (Real.sqrt_pos.2 this).ne'
  have h : ∀ x y : YoungDiagram, (sineMatrix 1 k x y).det =
      sin (π * ((x.rowLen 0 + 1) * (y.rowLen 0 + 1)) / (k + 2)) := fun x y => by
    rw [Matrix.det_fin_one]
    simp only [sineMatrix, shiftedWeight, Matrix.of_apply]
    congr 1
    push_cast
    norm_num
    ring
  have hbot : (⊥ : YoungDiagram).rowLen 0 = 0 := by simp [YoungDiagram.rowLen]
  simp only [sMatrix, h, AffineSl2.sMatrix, Matrix.of_apply, hμ, hν, hbot]
  push_cast
  rw [mul_div_mul_left _ _ h0]
  simp

/-- At level two the vector representation of `sp(2)` has the dimension `√2`. -/
theorem quantumDimension_one_two :
    quantumDimension 1 2 (YoungDiagram.ofRowLens [1] (by decide)) = √2 := by
  refine (quantumDimension_oneBox 0 2).trans ?_
  have h : π * ((shiftedWeight 1 ⊥ 0 : ℕ) : ℝ) / ((2 : ℕ) + (1 : ℕ) + 1) = π / 4 := by
    rw [shiftedWeight_bot]
    norm_num
  rw [vectorEigenvalue, Fin.sum_univ_one, h, cos_pi_div_four]
  ring

/-- **The closed formula** for the global dimension of the even part. -/
theorem evenGlobalDimension_formula (n k : ℕ) (hn : 0 < n) (hk : 0 < k) :
    evenGlobalDimension n k =
      (((k : ℝ) + n + 1) / 2) ^ n / (2 * (sineMatrix n k ⊥ ⊥).det ^ 2) :=
  evenGlobalDimension_eq hn hk

/-- At level zero only the unit object is left. -/
theorem evenGlobalDimension_level_zero : evenGlobalDimension 1 0 = 1 := by
  have h : {μ | μ ∈ TubaWenzl.symplecticLabels 1 0 ∧ Even μ.card} = {⊥} := by
    refine Set.eq_singleton_iff_unique_mem.2 ⟨⟨⟨?_, ?_⟩, ?_⟩, fun μ hμ => ?_⟩
    · simpa [YoungDiagram.colLen] using ⟨0, Nat.zero_le 1⟩
    · simp [YoungDiagram.rowLen]
    · exact ⟨0, rfl⟩
    · have h0 : ∀ i, μ.rowLen i = 0 := fun i =>
        Nat.le_zero.1 ((μ.rowLen_anti 0 i (Nat.zero_le i)).trans hμ.1.2)
      refine YoungDiagram.ext (Finset.eq_empty_of_forall_notMem fun ⟨i, j⟩ hc => ?_)
      have := YoungDiagram.mem_iff_lt_rowLen.1 ((YoungDiagram.mem_cells _).1 hc)
      rw [h0] at this
      exact Nat.not_lt_zero j this
  rw [evenGlobalDimension, h, finsum_mem_singleton, quantumDimension_bot, one_pow]

end Published2.SymplecticLevel.Sanity
