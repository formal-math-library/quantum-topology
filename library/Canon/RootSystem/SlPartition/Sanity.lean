/-
Tests for the weights and quantum dimensions of sl(N) given by partitions.
-/
import Canon.RootSystem.SlPartition
import Canon.QuantumGroup.GlCartan
import Canon.RootSystem.QuantumDimension.Sanity
import Canon.Lemmas.Tilting.LowRank.CartanData
import Canon.Lemmas.Homfly.TorusPlethysm.SlValue

/-!
# Tests for partitions and modules of `sl(N)`

* the weights of columns (the fundamental weights), rows and mixed diagrams, their dominance
  and their invariance under adding a full column; every dominant weight is one of them;
* the datum is the simple one of type `A_(N-1)` with the square length `2` on every root;
* quantum dimensions: the trivial module for every `N`, rows for `sl(2)`, the vector and adjoint
  modules of `sl(3)`, the determinant, and zero exactly beyond `N` rows;
* for every `N`, at the parameter `s`, the Schur function of the diagram in
  `s ^ (1 - N), s ^ (3 - N), …, s ^ (N - 1)`, and so `[N]` for the cell.
-/

namespace QuantumGroup.SlPartitionSanity

open YoungDiagram RatFunc

/-- A row length is determined by the cells of the row. -/
theorem rowLen_eq {μ : YoungDiagram} {i k : ℕ} (H : ∀ j, (i, j) ∈ μ ↔ j < k) : μ.rowLen i = k :=
  eq_of_forall_lt_iff fun j => by rw [← mem_iff_lt_rowLen, H]

/-- A column length is determined by the cells of the column. -/
theorem colLen_eq {μ : YoungDiagram} {j k : ℕ} (H : ∀ i, (i, j) ∈ μ ↔ i < k) : μ.colLen j = k :=
  eq_of_forall_lt_iff fun i => by rw [← mem_iff_lt_colLen, H]

/-- The row lengths of a diagram given by their list. -/
theorem rowLen_list (w : List ℕ) (hw : w.SortedGE) (i : ℕ) :
    (ofRowLens w hw).rowLen i = w.getD i 0 :=
  rowLen_eq fun j => by
    rcases lt_or_ge i w.length with h | h
    · simp [mem_ofRowLens, h]
    · simp [mem_ofRowLens, Nat.not_lt.2 h, List.getD_eq_getElem?_getD]

/-- The weights of small diagrams. -/
theorem slWeight_values :
    (ofRowLens [2, 1] (by decide)).slWeight 3 = ![1, 1] ∧
      (ofRowLens [1] (by decide)).slWeight 3 = ![1, 0] ∧
      (ofRowLens [1, 1] (by decide)).slWeight 3 = ![0, 1] ∧
      (ofRowLens [5, 3] (by decide)).slWeight 2 = ![2] := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> funext i <;> fin_cases i <;>
    simp [slWeight, rowLen_list]

/-- The weight of a diagram is dominant. -/
theorem slWeight_dominant (μ : YoungDiagram) (N : ℕ) (i : Fin (N - 1)) : 0 ≤ μ.slWeight N i := by
  simp only [slWeight, sub_nonneg, Int.ofNat_le]
  exact μ.rowLen_anti _ _ (Nat.le_succ _)

/-- Diagrams that differ by one full column of `N` cells have the same weight. -/
theorem slWeight_add_column (μ ν : YoungDiagram) (N : ℕ)
    (h : ∀ i, i < N → ν.rowLen i = μ.rowLen i + 1) : ν.slWeight N = μ.slWeight N := by
  funext i
  simp only [slWeight, h i.1 (by omega), h (i.1 + 1) (by omega)]
  push_cast
  ring

/-- The datum of `sl(4)`. -/
theorem slDatum_values :
    (slDatum 4).cartan = !![2, -1, 0; -1, 2, -1; 0, -1, 2] ∧ ∀ i, (slDatum 4).d i = 1 :=
  ⟨by decide, fun _ => rfl⟩

/-- The Cartan datum of `sl(N)` is that of `gl(N)`. -/
theorem slDatum_eq_glCartan (N : ℕ) : slDatum N = glCartan N :=
  rfl

/-- The datum of `sl(N)` is simple for `N ≥ 2`. -/
theorem isSimple_slDatum {N : ℕ} (hN : 2 ≤ N) : (slDatum N).IsSimple :=
  CartanDatum.isSimple_typeA (by omega)

/-- The trivial module has quantum dimension `1`, also for `N = 1`. -/
theorem slQuantumDimension_trivial :
    slQuantumDimension 1 (ofRowLens [3] (by decide)) = 1 ∧
      slQuantumDimension 2 (ofRowLens [1, 1] (by decide)) = 1 := by
  refine ⟨?_, ?_⟩
  · rw [slQuantumDimension, if_pos (colLen_eq (k := 1) fun i => by
      rcases i with _ | i <;> simp [mem_ofRowLens]).le, if_pos le_rfl]
  · rw [slQuantumDimension, if_pos (colLen_eq (k := 2) fun i => by
      rcases i with _ | _ | i <;> simp [mem_ofRowLens]).le, if_neg (by decide)]
    rw [show (ofRowLens [1, 1] (by decide)).slWeight 2 = 0 from funext fun i => by
      fin_cases i; simp [slWeight, rowLen_list]]
    exact CartanDatum.QuantumDimensionSanity.quantumDimension_zero (isSimple_slDatum le_rfl)

/-- The vector module of `sl(2)` has quantum dimension `v + v⁻¹`. -/
theorem slQuantumDimension_two :
    slQuantumDimension 2 (ofRowLens [1] (by decide)) = (X : RatFunc ℚ) + X⁻¹ := by
  rw [slQuantumDimension, if_pos ((colLen_eq (k := 1) fun i => by
      rcases i with _ | i <;> simp [mem_ofRowLens]).le.trans (by decide)), if_neg (by decide)]
  rw [show (ofRowLens [1] (by decide)).slWeight 2 = ![1] from funext fun i => by
    fin_cases i; simp [slWeight, rowLen_list]]
  exact CartanDatum.QuantumDimensionSanity.quantumDimension_typeA1_one

/-- A row of `n + 1` cells for `sl(2)` has quantum dimension `[n + 2]`. -/
theorem slQuantumDimension_row (n : ℕ) :
    slQuantumDimension 2 (ofRowLens [n + 1] (List.Pairwise.sortedGE (List.pairwise_singleton _ _)))
      = ((X : RatFunc ℚ) ^ ((n + 1 : ℕ) + 1 : ℤ) - X ^ (-((n + 1 : ℕ) + 1 : ℤ))) /
        (X ^ (1 : ℤ) - X ^ (-1 : ℤ)) := by
  rw [slQuantumDimension, if_pos ((colLen_eq (k := 1) fun i => by
      rcases i with _ | i <;> simp [mem_ofRowLens]).le.trans (by decide)), if_neg (by decide)]
  rw [show (ofRowLens [n + 1] (List.Pairwise.sortedGE (List.pairwise_singleton _ _))).slWeight 2 =
      ![((n + 1 : ℕ) : ℤ)] from funext fun i => by
    fin_cases i; simp [slWeight, rowLen_list]]
  exact CartanDatum.QuantumDimensionSanity.quantumDimension_typeA1 (n + 1)

/-- The vector and adjoint modules of `sl(3)`. -/
theorem slQuantumDimension_three :
    slQuantumDimension 3 (ofRowLens [1] (by decide)) = (X : RatFunc ℚ) ^ 2 + 1 + (X ^ 2)⁻¹ ∧
      slQuantumDimension 3 (ofRowLens [2, 1] (by decide)) =
        (X : RatFunc ℚ) ^ 4 + 2 * X ^ 2 + 2 + 2 * (X ^ 2)⁻¹ + (X ^ 4)⁻¹ := by
  refine ⟨?_, ?_⟩
  · rw [slQuantumDimension, if_pos ((colLen_eq (k := 1) fun i => by
        rcases i with _ | i <;> simp [mem_ofRowLens]).le.trans (by decide)), if_neg (by decide),
      slWeight_values.2.1]
    exact CartanDatum.QuantumDimensionSanity.quantumDimension_typeA2_fundamental
  · rw [slQuantumDimension, if_pos ((colLen_eq (k := 2) fun i => by
        rcases i with _ | _ | i <;> simp [mem_ofRowLens]).le.trans (by decide)), if_neg (by decide),
      slWeight_values.1]
    exact CartanDatum.QuantumDimensionSanity.quantumDimension_typeA2_adjoint

/-- More rows than `N` give the zero module. -/
theorem slQuantumDimension_eq_zero :
    slQuantumDimension 2 (ofRowLens [1, 1, 1] (by decide)) = 0 := by
  rw [slQuantumDimension, if_neg]
  rw [colLen_eq (k := 3) fun i => by rcases i with _ | _ | _ | i <;> simp [mem_ofRowLens]]
  omega

/-- The Cartan matrices of `sl(2)` and `sl(3)`. -/
theorem cartan_slDatum_two_three :
    (slDatum 2).cartan = (!![2] : Matrix (Fin 1) (Fin 1) ℤ) ∧
      (slDatum 3).cartan = (!![2, -1; -1, 2] : Matrix (Fin 2) (Fin 2) ℤ) := by
  decide

/-- For `N = 1` there is no simple root, so the datum is not that of a simple Lie algebra. -/
theorem not_isSimple_slDatum_one : ¬ (slDatum 1).IsSimple := fun h => by
  obtain ⟨i, -⟩ := h.2.2
  exact i.elim0

/-- The empty diagram gives the trivial module, of quantum dimension `1`, for every `N`. -/
theorem slQuantumDimension_bot (N : ℕ) : slQuantumDimension N ⊥ = 1 := by
  have hc : (⊥ : YoungDiagram).colLen 0 = 0 := colLen_eq fun i => by simp
  rw [slQuantumDimension, if_pos (by omega)]
  split_ifs with h
  · rfl
  · have h0 : ∀ i, (⊥ : YoungDiagram).rowLen i = 0 := fun i => rowLen_eq fun j => by simp
    rw [show (⊥ : YoungDiagram).slWeight N = 0 from funext fun i => by simp [slWeight, h0]]
    exact CartanDatum.QuantumDimensionSanity.quantumDimension_zero (isSimple_slDatum (by omega))

/-- The value is not zero exactly for the diagrams with at most `N` rows. -/
theorem slQuantumDimension_ne_zero_iff (N : ℕ) (μ : YoungDiagram) :
    slQuantumDimension N μ ≠ 0 ↔ μ.colLen 0 ≤ N := by
  rw [slQuantumDimension]
  split_ifs with h h'
  · simp [h]
  · exact iff_of_true (CartanDatum.QuantumDimensionSanity.quantumDimension_ne_zero
      (isSimple_slDatum (by omega)) (slWeight_dominant μ N)) h
  · simp [h]

/-- Read at the parameter `s = v ^ N`, the quantum dimension is the Schur function of the diagram
in `s ^ (1 - N), s ^ (3 - N), …, s ^ (N - 1)`: the character at the source's special value. -/
theorem slQuantumDimension_eq_schur {N : ℕ} (hN : 0 < N) (μ : YoungDiagram)
    (φ : MvPolynomial ℕ ℤ →+* RatFunc ℚ)
    (hφ : ∀ j, φ (MvPolynomial.X j) = JacobiTrudi.completeHom
      (fun a : Fin N => (((Units.mk0 (X : RatFunc ℚ) X_ne_zero ^ N) ^ (2 * (a : ℤ) + 1 - N) :
        (RatFunc ℚ)ˣ) : RatFunc ℚ)) (j + 1)) :
    φ (SymmetricFunction.schur ℤ μ) =
      RatFunc.eval (algebraMap ℚ (RatFunc ℚ)) (X ^ N) (slQuantumDimension N μ) := by
  have h := Homfly.TorusPlethysm.jtDet_eq_slQuantumDimension one_pos hN μ
  simp only [one_mul] at h
  rw [JacobiTrudi.map_schur φ (JacobiTrudi.completeHom_zero _) hφ μ le_rfl, ← h]
  rfl

/-- For every `N` the cell has the quantum dimension `[N] = (s^N - s^(-N)) / (s - s⁻¹)`, at
`s = v ^ N`. -/
theorem slQuantumDimension_cell {N : ℕ} (hN : 0 < N) :
    RatFunc.eval (algebraMap ℚ (RatFunc ℚ)) (X ^ N)
        (slQuantumDimension N (ofRowLens [1] (by decide))) * (X ^ (N : ℤ) - X ^ (-(N : ℤ))) =
      X ^ ((N : ℤ) * N) - X ^ (-((N : ℤ) * N)) := by
  set u : (RatFunc ℚ)ˣ := Units.mk0 X X_ne_zero
  rw [← slQuantumDimension_eq_schur hN _ (MvPolynomial.eval₂Hom (Int.castRingHom _) fun j =>
    JacobiTrudi.completeHom
      (fun a : Fin N => (((u ^ N) ^ (2 * (a : ℤ) + 1 - N) : (RatFunc ℚ)ˣ) : RatFunc ℚ)) (j + 1))
    fun j => MvPolynomial.eval₂Hom_X' _ _ j]
  have hc : (ofRowLens [1] (by decide)).colLen 0 = 1 :=
    colLen_eq fun i => by rcases i with _ | i <;> simp [mem_ofRowLens]
  rw [SymmetricFunction.schur, ← Matrix.det_reindex_self (finCongr hc), Matrix.det_unique]
  simp only [Matrix.reindex_apply, Matrix.submatrix_apply, Matrix.of_apply]
  simp only [finCongr_symm, finCongr_apply, Fin.default_eq_zero, Fin.val_cast, Fin.val_zero,
    rowLen_list, List.getD_cons_zero, SymmetricFunction.complete]
  norm_num
  have h := JacobiTrudi.completeHom_zpow_mul_prod (C := RatFunc ℚ) (u ^ N) N 1
  simpa [u, ← zpow_natCast, ← zpow_mul, Units.val_zpow_eq_zpow_val] using h

/-- All simple roots of `sl(N)` have the square length `2`, for every `N`. -/
theorem d_slDatum (N : ℕ) (i : Fin (N - 1)) : (slDatum N).d i = 1 := rfl

/-- A column of `k + 1` cells gives the fundamental weight `ω_(k+1)`, so `k + 1 = N - 1` cells give
the dual of the vector module. -/
theorem slWeight_column {N k : ℕ} (hk : k < N - 1) :
    (ofRowLens (List.replicate (k + 1) 1)
        (List.Pairwise.sortedGE (List.pairwise_replicate.2 (Or.inr le_rfl)))).slWeight N =
      Pi.single (⟨k, hk⟩ : Fin (N - 1)) 1 := by
  funext i
  have h : ∀ j, (List.replicate (k + 1) 1).getD j 0 = if j < k + 1 then 1 else 0 := fun j => by
    rw [List.getD_eq_getElem?_getD, List.getElem?_replicate]
    split_ifs <;> rfl
  simp only [slWeight, rowLen_list, h, Pi.single_apply, Fin.ext_iff]
  split_ifs <;> first | rfl | omega

/-- The product with the highest root: the coordinates sum to `μ_0 - μ_(N-1)`. -/
theorem sum_slWeight (μ : YoungDiagram) (N : ℕ) :
    ∑ i, μ.slWeight N i = (μ.rowLen 0 : ℤ) - μ.rowLen (N - 1) := by
  simp only [slWeight]
  rw [Fin.sum_univ_eq_sum_range (fun i => (μ.rowLen i : ℤ) - μ.rowLen (i + 1)),
    Finset.sum_range_sub']

/-- Every dominant weight of `sl(N)` is that of a diagram with less than `N` rows. -/
theorem exists_slWeight_eq {N : ℕ} (hN : 0 < N) (w : Fin (N - 1) → ℤ) (hw : ∀ i, 0 ≤ w i) :
    ∃ μ : YoungDiagram, μ.colLen 0 < N ∧ μ.slWeight N = w := by
  let g : ℕ → ℕ := fun j => if h : j < N - 1 then (w ⟨j, h⟩).toNat else 0
  let f : ℕ → ℕ := fun i => ∑ j ∈ Finset.Ico i (N - 1), g j
  have hf : Antitone f := fun a b hab =>
    Finset.sum_le_sum_of_subset (Finset.Ico_subset_Ico_left hab)
  have hsorted : (List.ofFn fun i : Fin (N - 1) => f i).SortedGE :=
    List.sortedGE_ofFn_iff.2 fun a b hab => hf hab
  have hrow : ∀ i, (ofRowLens _ hsorted).rowLen i = f i := fun i => by
    rw [rowLen_list]
    rcases lt_or_ge i (N - 1) with h | h
    · rw [List.getD_eq_getElem _ _ (by simpa using h), List.getElem_ofFn]
    · rw [List.getD_eq_default _ _ (by simpa using h)]
      simp [f, Finset.Ico_eq_empty (not_lt.2 h)]
  refine ⟨ofRowLens _ hsorted, ?_, funext fun i => ?_⟩
  · by_contra hc
    have h1 := mem_iff_lt_rowLen.1 (mem_iff_lt_colLen.2
      (show N - 1 < (ofRowLens _ hsorted).colLen 0 by omega))
    simp [hrow, f] at h1
  · show ((ofRowLens _ hsorted).rowLen i : ℤ) - _ = w i
    have hs : f i = g i + f (i + 1) := by
      simp only [f]
      exact Finset.sum_eq_sum_Ico_succ_bot i.2 _
    have hg : (g i : ℤ) = w i := by simp [g, i.2, hw i]
    rw [hrow, hrow, hs]
    push_cast
    linarith

end QuantumGroup.SlPartitionSanity
