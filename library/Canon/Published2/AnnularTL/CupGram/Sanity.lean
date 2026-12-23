/-
Tests of the Gram matrix of the cups around a lowest weight vector.
-/
import Canon.Lemmas.Links2.AnnularTL.CapGram
import Canon.PlanarAlgebra.AnnularTL.LowestWeight
import Canon.Published2.AnnularTL.CupGram
import Mathlib.LinearAlgebra.Matrix.Gershgorin

/-!
# Tests of the Gram matrix of the cups

In every Hilbert representation of the annular tangles the matrix gives the inner products of the
vectors that one cup around a lowest weight vector gives.  It is invertible for `δ > 2`; for the weight
two and the eigenvalue `-1` it is singular at `δ = √3`.
-/

namespace Published2.AnnularTL.CupGramSanity

open _root_.AnnularTL _root_.AnnularTL.HilbertRep
open scoped InnerProductSpace ComplexConjugate

universe u

variable {δ : ℝ} {V : ShadedRep.{u} δ} {k : ℕ+} {ω : ℂ} {ψ : V.space (.marked k)}

/-- The entries: neighbours on a circle, with `ω` where the last place meets the first one. -/
theorem cupGram_apply (i j : Fin (2 * (k : ℕ) + 2)) : cupGram k δ ω i j =
    if i = j then 1 else
    if (i : ℕ) + 1 = j ∨ (j : ℕ) + 1 = i then (δ : ℂ)⁻¹ else
    if (i : ℕ) = 2 * k + 1 ∧ (j : ℕ) = 0 then ω * (δ : ℂ)⁻¹ else
    if (j : ℕ) = 2 * k + 1 ∧ (i : ℕ) = 0 then conj ω * (δ : ℂ)⁻¹ else 0 := by
  have hk := k.pos
  simp only [cupGram, Matrix.add_apply, Matrix.smul_apply, Matrix.conjTranspose_apply, Matrix.of_apply,
    Matrix.one_apply, smul_eq_mul]
  rcases eq_or_ne i j with rfl | hij
  · rw [if_pos rfl, if_pos rfl, if_neg (by omega), if_neg (by omega)]
    simp
  have hij' : (i : ℕ) ≠ j := fun h => hij (Fin.ext h)
  rw [if_neg hij, if_neg hij]
  by_cases h1 : (i : ℕ) + 1 = j
  · rw [if_pos h1, if_neg (by omega), if_neg (by omega), if_pos (Or.inl h1)]
    simp
  by_cases h2 : (j : ℕ) + 1 = i
  · rw [if_neg h1, if_neg (by omega), if_pos h2, if_pos (Or.inr h2)]
    simp
  rw [if_neg h1, if_neg h2, if_neg (by omega : ¬((i : ℕ) + 1 = j ∨ (j : ℕ) + 1 = i))]
  by_cases h3 : (i : ℕ) = 2 * k + 1 ∧ (j : ℕ) = 0
  · rw [if_pos h3, if_neg (by omega), if_pos h3]
    simp [mul_comm]
  by_cases h4 : (j : ℕ) = 2 * k + 1 ∧ (i : ℕ) = 0
  · rw [if_neg h3, if_pos h4, if_neg h3, if_pos h4]
    simp [mul_comm]
  rw [if_neg h3, if_neg h4, if_neg h3, if_neg h4]
  simp

/-- The inner product of two cup vectors is the one of the lowest weight vector with its image under
the glued caps. -/
theorem inner_capVector_eq (i j : Fin (2 * (k : ℕ) + 2)) {G : ShadedDiagram (.marked k) (.marked k)}
    (hG : (ShadedDiagram.cap k i).1.comp (ShadedDiagram.cap k j).1.adjoint = G.1) :
    ⟪capVector V ψ i, capVector V ψ j⟫_ℂ =
      (δ : ℂ) ^ (ShadedDiagram.cap k i).1.circles (ShadedDiagram.cap k j).1.adjoint *
        ⟪ψ, V.map G ψ⟫_ℂ := by
  set C := ShadedDiagram.cap k i
  set C' := ShadedDiagram.cap k j
  let C'a : ShadedDiagram (.marked k) (.marked (k + 1)) := ⟨C'.1.adjoint, C'.2.adjoint⟩
  obtain rfl : (⟨C.1.comp C'a.1, C.2.comp C'a.2⟩ : ShadedDiagram (.marked k) (.marked k)) = G :=
    Subtype.ext hG
  have hadj : ∀ (a : V.space (.marked k)) b,
      ⟪V.map (⟨C.1.adjoint, C.2.adjoint⟩ : ShadedDiagram _ _) a, b⟫_ℂ = ⟪a, V.map C b⟫_ℂ :=
    fun a b => by rw [← inner_conj_symm, ← V.inner_map C C.2.adjoint b a, inner_conj_symm]
  rw [capVector, capVector, hadj]
  have h := congr($(V.map_comp C C'a (C.2.comp C'a.2)) ψ)
  rw [ContinuousLinearMap.comp_apply] at h
  rw [h, smul_apply, inner_smul_right]

/-- A place that does not come next, not even when the last place is followed by the first one. -/
theorem ne_add_one {N : ℕ} {a b : Fin (N + 1)} (h : (a : ℕ) + 1 ≠ b)
    (h' : ¬((a : ℕ) = N ∧ (b : ℕ) = 0)) : b ≠ a + 1 := by
  rintro rfl
  rw [Fin.val_add_one] at h h'
  split_ifs at h h' with ha
  · exact h' ⟨congrArg Fin.val ha, rfl⟩
  · exact h rfl

/-- A glued diagram in which not all curves cross kills the lowest weight vectors. -/
theorem map_eq_zero (hψ : ψ ∈ V.lowestWeightVectors (.marked k))
    (G : ShadedDiagram (.marked k) (.marked k)) (hG : G.1.throughCount ≠ 2 * (k : ℕ)) :
    V.map G ψ = 0 := by
  obtain ⟨z, hz, C, E, hEC, hc⟩ := ShadedDiagram.exists_factor G hG
  have h : V.map C ψ = 0 := by
    simp only [lowestWeightVectors, Submodule.mem_iInf] at hψ
    exact hψ z hz C
  rw [← V.map_comp_map hEC hc, ContinuousLinearMap.comp_apply, h, map_zero]

/-- **The inner products of the cup vectors.**  For a lowest weight vector `ψ` of weight `k` and
rotation eigenvalue `ω` the matrix, multiplied with `δ` and the square of the length of `ψ`, gives the
inner products of the vectors that one cup around `ψ` gives. -/
theorem inner_capVector (hδ : δ ≠ 0) (hψ : ψ ∈ V.lowestWeightVectors (.marked k))
    (hω : V.map (ShadedDiagram.rho k) ψ = ω • ψ) (i j : Fin (2 * (k : ℕ) + 2)) :
    ⟪capVector V ψ i, capVector V ψ j⟫_ℂ = δ * cupGram k δ ω i j * ⟪ψ, ψ⟫_ℂ := by
  have hk := k.pos
  have hδ' : (δ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hδ
  have hid : V.map ⟨Diagram.id _, Diagram.isShaded_id (.marked k)⟩ ψ = ψ :=
    congr($(V.map_id (.marked k) (Diagram.isShaded_id _)) ψ)
  have hconj : conj ⟪ψ, ψ⟫_ℂ = ⟪ψ, ψ⟫_ℂ := inner_conj_symm ψ ψ
  -- neighbouring places
  have hnext : ∀ i j : Fin (2 * (k : ℕ) + 2), (i : ℕ) + 1 = j →
      ⟪capVector V ψ i, capVector V ψ j⟫_ℂ = ⟪ψ, ψ⟫_ℂ := by
    intro i j h
    have hG := Diagram.capAt_comp_adjoint_succ (n := 2 * (k : ℕ)) (i := (i : ℕ)) (j := (j : ℕ))
      (by omega) 0 (by omega)
    rw [mul_zero, Diagram.rotation_zero] at hG
    rw [inner_capVector_eq i j (G := ⟨Diagram.id _, Diagram.isShaded_id (.marked k)⟩) hG, hid,
      ShadedDiagram.circles_cap_comp_of_ne k (by omega), pow_zero, one_mul]
  -- the last and the first place
  have hturn : ∀ i j : Fin (2 * (k : ℕ) + 2), (i : ℕ) = 2 * k + 1 → (j : ℕ) = 0 →
      ⟪capVector V ψ i, capVector V ψ j⟫_ℂ = ω * ⟪ψ, ψ⟫_ℂ := by
    intro i j h h'
    have hG := Diagram.capAt_comp_adjoint_succ (n := 2 * (k : ℕ)) (i := (i : ℕ)) (j := (j : ℕ))
      (by omega) (-1) (by push_cast [h, h']; ring)
    rw [show (-2 * -1 : ℤ) = 2 by norm_num] at hG
    rw [inner_capVector_eq i j (G := ShadedDiagram.rho k) hG, hω,
      ShadedDiagram.circles_cap_comp_of_ne k (by omega), pow_zero, one_mul, inner_smul_right]
  rw [cupGram_apply]
  split_ifs with h1 h2 h3 h4
  · subst h1
    have hG := Diagram.capAt_comp_adjoint_self (n := 2 * (k : ℕ)) (by omega) (i : ℕ)
    rw [inner_capVector_eq i i (G := ⟨Diagram.id _, Diagram.isShaded_id (.marked k)⟩) hG, hid,
      show (ShadedDiagram.cap k i).1.circles (ShadedDiagram.cap k i).1.adjoint = 1 from
        Diagram.circles_capAt_self_eq (n := 2 * (k : ℕ)) (i : ℕ), pow_one, mul_one]
  · rw [mul_inv_cancel₀ hδ', one_mul]
    rcases h2 with h2 | h2
    · exact hnext i j h2
    · exact (inner_conj_symm _ _).symm.trans ((congrArg conj (hnext j i h2)).trans hconj)
  · rw [mul_left_comm, mul_inv_cancel₀ hδ', mul_one]
    exact hturn i j h3.1 h3.2
  · rw [mul_left_comm, mul_inv_cancel₀ hδ', mul_one]
    exact (inner_conj_symm _ _).symm.trans ((congrArg conj (hturn j i h4.1 h4.2)).trans
      (by rw [map_mul, hconj]))
  · let G : ShadedDiagram (.marked k) (.marked k) :=
      ⟨_, (ShadedDiagram.cap k i).2.comp (ShadedDiagram.cap k j).2.adjoint⟩
    have h0 : G.1.throughCount ≠ 2 * (k : ℕ) := ShadedDiagram.throughCount_cap_comp_ne k h1
      (ne_add_one (by omega) h3) (ne_add_one (by omega) h4)
    rw [inner_capVector_eq i j (G := G) rfl, map_eq_zero hψ G h0, inner_zero_right, mul_zero, mul_zero,
      zero_mul]

/-- For `δ > 2` the matrix is invertible, so that the cup vectors are linearly independent. -/
theorem det_ne_zero (hδ : 2 < δ) (hω : ‖ω‖ = 1) : (cupGram k δ ω).det ≠ 0 := by
  have hδ0 : 0 < δ⁻¹ := by positivity
  have hn : ‖(δ : ℂ)⁻¹‖ = δ⁻¹ := by rw [norm_inv, Complex.norm_real, Real.norm_of_nonneg (by linarith)]
  refine det_ne_zero_of_sum_row_lt_diag fun i => ?_
  have hle : ∀ j ∈ Finset.univ.erase i, ‖cupGram k δ ω i j‖ ≤
      (if j = i + 1 then δ⁻¹ else 0) + if j = i - 1 then δ⁻¹ else 0 := by
    intro j hj
    have hij := (Finset.ne_of_mem_erase hj).symm
    by_cases h1 : j = i + 1 ∨ j = i - 1
    · have h2 : δ⁻¹ ≤ (if j = i + 1 then δ⁻¹ else 0) + if j = i - 1 then δ⁻¹ else 0 := by
        split_ifs <;> first | linarith | tauto
      refine le_trans ?_ h2
      rw [cupGram_apply, if_neg hij]
      split_ifs <;> simp [hn, hω, hδ0.le]
    · have h2 : cupGram k δ ω i j = 0 := by
        have hN : ∀ a b : Fin (2 * (k : ℕ) + 2), ((a : ℕ) + 1 = b → b = a + 1) ∧
            ((a : ℕ) = 2 * k + 1 → (b : ℕ) = 0 → b = a + 1) := fun a b => by
          refine ⟨fun h => Fin.ext ?_, fun h h' => Fin.ext ?_⟩ <;> rw [Fin.val_add_one]
          · rw [if_neg fun ha => ?_, h]
            have := congrArg Fin.val ha
            rw [Fin.val_last] at this
            omega
          · rw [if_pos (Fin.ext h), h']
        have hji : i ≠ j + 1 := fun h => h1 (Or.inr (eq_sub_of_add_eq h.symm))
        rw [cupGram_apply, if_neg hij, if_neg, if_neg, if_neg]
        · exact fun h => hji ((hN j i).2 h.1 h.2)
        · exact fun h => h1 (Or.inl ((hN i j).2 h.1 h.2))
        · exact fun h => h.elim (fun h => h1 (Or.inl ((hN i j).1 h))) fun h => hji ((hN j i).1 h)
      rw [h2, norm_zero]
      split_ifs <;> positivity
  refine (Finset.sum_le_sum hle).trans_lt ((Finset.sum_le_sum_of_subset_of_nonneg
    (Finset.subset_univ _) fun j _ _ => by split_ifs <;> positivity).trans_lt ?_)
  rw [Finset.sum_add_distrib, Finset.sum_ite_eq' Finset.univ, Finset.sum_ite_eq' Finset.univ,
    if_pos (Finset.mem_univ _), if_pos (Finset.mem_univ _), cupGram_apply, if_pos rfl, norm_one,
    ← two_mul, ← div_eq_mul_inv, div_lt_one (by linarith)]
  exact hδ

/-- At `δ = √3` and `ω = -1` the cup vectors of weight two are linearly dependent: the coefficients are
the values of the cosine at the multiples of `5 π / 6`. -/
theorem sum_eq_zero (i : Fin 6) : ∑ j : Fin 6, cupGram 2 √3 (-1) i j *
    (![1, -√3 / 2, 1 / 2, 0, -1 / 2, √3 / 2] : Fin 6 → ℂ) j = 0 := by
  have h3 : ((√3 : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (by positivity)
  have h3' : ((√3 : ℝ) : ℂ) ^ 2 = 3 := by
    rw [← Complex.ofReal_pow, Real.sq_sqrt zero_le_three]
    norm_num
  have h : ∀ j : Fin 6, cupGram 2 √3 (-1) i j = if i = j then (1 : ℂ) else
      if (i : ℕ) + 1 = j ∨ (j : ℕ) + 1 = i then ((√3 : ℝ) : ℂ)⁻¹ else
      if (i : ℕ) = 5 ∧ (j : ℕ) = 0 then -((√3 : ℝ) : ℂ)⁻¹ else
      if (j : ℕ) = 5 ∧ (i : ℕ) = 0 then -((√3 : ℝ) : ℂ)⁻¹ else 0 := fun j => by
    refine (cupGram_apply (k := 2) i j).trans ?_
    simp
  simp only [h]
  fin_cases i <;> simp [Fin.sum_univ_succ] <;> field_simp <;> norm_num [h3']

end Published2.AnnularTL.CupGramSanity
