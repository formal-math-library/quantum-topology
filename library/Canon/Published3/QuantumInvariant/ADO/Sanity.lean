/-
Tests of the invariants of Akutsu, Deguchi and Ohtsuki of coloured closed braids.
-/
import Canon.Lemmas.CGP.BraidClosure
import Canon.Lemmas.Links3.QuantumInvariant.LetterCancel
import Canon.Published3.QuantumInvariant.ADO

/-!
# Tests for the invariants of Akutsu, Deguchi and Ohtsuki

* The entries of the R-matrix are computed for all colours, and the R-matrix is invertible.
* A letter and its inverse cancel for all colours of the strands.
* The unknot, two unlinked circles, a circle with one crossing and the Hopf link have the values of
  the axioms of Costantino, Geer and Patureau-Mirand for their invariant of coloured graphs.
* For one colour, braid words act by the matrices `YangBaxter.wordMatrix`, and the invariant is the
  renormalised value of the closed braid for the Reshetikhin–Turaev functor of the category of
  weight modules.
* For `r = 1` all modules are lines, and the action of a braid word on coloured strands is a number
  that shows how the colours travel.
-/

namespace Published3.ADOSanity

open QuantumGroup QuantumGroup.UnrolledSl2 ADO CategoryTheory MonoidalCategory
open scoped TensorProduct

variable {r : ℕ}

/-! ### The R-matrix -/

/-- The coordinates of `F ^ n v_b` in the module `V_α`. -/
theorem F_pow_single_apply (α : ℂ) (n : ℕ) (b c : Fin r) :
    (((typicalModule r α).obj.ρ F ^ n) (Pi.single b 1 : Fin r → ℂ)) c =
      if (b : ℕ) + n = c then 1 else 0 := by
  refine (highestWeightRep_F_pow_apply (hwCoeff_cast_self r (α + r - 1)) n _ c).trans ?_
  by_cases h : n ≤ (c : ℕ)
  · rw [if_pos h, Pi.single_apply]
    refine if_congr ?_ rfl rfl
    rw [Fin.ext_iff]
    constructor <;> intro h1 <;> simp only at h1 ⊢ <;> omega
  · rw [if_neg h, if_neg (by omega)]

/-- The coordinates of `E ^ n v_a` in the module `V_α`. -/
theorem E_pow_single_apply (α : ℂ) (n : ℕ) (a d : Fin r) :
    (((typicalModule r α).obj.ρ E ^ n) (Pi.single a 1 : Fin r → ℂ)) d =
      if (d : ℕ) + n = a then
        ∏ t ∈ Finset.range n, hwCoeff r (α + r - 1) ((d : ℕ) + t + 1) else 0 := by
  refine (highestWeightRep_E_pow_apply (hwCoeff_cast_self r (α + r - 1)) n _ d).trans ?_
  by_cases h : (d : ℕ) + n < r
  · rw [dif_pos h, Pi.single_apply]
    by_cases h1 : (d : ℕ) + n = a
    · rw [if_pos h1, if_pos (Fin.ext h1), mul_one]
    · rw [if_neg h1, if_neg (fun h2 => h1 (by rw [← h2])), mul_zero]
  · rw [dif_neg h, if_neg (by have := a.2; omega)]

/-- The coordinate of a tensor product of two vectors of `ℂ ^ r`, flipped. -/
theorem repr_comm_tmul (x y : Fin r → ℂ) (k l : Fin r) :
    ((Pi.basisFun ℂ (Fin r)).tensorProduct (Pi.basisFun ℂ (Fin r))).repr
      ((TensorProduct.comm ℂ (Fin r → ℂ) (Fin r → ℂ)).toLinearMap (x ⊗ₜ[ℂ] y)) (k, l) =
        y k * x l := by
  rw [LinearEquiv.coe_coe, TensorProduct.comm_tmul, Module.Basis.tensorProduct_repr_tmul_apply,
    Pi.basisFun_repr, Pi.basisFun_repr, smul_eq_mul, mul_comm]

/-- The entries of the R-matrix.  The vector `v_i ⊗ v_j` goes to a combination of the vectors
`v_(j+n) ⊗ v_(i-n)`: the total weight is kept, and an entry vanishes unless `j ≤ k`. -/
theorem rMatrix_apply (α β : ℂ) (i j k l : Fin r) :
    rMatrix r α β (k, l) (i, j) = if (j : ℕ) ≤ k ∧ (k : ℕ) + l = i + j then
      WeightModuleB.rCoeff r (k - j) *
        CGP.qPow r ((α + r - 1 - 2 * (l : ℕ)) * (β + r - 1 - 2 * (k : ℕ)) / 2) *
          ∏ t ∈ Finset.range (k - j), hwCoeff r (α + r - 1) ((l : ℕ) + t + 1) else 0 := by
  have hH : ∀ (γ : ℂ) (j : Fin r), (typicalModule r γ).obj.ρ H (Pi.single j 1 : Fin r → ℂ) =
      (γ + r - 1 - 2 * (j : ℕ)) • (Pi.single j 1 : Fin r → ℂ) :=
    fun γ j => highestWeightRep_H_single (hwCoeff_cast_self r (γ + r - 1)) j
  have h := WeightModuleB.rMatrix_apply_tmul (V := typicalModule r α) (W := typicalModule r β)
    (hH α i) (hH β j)
  rw [rMatrix, LinearMap.toMatrix_apply, Module.Basis.tensorProduct_apply, LinearMap.comp_apply,
    Pi.basisFun_apply, Pi.basisFun_apply, h, map_sum, map_sum, Finsupp.finsetSum_apply]
  have hterm : ∀ n ∈ Finset.range r, ((Pi.basisFun ℂ (Fin r)).tensorProduct
      (Pi.basisFun ℂ (Fin r))).repr ((TensorProduct.comm ℂ (Fin r → ℂ) (Fin r → ℂ)).toLinearMap
        ((WeightModuleB.rCoeff r n * CGP.qPow r ((α + r - 1 - 2 * (i : ℕ) + 2 * n) *
          (β + r - 1 - 2 * (j : ℕ) - 2 * n) / 2)) •
            (((typicalModule r α).obj.ρ E ^ n) (Pi.single i 1 : Fin r → ℂ) ⊗ₜ[ℂ]
              ((typicalModule r β).obj.ρ F ^ n) (Pi.single j 1 : Fin r → ℂ)))) (k, l) =
      (WeightModuleB.rCoeff r n * CGP.qPow r ((α + r - 1 - 2 * (i : ℕ) + 2 * n) *
          (β + r - 1 - 2 * (j : ℕ) - 2 * n) / 2)) * ((if (j : ℕ) + n = k then 1 else 0) *
        (if (l : ℕ) + n = i then
          ∏ t ∈ Finset.range n, hwCoeff r (α + r - 1) ((l : ℕ) + t + 1) else 0)) := by
    intro n _
    rw [map_smul, map_smul, Finsupp.smul_apply, smul_eq_mul]
    refine congrArg _ ((repr_comm_tmul _ _ k l).trans ?_)
    rw [F_pow_single_apply, E_pow_single_apply]
  refine (Finset.sum_congr rfl hterm).trans ?_
  by_cases hcase : (j : ℕ) ≤ k ∧ (k : ℕ) + l = i + j
  · rw [if_pos hcase, Finset.sum_eq_single ((k : ℕ) - j)]
    · rw [if_pos (by omega), if_pos (by omega), one_mul]
      congr 2
      apply CGP.QPow.congr
      have h1 : (((k : ℕ) - (j : ℕ) : ℕ) : ℂ) = (k : ℕ) - (j : ℕ) := Nat.cast_sub hcase.1
      have h2 : ((k : ℕ) : ℂ) + (l : ℕ) = (i : ℕ) + (j : ℕ) := by exact_mod_cast hcase.2
      rw [h1]
      have h3 : ((i : ℕ) : ℂ) = (k : ℕ) + (l : ℕ) - (j : ℕ) := by rw [h2]; ring
      rw [h3]
      ring
    · intro n _ hne
      rw [if_neg (by omega), zero_mul, mul_zero]
    · intro h
      exact absurd (Finset.mem_range.2 (by have := k.2; omega)) h
  · rw [if_neg hcase]
    refine Finset.sum_eq_zero fun n _ => ?_
    by_cases h1 : (j : ℕ) + n = k
    · rw [if_pos h1, if_neg (by omega), mul_zero, mul_zero]
    · rw [if_neg h1, zero_mul, mul_zero]

/-- The R-matrix is invertible. -/
theorem isUnit_rMatrix [NeZero r] (α β : ℂ) : IsUnit (rMatrix r α β) :=
  (LinearMap.isUnit_toMatrix_iff _).2 (((Module.End.isUnit_iff _).2
    (TensorProduct.comm ℂ (Fin r → ℂ) (Fin r → ℂ)).bijective).mul
      (WeightModuleB.isUnit_rMatrix (typicalModule r α) (typicalModule r β)))

/-- A letter and its inverse cancel, for all colours of the strands. -/
theorem braidMatrix_cancel [NeZero r] {n : ℕ} (α : Fin (n + 1) → ℂ) (i : Fin n) (b : Bool) :
    braidMatrix r α [(i, b), (i, !b)] = 1 := by
  have h1 : topColours α [(i, !b)] i.castSucc = α i.succ := congrArg α (Equiv.swap_apply_left _ _)
  have h2 : topColours α [(i, !b)] i.succ = α i.castSucc := congrArg α (Equiv.swap_apply_right _ _)
  have hu (x y : ℂ) := (Matrix.isUnit_iff_isUnit_det _).1 (isUnit_rMatrix (r := r) x y)
  rw [braidMatrix, braidMatrix, braidMatrix, mul_one, letterMatrix, letterMatrix, h1, h2]
  refine letterMatrix_mul_letterMatrix_eq_one (m := n + 1) _ _ _ _ i b (!b) ?_
  cases b
  · exact Matrix.nonsing_inv_mul _ (hu _ _)
  · exact Matrix.mul_nonsing_inv _ (hu _ _)

/-! ### The values of some closed braids -/

/-- The pivotal element acts on `V_α` by the diagonal matrix of the powers `K ^ (1 - r)`. -/
theorem pivotMatrix_eq (α : ℂ) :
    LinearMap.toMatrix' ((typicalModule r α).obj.ρ (Kinv ^ (r - 1))) =
      Matrix.diagonal fun j : Fin r =>
        CGP.qPow r (-((α + r - 1 - 2 * (j : ℕ)) * (r - 1 : ℕ))) := by
  ext i j
  rw [LinearMap.toMatrix'_apply, map_pow, Matrix.diagonal_apply]
  refine (highestWeightRep_Kinv_pow_apply (hwCoeff_cast_self r (α + r - 1)) (r - 1) _ i).trans ?_
  by_cases h : i = j
  · subst h
    simp
  · simp [h]

/-- The endomorphism of the open strand as a sum over the states of the other strands. -/
theorem openTrace_apply {n : ℕ} (α : Fin (n + 1) → ℂ) (w : List (Fin n × Bool))
    (i j : Fin r) :
    openTrace r α w i j = ∑ s : Fin n → Fin r, braidMatrix r α w (Fin.cons i s) (Fin.cons j s) *
      ∏ t, CGP.qPow r (-((α t.succ + r - 1 - 2 * (s t : ℕ)) * (r - 1 : ℕ))) := by
  have hcast : ∀ (i : Fin r) (s : Fin n → Fin r),
      (Fin.append (fun _ : Fin 1 => i) s) ∘ Fin.cast (Nat.add_comm n 1) =
        (Fin.cons i s : Fin (n + 1) → Fin r) := by
    intro i s
    rw [Fin.append_left_eq_cons]
    rfl
  have hμ : (fun t : Fin n =>
      LinearMap.toMatrix' ((typicalModule r (α t.succ)).obj.ρ (Kinv ^ (r - 1)))) =
        fun t => Matrix.diagonal fun j : Fin r =>
          CGP.qPow r (-((α t.succ + r - 1 - 2 * (j : ℕ)) * (r - 1 : ℕ))) :=
    funext fun t => pivotMatrix_eq (α t.succ)
  rw [openTrace, Matrix.of_apply, hμ, YangBaxter.closeStrands, Matrix.of_apply]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [Finset.sum_eq_single s]
  · rw [Matrix.submatrix_apply, hcast, hcast]
    simp only [Matrix.diagonal_apply_eq]
  · intro t _ hts
    obtain ⟨k, hk⟩ := Function.ne_iff.1 hts
    exact mul_eq_zero_of_right _
      (Finset.prod_eq_zero (Finset.mem_univ k) (Matrix.diagonal_apply_ne _ hk))
  · intro h
    exact absurd (Finset.mem_univ s) h

/-- The unknot has the modified dimension of its colour for value. -/
theorem invariant_unknot [NeZero r] (α : ℂ) :
    invariant r (fun _ : Fin 1 => α) [] = CGP.modifiedDim r α := by
  rw [invariant, openTrace_apply, braidMatrix]
  simp

/-- On two strands, the open trace is a sum over the states of the second strand. -/
theorem openTrace_two (α β : ℂ) (w : List (Fin 1 × Bool)) (i j : Fin r) :
    openTrace r ![α, β] w i j = ∑ s : Fin r, braidMatrix r ![α, β] w ![i, s] ![j, s] *
      CGP.qPow r (-((β + r - 1 - 2 * (s : ℕ)) * (r - 1 : ℕ))) := by
  rw [openTrace_apply]
  refine Fintype.sum_equiv (Equiv.funUnique (Fin 1) (Fin r)) _ _ fun s => ?_
  have h : ∀ i : Fin r, (Fin.cons i s : Fin (1 + 1) → Fin r) = ![i, s 0] := by
    intro i
    funext k
    fin_cases k <;> rfl
  rw [h, h, Fin.prod_univ_one]
  rfl

/-- On two strands, a positive letter acts by the R-matrix of the two colours. -/
theorem letterMatrix_two (α β : ℂ) (k l i j : Fin r) :
    letterMatrix r ![α, β] ((0 : Fin 1), true) ![k, l] ![i, j] =
      rMatrix r α β (k, l) (i, j) := by
  have h : ∀ t : Fin (1 + 1), t.val ≠ 0 → t.val ≠ 0 + 1 →
      (![k, l] : Fin (1 + 1) → Fin r) t = (![i, j] : Fin (1 + 1) → Fin r) t := by
    intro t h0 h1
    omega
  exact @if_pos _ inferInstance h ℂ (rMatrix r α β (k, l) (i, j)) 0

/-- The highest weight vector passes a strand in any state: `v_0 ⊗ v_j` goes to a multiple of
`v_j ⊗ v_0`. -/
theorem rMatrix_zero_left [NeZero r] (α β : ℂ) (j k l : Fin r) :
    rMatrix r α β (k, l) (0, j) = if k = j ∧ l = 0 then
      CGP.qPow r ((α + r - 1) * (β + r - 1 - 2 * (j : ℕ)) / 2) else 0 := by
  rw [rMatrix_apply]
  have h0 : ((0 : Fin r) : ℕ) = 0 := rfl
  by_cases h : k = j ∧ l = 0
  · obtain ⟨rfl, rfl⟩ := h
    simp [WeightModuleB.rCoeff_zero]
  · rw [if_neg h, if_neg]
    rintro ⟨h1, h2⟩
    simp only [Fin.ext_iff] at h
    omega

/-- A circle with one positive crossing has the value of the unknot times a framing factor: the
invariant is one of framed links. -/
theorem invariant_curl [NeZero r] (α : ℂ) :
    invariant r ![α, α] [((0 : Fin 1), true)] =
      CGP.qPow r ((α ^ 2 - (r - 1) ^ 2) / 2) * CGP.modifiedDim r α := by
  rw [invariant, openTrace_two]
  have hb : ∀ s : Fin r, braidMatrix r ![α, α] [((0 : Fin 1), true)] ![0, s] ![0, s] =
      rMatrix r α α (0, s) (0, s) := by
    intro s
    rw [braidMatrix, braidMatrix, mul_one, topColours, letterMatrix_two]
  simp only [hb]
  rw [Finset.sum_eq_single (0 : Fin r)]
  · rw [rMatrix_zero_left, if_pos ⟨rfl, rfl⟩, ← CGP.QPow.add, mul_comm]
    congr 1
    apply CGP.QPow.congr
    have h1 : ((r - 1 : ℕ) : ℂ) = r - 1 := by
      rw [Nat.cast_sub (NeZero.pos r)]
      simp
    rw [h1]
    simp
    ring
  · intro s _ hs
    rw [rMatrix_zero_left, if_neg (fun h => hs h.2), zero_mul]
  · intro h
    exact absurd (Finset.mem_univ _) h

/-- A letter exchanges the colours of two strands. -/
theorem topColours_two (α β : ℂ) (b : Bool) :
    topColours (n := 1) ![α, β] [((0 : Fin 1), b)] = ![β, α] := by
  funext t
  fin_cases t <;> rfl

/-- A sum over the states of two strands. -/
theorem sum_states_two {M : Type*} [AddCommMonoid M] (f : (Fin (1 + 1) → Fin r) → M) :
    ∑ s, f s = ∑ k : Fin r, ∑ l : Fin r, f ![k, l] := by
  rw [← Fintype.sum_prod_type']
  refine Fintype.sum_equiv (finTwoArrowEquiv (Fin r)) _ _ fun s => ?_
  congr 1
  funext t
  fin_cases t <;> rfl

/-- The Hopf link with components of the colours `α` and `β` has the value
`(-1) ^ (r - 1) r q ^ (α β)`. -/
theorem invariant_hopf [NeZero r] (α β : ℂ) (hα : (∀ a : ℤ, α ≠ a) ∨ ∃ a : ℤ, α = a * r) :
    invariant r ![α, β] [((0 : Fin 1), true), (0, true)] =
      (-1) ^ (r - 1) * r * CGP.qPow r (α * β) := by
  rw [invariant, openTrace_two]
  have hb : ∀ s : Fin r, braidMatrix r ![α, β] [((0 : Fin 1), true), (0, true)]
      ![0, s] ![0, s] = CGP.qPow r ((α + r - 1) * (β + r - 1 - 2 * (s : ℕ))) := by
    intro s
    rw [braidMatrix, braidMatrix, braidMatrix, mul_one, topColours_two, topColours,
      Matrix.mul_apply,
      sum_states_two, Finset.sum_eq_single s, Finset.sum_eq_single (0 : Fin r)]
    · rw [letterMatrix_two, letterMatrix_two, rMatrix_zero_left, if_pos ⟨rfl, rfl⟩, rMatrix_apply,
        if_pos ⟨le_rfl, Nat.add_comm _ _⟩, Nat.sub_self, WeightModuleB.rCoeff_zero, one_mul,
        Finset.prod_range_zero, mul_one, ← CGP.QPow.add]
      apply CGP.QPow.congr
      simp
      ring
    · intro l _ hl
      rw [letterMatrix_two, letterMatrix_two, rMatrix_zero_left, if_neg (fun h => hl h.2), mul_zero]
    · intro h
      exact absurd (Finset.mem_univ _) h
    · intro k _ hk
      refine Finset.sum_eq_zero fun l _ => ?_
      rw [letterMatrix_two, letterMatrix_two, rMatrix_zero_left, if_neg (fun h => hk h.1), mul_zero]
    · intro h
      exact absurd (Finset.mem_univ _) h
  have hs : ∀ s : Fin r, CGP.qPow r ((α + r - 1) * (β + r - 1 - 2 * (s : ℕ))) *
      CGP.qPow r (-((β + r - 1 - 2 * (s : ℕ)) * (r - 1 : ℕ))) =
        CGP.qPow r (α * (β + r - 1 - 2 * (s : ℕ))) := by
    intro s
    rw [← CGP.QPow.add]
    apply CGP.QPow.congr
    have h1 : ((r - 1 : ℕ) : ℂ) = r - 1 := by
      rw [Nat.cast_sub (NeZero.pos r)]
      simp
    rw [h1]
    ring
  simp only [hb, hs]
  rw [WeightModuleB.sum_qPow_mul_add_eq]
  have h := WeightModuleB.modifiedDim_mul_sum_qPow (NeZero.ne r) hα
  change CGP.modifiedDim r α * _ = _ at h
  change CGP.modifiedDim r α * _ = _
  rw [← h]
  ring

/-- Two unlinked circles have the value `0`. -/
theorem invariant_unlink [NeZero r] (hr : 2 ≤ r) (α β : ℂ) :
    invariant r ![α, β] ([] : List (Fin 1 × Bool)) = 0 := by
  rw [invariant, openTrace_two]
  have h1 : ((r - 1 : ℕ) : ℂ) = r - 1 := by
    rw [Nat.cast_sub (NeZero.pos r)]
    simp
  have hs : ∀ s : Fin r, braidMatrix r ![α, β] ([] : List (Fin 1 × Bool))
      ![0, s] ![0, s] * CGP.qPow r (-((β + r - 1 - 2 * (s : ℕ)) * (r - 1 : ℕ))) =
        CGP.qPow r ((1 - r) * (β + r - 1 - 2 * (s : ℕ))) := by
    intro s
    rw [braidMatrix, Matrix.one_apply_eq, one_mul]
    apply CGP.QPow.congr
    rw [h1]
    ring
  have h2 := WeightModuleB.sum_qPow_mul_qBrace (r := r) (1 - r)
  have h3 : CGP.qBrace r (r * (1 - r)) = 0 := by
    rw [CGP.QBrace.eq_zero_iff (NeZero.ne r)]
    exact ⟨1 - r, by push_cast; ring⟩
  have h4 : CGP.qBrace r (1 - r) ≠ 0 := by
    rw [Ne, CGP.QBrace.eq_zero_iff (NeZero.ne r)]
    rintro ⟨a, ha⟩
    have h5 : (1 : ℤ) - r = a * r := by exact_mod_cast ha
    have h6 : (r : ℤ) ∣ 1 := ⟨a + 1, by linear_combination h5⟩
    have h7 := Int.le_of_dvd one_pos h6
    omega
  rw [h3] at h2
  simp only [hs]
  rw [WeightModuleB.sum_qPow_mul_add_eq, (mul_eq_zero.1 h2).resolve_right h4, mul_zero, mul_zero]

/-! ### One colour -/

/-- A linear map of the tensor square of `ℂ ^ r` in the standard basis. -/
theorem apply_single_tmul_single
    (f : (Fin r → ℂ) ⊗[ℂ] (Fin r → ℂ) →ₗ[ℂ] (Fin r → ℂ) ⊗[ℂ] (Fin r → ℂ)) (p q : Fin r) :
    f ((Pi.single p 1 : Fin r → ℂ) ⊗ₜ[ℂ] (Pi.single q 1 : Fin r → ℂ)) = ∑ c, ∑ d,
      LinearMap.toMatrix ((Pi.basisFun ℂ (Fin r)).tensorProduct (Pi.basisFun ℂ (Fin r)))
        ((Pi.basisFun ℂ (Fin r)).tensorProduct (Pi.basisFun ℂ (Fin r))) f (c, d) (p, q) •
          ((Pi.single c 1 : Fin r → ℂ) ⊗ₜ[ℂ] (Pi.single d 1 : Fin r → ℂ)) := by
  have h := ((Pi.basisFun ℂ (Fin r)).tensorProduct (Pi.basisFun ℂ (Fin r))).sum_repr
    (f ((Pi.single p 1 : Fin r → ℂ) ⊗ₜ[ℂ] (Pi.single q 1 : Fin r → ℂ)))
  rw [Fintype.sum_prod_type] at h
  refine h.symm.trans (Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun d _ => ?_)
  rw [LinearMap.toMatrix_apply, Module.Basis.tensorProduct_apply, Module.Basis.tensorProduct_apply,
    Pi.basisFun_apply, Pi.basisFun_apply, Pi.basisFun_apply, Pi.basisFun_apply]

/-- When all strands have the same colour, a braid word acts by the matrix `YangBaxter.wordMatrix`
for the R-matrix and its inverse. -/
theorem braidMatrix_const (α : ℂ) {n : ℕ} (w : List (Fin n × Bool)) :
    braidMatrix r (fun _ : Fin (n + 1) => α) w =
      _root_.YangBaxter.wordMatrix (rMatrix r α α) (rMatrix r α α)⁻¹ (n + 1) w := by
  have h : ∀ w : List (Fin n × Bool),
      topColours (fun _ : Fin (n + 1) => α) w = fun _ => α := by
    intro w
    induction w with
    | nil => rfl
    | cons x w ih => rw [topColours, ih]; rfl
  induction w with
  | nil => rfl
  | cons x w ih => rw [braidMatrix, ih, h, _root_.YangBaxter.wordMatrix_cons]; rfl

/-- When all strands have the same colour `α`, the invariant is the renormalised value of the
closure of the braid word, for the Reshetikhin–Turaev functor of the category of weight modules and
the modified dimension of `V_α`. -/
theorem isRenormalizedValueAt_invariant [NeZero r] (α : ℂ) {n : ℕ} (w : List (Fin n × Bool)) :
    RibbonDiagramB.IsRenormalizedValueAt (WeightModuleB.twist r) (typicalModule r α)
      (CGP.modifiedDim r α) (RibbonDiagramB.braidClosure (n := n + 1) (typicalModule r α) w)
      (invariant r (fun _ => α) w) := by
  have hθ : ∀ (W : WeightModuleB r) (w : W.obj.V),
      WeightModuleB.ribbonSum W (((WeightModuleB.twist r).hom.app W).hom.1 w) = w :=
    fun V v => (WeightModuleB.ribbonOperatorEquiv V).apply_symm_apply v
  have hinv : LinearMap.toMatrix ((Pi.basisFun ℂ (Fin r)).tensorProduct (Pi.basisFun ℂ (Fin r)))
      ((Pi.basisFun ℂ (Fin r)).tensorProduct (Pi.basisFun ℂ (Fin r)))
      (β_ (typicalModule r α) (typicalModule r α)).inv.hom.1 = (rMatrix r α α)⁻¹ := by
    refine (Matrix.inv_eq_left_inv ?_).symm
    refine (LinearMap.toMatrix_comp ((Pi.basisFun ℂ (Fin r)).tensorProduct
      (Pi.basisFun ℂ (Fin r))) ((Pi.basisFun ℂ (Fin r)).tensorProduct (Pi.basisFun ℂ (Fin r)))
      ((Pi.basisFun ℂ (Fin r)).tensorProduct (Pi.basisFun ℂ (Fin r))) _ _).symm.trans ?_
    refine (congrArg _ ?_).trans (LinearMap.toMatrix_id _)
    exact congrArg (fun f => f.hom.1) (β_ (typicalModule r α) (typicalModule r α)).hom_inv_id
  have h := WeightModuleB.eval_braidTangle_typicalModule (WeightModuleB.twist r) hθ (NeZero.pos r) α
    (μ := fun j => CGP.qPow r (-((α + r - 1 - 2 * (j : ℕ)) * (r - 1 : ℕ))))
    (B := rMatrix r α α) (B' := (rMatrix r α α)⁻¹) ?_ ?_ ?_ w
  · refine ⟨WeightModuleB.isRibbon_of_ribbonSum _ hθ,
      typicalModule_smul_id_bijective (NeZero.pos r) α,
      RibbonDiagramB.braidTangle (typicalModule r α) w, _, .refl _, h, ?_⟩
    rw [invariant, openTrace_apply, braidMatrix_const]
    rfl
  · intro j
    funext i
    refine (highestWeightRep_Kinv_pow_apply (hwCoeff_cast_self r (α + r - 1)) (r - 1) _ i).trans ?_
    by_cases h : i = j
    · subst h
      rfl
    · rw [Pi.single_eq_of_ne h, mul_zero, Pi.smul_apply, Pi.single_eq_of_ne h, smul_zero]
  · exact apply_single_tmul_single _
  · rw [← hinv]
    exact apply_single_tmul_single _

/-! ### The case `r = 1` -/

/-- For `r = 1` the R-matrix is the number `q ^ (α β / 2)`. -/
theorem rMatrix_one (α β : ℂ) : rMatrix 1 α β = Matrix.of fun _ _ => CGP.qPow 1 (α * β / 2) := by
  funext x y
  obtain ⟨k, l⟩ := x
  obtain ⟨i, j⟩ := y
  rw [Matrix.of_apply, rMatrix_apply, if_pos (by omega), Subsingleton.elim k 0,
    Subsingleton.elim l 0, Subsingleton.elim j 0, Nat.sub_self, WeightModuleB.rCoeff_zero, one_mul,
    Finset.prod_range_zero, mul_one]
  apply CGP.QPow.congr
  simp

/-- For `r = 1` the inverse of the R-matrix is the number `q ^ (-α β / 2)`. -/
theorem rMatrix_one_inv (α β : ℂ) :
    (rMatrix 1 α β)⁻¹ = Matrix.of fun _ _ => CGP.qPow 1 (-(α * β / 2)) := by
  refine Matrix.inv_eq_left_inv ?_
  funext x y
  rw [Subsingleton.elim y x, Matrix.one_apply_eq, Matrix.mul_apply, rMatrix_one,
    Fintype.sum_subsingleton _ x, Matrix.of_apply, Matrix.of_apply, ← CGP.QPow.add, neg_add_cancel,
    CGP.QPow.zero]

/-- For `r = 1` a generator acts by the number `q ^ (α β / 2)`, where `α` and `β` are the colours of
the strands that it crosses, and its inverse by the inverse number. -/
theorem letterMatrix_one {n : ℕ} (α : Fin (n + 1) → ℂ) (x : Fin n × Bool)
    (s t : Fin (n + 1) → Fin 1) : letterMatrix 1 α x s t =
      CGP.qPow 1 ((bif x.2 then 1 else -1) * (α x.1.castSucc * α x.1.succ / 2)) := by
  have h : ∀ j : Fin (n + 1), j.val ≠ x.1.val → j.val ≠ x.1.val + 1 → s j = t j :=
    fun j _ _ => Subsingleton.elim _ _
  refine (if_pos h).trans ?_
  obtain ⟨i, _ | _⟩ := x
  · refine (congrFun (congrFun (rMatrix_one_inv _ _) _) _).trans (CGP.QPow.congr _ ?_)
    simp
    ring
  · refine (congrFun (congrFun (rMatrix_one _ _) _) _).trans (CGP.QPow.congr _ ?_)
    simp

/-- For `r = 1` and three strands, the colour of the first strand travels along: after the crossing
of the first two strands, the strands of colours `α 0` and `α 2` cross. -/
theorem braidMatrix_one_three (α : Fin 3 → ℂ) (s t : Fin 3 → Fin 1) :
    braidMatrix 1 α [((1 : Fin 2), true), (0, true)] s t =
      CGP.qPow 1 ((α 0 * α 1 + α 0 * α 2) / 2) := by
  rw [braidMatrix, braidMatrix, braidMatrix, mul_one, Matrix.mul_apply, Fintype.sum_unique,
    letterMatrix_one, letterMatrix_one, ← CGP.QPow.add]
  apply CGP.QPow.congr
  have h1 : topColours α [((0 : Fin 2), true)] 1 = α 0 := rfl
  have h2 : topColours α [((0 : Fin 2), true)] 2 = α 2 := rfl
  change 1 * (topColours α [((0 : Fin 2), true)] 1 *
    topColours α [((0 : Fin 2), true)] 2 / 2) + 1 * (α 0 * α 1 / 2) = _
  rw [h1, h2]
  ring

end Published3.ADOSanity
