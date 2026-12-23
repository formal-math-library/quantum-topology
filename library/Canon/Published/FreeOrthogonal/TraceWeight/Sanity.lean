import Canon.Lemmas.Links.FreeOrthogonal.TemperleyLieb
import Canon.Published.FreeOrthogonal.SUqParameter
import Canon.Published.FreeOrthogonal.TraceWeight

/-!
# Tests of the weight of the quantum trace

For `F F̄ = c` the operator `Q` of the fundamental corepresentation is `|c|⁻¹ Fᵀ F̄`, with
`Tr Q = Tr Q⁻¹`.  Its trace is the quantum dimension `Tr (F* F) / |c|`, and its tensor powers
commute with the intertwiners.  It is computed for `SU_q(2)`.
-/

namespace Published.FreeOrthogonal.TraceWeightSanity

open Matrix
open scoped ComplexOrder

variable {n : ℕ} {F : GL (Fin n) ℂ} {c : ℝ}

theorem map_star_mul_self (hF : IsAdmissibleParameter F c) :
    (F : Matrix (Fin n) (Fin n) ℂ).map star * (F : Matrix (Fin n) (Fin n) ℂ) = (c : ℂ) • 1 := by
  have h := congrArg (fun M : Matrix (Fin n) (Fin n) ℂ => M.map star) hF
  ext i j
  have h' := congrFun (congrFun h i) j
  simpa [Matrix.mul_apply, one_apply, apply_ite] using h'

theorem transpose_mul_conjTranspose (hF : IsAdmissibleParameter F c) :
    (F : Matrix (Fin n) (Fin n) ℂ)ᵀ * (F : Matrix (Fin n) (Fin n) ℂ)ᴴ = (c : ℂ) • 1 := by
  rw [conjTranspose, transpose_map, ← transpose_mul, map_star_mul_self hF, transpose_smul,
    transpose_one]

theorem antilinearSquare_mul (hF : IsAdmissibleParameter F c) :
    antilinearSquare F * ((F : Matrix (Fin n) (Fin n) ℂ) * (F : Matrix (Fin n) (Fin n) ℂ)ᴴ) =
      ((c : ℂ) ^ 2) • 1 := by
  rw [antilinearSquare, Matrix.mul_assoc, ← Matrix.mul_assoc (Matrix.map _ _),
    map_star_mul_self hF, Matrix.smul_mul, Matrix.one_mul, Matrix.mul_smul,
    transpose_mul_conjTranspose hF, smul_smul, pow_two]

theorem ne_zero [NeZero n] (hF : IsAdmissibleParameter F c) : c ≠ 0 := by
  rintro rfl
  have h : (F : Matrix (Fin n) (Fin n) ℂ) * (F : Matrix (Fin n) (Fin n) ℂ).map star = 0 := by
    rw [hF, Complex.ofReal_zero, zero_smul]
  refine F.ne_zero (ext fun i j => ?_)
  simpa using congrFun (congrFun ((Units.mul_right_eq_zero F).1 h) i) j

theorem inv_antilinearSquare [NeZero n] (hF : IsAdmissibleParameter F c) :
    (antilinearSquare F)⁻¹ =
      ((c : ℂ) ^ 2)⁻¹ • ((F : Matrix (Fin n) (Fin n) ℂ) * (F : Matrix (Fin n) (Fin n) ℂ)ᴴ) := by
  refine inv_eq_right_inv ?_
  rw [Matrix.mul_smul, antilinearSquare_mul hF, smul_smul, inv_mul_cancel₀, one_smul]
  exact pow_ne_zero 2 (Complex.ofReal_ne_zero.2 (ne_zero hF))

theorem trace_antilinearSquare (F : GL (Fin n) ℂ) :
    (antilinearSquare F).trace =
      ((F : Matrix (Fin n) (Fin n) ℂ)ᴴ * (F : Matrix (Fin n) (Fin n) ℂ)).trace := by
  rw [antilinearSquare, ← trace_transpose, transpose_mul, transpose_transpose, ← transpose_map,
    conjTranspose]

theorem trace_antilinearSquare_ne_zero [NeZero n] (F : GL (Fin n) ℂ) :
    (antilinearSquare F).trace.re ≠ 0 := by
  intro h
  refine F.ne_zero (trace_conjTranspose_mul_self_eq_zero_iff.1 ?_)
  rw [← trace_antilinearSquare]
  refine Complex.ext h (Complex.le_def.1 ?_).2.symm
  rw [trace_antilinearSquare]
  exact (posSemidef_conjTranspose_mul_self _).trace_nonneg

/-- For `F F̄ = c` the operator `Q` is `|c|⁻¹ Fᵀ F̄`. -/
theorem fundamentalWeight_eq [NeZero n] (hF : IsAdmissibleParameter F c) :
    fundamentalWeight F = ((|c|⁻¹ : ℝ) : ℂ) • antilinearSquare F := by
  rw [fundamentalWeight, inv_antilinearSquare hF, trace_smul, trace_mul_comm,
    ← trace_antilinearSquare, smul_eq_mul, ← Complex.ofReal_pow, ← Complex.ofReal_inv,
    Complex.re_ofReal_mul, mul_div_assoc, div_self (trace_antilinearSquare_ne_zero F), mul_one,
    Real.sqrt_inv, Real.sqrt_sq_eq_abs]

theorem traceWeight_eq_wordPower (F : GL (Fin n) ℂ) (k : ℕ) :
    traceWeight F k = wordPower (fundamentalWeight F) k := by
  ext w z
  simp [traceWeight, wordPower, List.prod_ofFn]

/-- The operator `S* S` of the antilinear map `S ξ = F ξ̄`. -/
theorem star_dotProduct_antilinearSquare (F : GL (Fin n) ℂ) (ξ η : Fin n → ℂ) :
    star ξ ⬝ᵥ (antilinearSquare F *ᵥ η) =
      star ((F : Matrix (Fin n) (Fin n) ℂ) *ᵥ star η) ⬝ᵥ
        ((F : Matrix (Fin n) (Fin n) ℂ) *ᵥ star ξ) := by
  have h : star ((F : Matrix (Fin n) (Fin n) ℂ) *ᵥ star η) =
      (F : Matrix (Fin n) (Fin n) ℂ).map star *ᵥ η := by
    ext i
    simp [mulVec, dotProduct]
  rw [h, antilinearSquare, ← mulVec_mulVec, dotProduct_mulVec, vecMul_transpose, dotProduct_comm]

/-- The quantum dimension of the `k`-th tensor power is the `k`-th power of `Tr (F* F) / |c|`. -/
theorem trace_traceWeight [NeZero n] (hF : IsAdmissibleParameter F c) (k : ℕ) :
    (traceWeight F k).trace = (((F : Matrix (Fin n) (Fin n) ℂ)ᴴ *
      (F : Matrix (Fin n) (Fin n) ℂ)).trace / (|c| : ℝ)) ^ k := by
  have h : (fundamentalWeight F).trace = ((F : Matrix (Fin n) (Fin n) ℂ)ᴴ *
      (F : Matrix (Fin n) (Fin n) ℂ)).trace / (|c| : ℝ) := by
    rw [fundamentalWeight_eq hF, trace_smul, trace_antilinearSquare, smul_eq_mul,
      Complex.ofReal_inv, inv_mul_eq_div]
  rw [← h, Matrix.trace, Matrix.trace, Fintype.sum_pow]
  rfl

theorem trace_conjTranspose_mul_self_pos {A : Matrix (Fin n) (Fin n) ℂ} (hA : A ≠ 0) :
    0 < (Aᴴ * A).trace :=
  lt_of_le_of_ne (posSemidef_conjTranspose_mul_self A).trace_nonneg fun h =>
    hA (trace_conjTranspose_mul_self_eq_zero_iff.1 h.symm)

/-- The normalisation `Tr Q = Tr Q⁻¹`. -/
theorem trace_inv_fundamentalWeight [NeZero n] (F : GL (Fin n) ℂ) :
    (fundamentalWeight F)⁻¹.trace = (fundamentalWeight F).trace := by
  have hu : IsUnit (F : Matrix (Fin n) (Fin n) ℂ)ᵀ.det := by
    rw [det_transpose]
    exact (isUnit_iff_isUnit_det _).1 F.isUnit
  have hP : IsUnit (antilinearSquare F).det := by
    rw [antilinearSquare, det_mul]
    exact hu.mul ((isUnit_iff_isUnit_det _).1 (F.isUnit.map (starRingEnd ℂ).mapMatrix))
  have h1 : 0 < (antilinearSquare F).trace := by
    rw [trace_antilinearSquare]
    exact trace_conjTranspose_mul_self_pos F.ne_zero
  have h2 : 0 < (antilinearSquare F)⁻¹.trace := by
    have h : (antilinearSquare F)⁻¹ = ((F : Matrix (Fin n) (Fin n) ℂ)ᵀ⁻¹)ᴴ *
        (F : Matrix (Fin n) (Fin n) ℂ)ᵀ⁻¹ := by
      rw [antilinearSquare, Matrix.mul_inv_rev, conjTranspose_nonsing_inv, conjTranspose,
        transpose_transpose]
    rw [h]
    refine trace_conjTranspose_mul_self_pos fun h0 => ?_
    have := mul_nonsing_inv _ hu
    rw [h0, Matrix.mul_zero] at this
    exact zero_ne_one this
  obtain ⟨a, ha, e1⟩ : ∃ a : ℝ, 0 < a ∧ (antilinearSquare F).trace = a :=
    ⟨_, (Complex.lt_def.1 h1).1, Complex.ext rfl (Complex.lt_def.1 h1).2.symm⟩
  obtain ⟨b, hb, e2⟩ : ∃ b : ℝ, 0 < b ∧ (antilinearSquare F)⁻¹.trace = b :=
    ⟨_, (Complex.lt_def.1 h2).1, Complex.ext rfl (Complex.lt_def.1 h2).2.symm⟩
  have hs : √(b / a) ≠ 0 := (Real.sqrt_pos.2 (div_pos hb ha)).ne'
  have h3 : (fundamentalWeight F)⁻¹ = ((√(b / a) : ℝ) : ℂ)⁻¹ • (antilinearSquare F)⁻¹ := by
    refine inv_eq_right_inv ?_
    rw [fundamentalWeight, e1, e2, Complex.ofReal_re, Complex.ofReal_re, Matrix.smul_mul,
      Matrix.mul_smul, smul_smul, mul_nonsing_inv _ hP,
      mul_inv_cancel₀ (Complex.ofReal_ne_zero.2 hs), one_smul]
  have h4 : (√(b / a))⁻¹ * b = √(b / a) * a := by
    rw [inv_mul_eq_iff_eq_mul₀ hs, ← mul_assoc, Real.mul_self_sqrt (div_pos hb ha).le,
      div_mul_cancel₀ _ ha.ne']
  rw [h3, fundamentalWeight, trace_smul, trace_smul, e1, e2, Complex.ofReal_re, Complex.ofReal_re,
    smul_eq_mul, smul_eq_mul]
  exact_mod_cast h4

/-- The weight of `SU_q(2)` is the diagonal matrix with the entries `|q|⁻¹` and `|q|`. -/
theorem fundamentalWeight_suqParameter (q : ℝ) (hq : q ≠ 0) :
    fundamentalWeight (suqParameter q hq) = !![((|q|⁻¹ : ℝ) : ℂ), 0; 0, ((|q| : ℝ) : ℂ)] := by
  have h : IsAdmissibleParameter (suqParameter q hq) (-q⁻¹) := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [suqParameter, Matrix.mul_apply, Complex.conj_ofReal]
  have h1 : ((|q| : ℝ) : ℂ) * ((q : ℂ)⁻¹ * (q : ℂ)⁻¹) = ((|q| : ℝ) : ℂ)⁻¹ := by
    have hq' : |q| ≠ 0 := abs_ne_zero.2 hq
    have : |q| * (q⁻¹ * q⁻¹) = |q|⁻¹ := by
      rw [← mul_inv, ← abs_mul_abs_self]
      field_simp
    exact_mod_cast this
  rw [fundamentalWeight_eq h]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [suqParameter, antilinearSquare, Matrix.mul_apply, Complex.conj_ofReal, h1]

/-- The weights commute with the intertwiners. -/
theorem mul_traceWeight [NeZero n] (hF : IsAdmissibleParameter F c) {k l : ℕ}
    {T : Matrix (Fin l → Fin n) (Fin k → Fin n) ℂ} (hT : T ∈ temperleyLieb F.1 k l) :
    T * traceWeight F k = traceWeight F l * T := by
  have h0 : fundamentalWeight F * (F : Matrix (Fin n) (Fin n) ℂ)ᵀ * (fundamentalWeight F)ᵀ =
      (F : Matrix (Fin n) (Fin n) ℂ)ᵀ := by
    have h1 : (antilinearSquare F)ᵀ =
        (F : Matrix (Fin n) (Fin n) ℂ)ᴴ * (F : Matrix (Fin n) (Fin n) ℂ) := by
      rw [antilinearSquare, transpose_mul, transpose_transpose, ← transpose_map, conjTranspose]
    have hc : ((|c|⁻¹ : ℝ) : ℂ) * ((|c|⁻¹ : ℝ) : ℂ) * ((c : ℂ) * (c : ℂ)) = 1 := by
      have hc' : |c| ≠ 0 := abs_ne_zero.2 (ne_zero hF)
      have : |c|⁻¹ * |c|⁻¹ * (c * c) = 1 := by
        rw [← abs_mul_abs_self c]
        field_simp
      exact_mod_cast this
    rw [fundamentalWeight_eq hF, transpose_smul, h1, antilinearSquare]
    generalize ((|c|⁻¹ : ℝ) : ℂ) = s at hc
    calc _ = (s * s) • ((F : Matrix (Fin n) (Fin n) ℂ)ᵀ * ((F : Matrix (Fin n) (Fin n) ℂ).map star *
          ((F : Matrix (Fin n) (Fin n) ℂ)ᵀ * (F : Matrix (Fin n) (Fin n) ℂ)ᴴ) *
            (F : Matrix (Fin n) (Fin n) ℂ))) := by
          simp only [Matrix.smul_mul, Matrix.mul_smul, smul_smul, Matrix.mul_assoc]
      _ = (s * s * (c * c)) • (F : Matrix (Fin n) (Fin n) ℂ)ᵀ := by
          rw [transpose_mul_conjTranspose hF, Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul,
            map_star_mul_self hF, Matrix.mul_smul, Matrix.mul_smul, Matrix.mul_one, smul_smul,
            smul_smul, mul_assoc (s * s)]
      _ = _ := by rw [hc, one_smul]
  rw [traceWeight_eq_wordPower, traceWeight_eq_wordPower]
  induction hT using temperleyLieb_induction with
  | cup r s =>
    ext x y
    obtain ⟨⟨x, q'⟩, rfl⟩ := (Fin.appendEquiv _ _).surjective x
    obtain ⟨⟨p', x⟩, rfl⟩ := (Fin.appendEquiv _ _).surjective x
    obtain ⟨⟨p, q⟩, rfl⟩ := (Fin.appendEquiv _ _).surjective y
    obtain ⟨⟨a, b⟩, rfl⟩ := (finTwoArrowEquiv _).symm.surjective x
    have h1 : ∑ c, ∑ d, fundamentalWeight F a c * fundamentalWeight F b d * F.1 d c = F.1 b a := by
      have h2 := congrFun (congrFun h0 a) b
      simp only [Matrix.mul_apply, transpose_apply, Finset.sum_mul] at h2
      rw [← h2, Finset.sum_comm]
      exact Finset.sum_congr rfl fun d _ => Finset.sum_congr rfl fun c _ => by ring
    simp only [Fin.appendEquiv, Equiv.coe_fn_mk, finTwoArrowEquiv_symm_apply, Matrix.mul_apply,
      sum_append, sum_two, cupMatrix_append, wordPower_append, ite_mul, mul_ite, zero_mul, mul_zero]
    simp only [ite_and, Finset.sum_ite_irrel, Finset.sum_const_zero, Finset.sum_ite_eq,
      Finset.sum_ite_eq', Finset.mem_univ, if_true]
    rw [← h1]
    simp only [Finset.sum_mul, wordPower_two]
    refine Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun d _ => ?_
    simp
    ring
  | one k => simp
  | mul k l m S T _ _ h1 h2 => rw [Matrix.mul_assoc, h1, ← Matrix.mul_assoc, h2, Matrix.mul_assoc]
  | adjoint k l T _ h =>
    have h1 : ∀ k, (wordPower (fundamentalWeight F) k)ᴴ = wordPower (fundamentalWeight F) k := by
      intro k
      ext w z
      have h2 : ∀ i j, star (fundamentalWeight F j i) = fundamentalWeight F i j := by
        intro i j
        simp [fundamentalWeight, antilinearSquare, Matrix.mul_apply, mul_comm]
      rw [conjTranspose_apply, ← traceWeight_eq_wordPower, traceWeight, of_apply, of_apply,
        star_prod]
      exact Finset.prod_congr rfl fun i _ => h2 _ _
    have h2 := congrArg conjTranspose h
    rw [conjTranspose_mul, conjTranspose_mul, h1, h1] at h2
    exact h2.symm
  | zero k l => simp
  | add k l S T _ _ h1 h2 => rw [Matrix.add_mul, Matrix.mul_add, h1, h2]
  | smul k l c T _ h => rw [Matrix.smul_mul, Matrix.mul_smul, h]

end Published.FreeOrthogonal.TraceWeightSanity
