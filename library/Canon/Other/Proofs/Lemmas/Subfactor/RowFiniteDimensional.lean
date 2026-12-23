import Canon.Other.Proofs.Lemmas.Subfactor.MinimalProjection
import Canon.Other.Proofs.Lemmas.Subfactor.RowData

/-!
# Finite dimensionality of rows

If `A k` is finite dimensional, so is `A (k + 1)`: for a minimal projection `r` of `A k`,
elements of `A (k + 1) r` that are orthonormal for the trace give partial isometries `x e` from
`r e` with orthogonal ranges, and the trace bounds their number.

## Main results

* `Canon.Subfactor.IsRowData.finiteDimensional_succ`
-/

noncomputable section

open scoped ComplexOrder

namespace Canon.Subfactor.IsRowData

universe u

variable {A : ℕ → Type u} [∀ k, Ring (A k)] [∀ k, Algebra ℂ (A k)] [∀ k, StarRing (A k)]
  {e : ∀ k, A (k + 2)} {ι : ∀ k, A k →⋆ₐ[ℂ] A (k + 1)} {φ : ∀ k, A k →ₗ[ℂ] ℂ} {τ : ℝ}
  (h : IsRowData e ι φ τ) [∀ k, StarModule ℂ (A k)]

include h

theorem trace_star {k : ℕ} (x : A k) : φ k (star x) = starRingEnd ℂ (φ k x) := by
  have him : ∀ a : A k, (φ k (star a * a)).im = 0 := fun a => by
    rcases eq_or_ne a 0 with rfl | ha
    · simp
    · exact (Complex.pos_iff.1 (h.trace_pos k a ha)).2.symm
  have h1 := him 1
  have hx := him x
  have h2 := him (x + 1)
  have h3 := him (x + Complex.I • (1 : A k))
  simp only [star_add, star_smul, star_one, mul_add, add_mul, mul_one, one_mul, smul_mul_assoc,
    mul_smul_comm, map_add, map_smul, smul_eq_mul, Complex.add_im, Complex.mul_im,
    Complex.mul_re, Complex.star_def, Complex.conj_I, Complex.neg_re, Complex.neg_im, Complex.I_re,
    Complex.I_im] at h1 h2 h3
  apply Complex.ext <;> simp only [Complex.conj_re, Complex.conj_im] <;> linarith

/-- A row is finite dimensional as soon as its first algebra is. -/
theorem finiteDimensional_succ {k : ℕ} [FiniteDimensional ℂ (A k)] :
    FiniteDimensional ℂ (A (k + 1)) := by
  classical
  obtain ⟨n, r₀, hr₀, -, hsum⟩ := exists_isMinimalProjection_sum_eq (IsStarProjection.one (A k))
  suffices ∀ r, IsMinimalProjection r →
      FiniteDimensional ℂ (LinearMap.range (LinearMap.mulRight ℂ (ι k r))) by
    have := fun i => this (r₀ i) (hr₀ i)
    refine Module.Finite.of_surjective
      (LinearMap.lsum ℂ (fun i => LinearMap.range (LinearMap.mulRight ℂ (ι k (r₀ i)))) ℂ
        fun i => Submodule.subtype _) fun x => ?_
    refine ⟨fun i => ⟨x * ι k (r₀ i), x, rfl⟩, ?_⟩
    simp [← Finset.mul_sum, ← map_sum, hsum]
  intro r hr'
  by_contra hfin
  set V := LinearMap.range (LinearMap.mulRight ℂ (ι k r))
  set q := ι (k + 1) (ι k r) * e k
  have hq := h.isStarProjection_reflect hr'.1
  have hV : ∀ x ∈ V, x * ι k r = x := by
    rintro _ ⟨y, rfl⟩
    simp [mul_assoc, ← map_mul, hr'.1.isIdempotentElem.eq]
  -- orthonormal families of every size in `V`
  have hfam : ∀ n : ℕ, ∃ x : Fin n → A (k + 1), (∀ i, x i ∈ V) ∧
      ∀ i j, φ (k + 1) (star (x i) * x j) = if i = j then φ k r else 0 := by
    intro n
    induction n with
    | zero => exact ⟨Fin.elim0, fun i => i.elim0, fun i => i.elim0⟩
    | succ n ih =>
      obtain ⟨x, hx, horth⟩ := ih
      have hr0 : φ k r ≠ 0 := fun h0 => hr'.2.1 (h.eq_zero_of_trace_eq_zero (by
        rwa [hr'.1.isSelfAdjoint.star_eq, hr'.1.isIdempotentElem.eq]))
      obtain ⟨y, hy, hyn⟩ : ∃ y ∈ V, y ∉ Submodule.span ℂ (Set.range x) := by
        by_contra! hall
        have : FiniteDimensional ℂ (Submodule.span ℂ (Set.range x)) :=
          FiniteDimensional.span_of_finite ℂ (Set.finite_range x)
        exact hfin (Submodule.finiteDimensional_of_le hall)
      set c : Fin n → ℂ := fun i => φ (k + 1) (star (x i) * y) / φ k r
      set z := y - ∑ i, c i • x i
      have hz0 : z ≠ 0 := fun h0 => hyn (by
        rw [sub_eq_zero.1 h0]
        exact sum_mem fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩))
      have horthz : ∀ i, φ (k + 1) (star (x i) * z) = 0 := fun i => by
        simp only [z, c, mul_sub, Finset.mul_sum, mul_smul_comm, map_sub, map_sum, map_smul, horth,
          smul_eq_mul, mul_ite, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, if_true,
          div_mul_cancel₀ _ hr0, sub_self]
      have hpz := h.trace_pos (k + 1) z hz0
      have hpr : 0 < φ k r := by
        simpa [hr'.1.isSelfAdjoint.star_eq, hr'.1.isIdempotentElem.eq] using
          h.trace_pos k r hr'.2.1
      set s : ℝ := √((φ k r).re / (φ (k + 1) (star z * z)).re)
      have hs : (s : ℂ) * s * φ (k + 1) (star z * z) = φ k r := by
        rw [← Complex.ofReal_mul, Real.mul_self_sqrt (div_nonneg (Complex.pos_iff.1 hpr).1.le
          (Complex.pos_iff.1 hpz).1.le)]
        apply Complex.ext
        · rw [Complex.re_ofReal_mul, div_mul_cancel₀ _ (Complex.pos_iff.1 hpz).1.ne']
        · rw [Complex.im_ofReal_mul, ← (Complex.pos_iff.1 hpz).2, ← (Complex.pos_iff.1 hpr).2,
            mul_zero]
      refine ⟨Fin.snoc x ((s : ℂ) • z), fun i => ?_, fun i j => ?_⟩
      · refine Fin.lastCases ?_ (fun i => ?_) i
        · simp only [Fin.snoc_last]
          exact Submodule.smul_mem _ _
            (sub_mem hy (sum_mem fun i _ => Submodule.smul_mem _ _ (hx i)))
        · simpa using hx i
      · have horthz' : ∀ i, φ (k + 1) (star z * x i) = 0 := fun i => by
          have hsym := congrArg (φ (k + 1)) (star_mul (star (x i)) z)
          rw [star_star] at hsym
          rw [← hsym, h.trace_star, horthz i, map_zero]
        refine Fin.lastCases ?_ (fun i => ?_) i <;> refine Fin.lastCases ?_ (fun j => ?_) j
        · simp [star_smul, ← mul_assoc, hs]
        · simp [star_smul, horthz', (Fin.castSucc_lt_last j).ne']
        · simp [horthz, (Fin.castSucc_lt_last i).ne]
        · simp [horth]
  -- their partial isometries have orthogonal ranges
  have hbound : ∀ n : ℕ, (n : ℝ) * (φ (k + 2) q).re ≤ (φ (k + 2) 1).re := fun n => by
    obtain ⟨x, hx, horth⟩ := hfam n
    set v : Fin n → A (k + 2) := fun i => ι (k + 1) (x i) * e k
    have hvv : ∀ i j, star (v i) * v j = if i = j then q else 0 := fun i j => by
      obtain ⟨z, hz⟩ := h.corner k (star (x i) * x j)
      have h1 : star (v i) * v j = ι (k + 1) (ι k z) * e k := by
        rw [← hz]
        simp only [v, star_mul, h.proj_star, ← map_star, map_mul, mul_assoc]
      have hzr : r * z * r = z := by
        refine h.eq_of_map_map_mul_proj ?_
        have hl : ι k r * star (x i) = star (x i) := by
          conv_rhs => rw [← hV _ (hx i), star_mul, ← map_star, hr'.1.isSelfAdjoint.star_eq]
        calc ι (k + 1) (ι k (r * z * r)) * e k
            = ι (k + 1) (ι k r) * (ι (k + 1) (ι k z) * e k) * ι (k + 1) (ι k r) := by
              simp only [map_mul, mul_assoc, h.commute]
          _ = e k * ι (k + 1) (ι k r * (star (x i) * x j) * ι k r) * e k := by
              rw [← hz, map_mul, map_mul]
              simp only [← mul_assoc]
              rw [mul_assoc _ (e k) (ι (k + 1) (ι k r)), h.commute, ← mul_assoc,
                ← h.commute k r]
              simp only [map_mul, ← mul_assoc]
          _ = ι (k + 1) (ι k z) * e k := by
              rw [← mul_assoc (ι k r), hl, mul_assoc (star (x i)), hV _ (hx j), hz]
      obtain ⟨c, hc⟩ := hr'.exists_mul_mul_eq_smul (h.trace_pos k) z
      rw [hzr] at hc
      have h2 := congrArg (φ (k + 2)) hz
      rw [mul_assoc, h.trace_mul_comm, mul_assoc, h.proj_mul_self, h.markov, horth, h.markov,
        h.trace_map, hc, map_smul, smul_eq_mul] at h2
      have hr0 : φ k r ≠ 0 := fun h0 => hr'.2.1 (h.eq_zero_of_trace_eq_zero (by
        rwa [hr'.1.isSelfAdjoint.star_eq, hr'.1.isIdempotentElem.eq]))
      have hcv : c = if i = j then 1 else 0 := by
        refine mul_right_cancel₀ hr0 (mul_left_cancel₀ (Complex.ofReal_ne_zero.2 h.pos.ne') ?_)
        rw [← h2]
        split_ifs <;> simp
      rw [h1, hc, hcv]
      split_ifs <;> simp [q]
    have hvq : ∀ i, v i * q = v i := fun i => by
      simp only [v, q]
      rw [← mul_assoc, mul_assoc _ (e k) (ι (k + 1) (ι k r)), h.commute, ← mul_assoc, ← map_mul,
        hV _ (hx i), mul_assoc, h.proj_mul_self]
    set P := ∑ i, v i * star (v i)
    have hP : star P * P = P := by
      simp only [P, star_sum, star_mul, star_star, Finset.sum_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      simp only [← mul_assoc, mul_assoc (v _) (star (v _)) (v _), hvv, mul_ite, ite_mul, mul_zero,
        zero_mul, Finset.sum_ite_eq', Finset.mem_univ, if_true, hvq]
    have hPs : star P = P := by simp [P, star_sum, star_mul]
    have hnn : 0 ≤ φ (k + 2) (star (1 - P) * (1 - P)) := by
      rcases eq_or_ne (1 - P) 0 with h0 | h0
      · simp [h0]
      · exact (h.trace_pos _ _ h0).le
    have heq : star (1 - P) * (1 - P) = 1 - P := by
      rw [star_sub, star_one, hPs]
      calc (1 - P) * (1 - P) = 1 - P - P + P * P := by noncomm_ring
        _ = 1 - P := by rw [hPs] at hP; rw [hP]; abel
    have hφP : φ (k + 2) P = (n : ℂ) * φ (k + 2) q := by
      simp [P, h.trace_mul_comm (k + 2) (v _), hvv]
    rw [heq, map_sub, hφP] at hnn
    simpa using (Complex.nonneg_iff.1 hnn).1
  have hq0 : 0 < (φ (k + 2) q).re := by
    have := h.trace_pos _ q (h.isMinimalProjection_reflect hr').2.1
    rw [hq.isSelfAdjoint.star_eq, hq.isIdempotentElem.eq] at this
    exact (Complex.pos_iff.1 this).1
  obtain ⟨n, hn⟩ := exists_nat_gt ((φ (k + 2) 1).re / (φ (k + 2) q).re)
  exact absurd (hbound n) (not_le.2 ((div_lt_iff₀ hq0).1 hn))

end Canon.Subfactor.IsRowData

end
