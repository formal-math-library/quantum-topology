import Canon.Other.Proofs.Lemmas.Analysis.SmoothTransition
import Canon.Other.Proofs.Lemmas.Knot.Tangle.SlabVerticalArc
import Canon.Other.Proofs.Lemmas.Skein.QuantumTrace.Slab.StripTurning

/-!
# Vertically framed arcs are homotopic to standard arcs

A slab band of one arc with injective projection to the last two coordinates, framed along the
first, is homotopic to the vertical segment when it starts at the bottom and ends at the top, and to
a U hanging from the top when both ends are there and the end with the smaller first coordinate is
also the left one in the projection.

## Main results

* `Canon.IsSlabBand.exists_straight_across`
* `Canon.IsSlabBand.exists_straight_below`
-/

noncomputable section

open Set Function
open scoped ContDiff Real

namespace Canon

private abbrev E := EuclideanSpace ℝ (Fin 3)

variable {n m : ℕ} {e : Fin 1 × Fin 2 ≃ Fin n ⊕ Fin m} {γ W : Fin 1 ⊕ Fin 0 → ℝ → E}

/-- The complex coordinate of the projection to the last two coordinates. -/
private abbrev planarCoord (γ : Fin 1 ⊕ Fin 0 → ℝ → E) (t : ℝ) : ℂ :=
  (γ (.inl 0) t 1 : ℂ) + (γ (.inl 0) t 2 : ℂ) * Complex.I

/-- The projection of a band framed along the first coordinate is smooth and regular, and its
velocity has at the ends the direction of the faces. -/
private lemma planarCoord_spec (h : IsSlabBand e γ W)
    (hW : ∀ t ∈ Icc (0 : ℝ) 1, ∃ k > (0 : ℝ), W (.inl 0) t = !₂[k, 0, 0]) :
    ContDiffOn ℝ ∞ (planarCoord γ) (Icc 0 1) ∧
      (∀ t ∈ Icc (0 : ℝ) 1, derivWithin (planarCoord γ) (Icc 0 1) t ≠ 0) ∧
      (∀ b : Fin 2, 0 < faceSign (e (0, b)) *
        (endDir b * (derivWithin (planarCoord γ) (Icc 0 1) ((b : ℕ) : ℝ)).im)) ∧
      ∀ t ∈ Icc (0 : ℝ) 1, γ (.inl 0) t 2 ∈ Icc (0 : ℝ) 1 := by
  set d : ℝ → E := fun t => derivWithin (γ (.inl 0)) (Icc 0 1) t with hddef
  have hco : ∀ (j : Fin 3), ∀ t ∈ Icc (0 : ℝ) 1,
      HasDerivWithinAt (fun t => γ (.inl 0) t j) (d t j) (Icc 0 1) t := fun j t ht =>
    (EuclideanSpace.proj (𝕜 := ℝ) j).hasFDerivAt.comp_hasDerivWithinAt t
      ((h.smooth (.inl 0)).differentiableOn (by simp) t ht).hasDerivWithinAt
  have hd : ∀ t ∈ Icc (0 : ℝ) 1, derivWithin (planarCoord γ) (Icc 0 1) t =
      (d t 1 : ℂ) + (d t 2 : ℂ) * Complex.I := fun t ht =>
    ((hco 1 t ht).ofReal_comp.add ((hco 2 t ht).ofReal_comp.mul_const Complex.I)).derivWithin
      (uniqueDiffOn_Icc_zero_one t ht)
  have hsm : ∀ j : Fin 3, ContDiffOn ℝ ∞ (fun t => (γ (.inl 0) t j : ℂ)) (Icc 0 1) := fun j =>
    Complex.ofRealCLM.contDiff.comp_contDiffOn
      ((EuclideanSpace.proj (𝕜 := ℝ) j).contDiff.comp_contDiffOn (h.smooth (.inl 0)))
  refine ⟨(hsm 1).add ((hsm 2).mul contDiffOn_const), fun t ht h0 => ?_, fun b => ?_, ?_⟩
  · rw [hd t ht] at h0
    have h1 : d t 1 = 0 := by simpa using congrArg Complex.re h0
    have h2 : d t 2 = 0 := by simpa using congrArg Complex.im h0
    obtain ⟨k, hk, hWk⟩ := hW t ht
    have hind : LinearIndependent ℝ ![d t, W (.inl 0) t] := h.independent (.inl 0) t ht
    have := (LinearIndependent.pair_iff.1 hind k (-(d t 0)) (by
      ext j
      fin_cases j <;> simp [hWk, h1, h2, mul_comm])).1
    exact hk.ne' this
  · rw [hd _ (by fin_cases b <;> simp)]
    simpa [hddef] using h.transverse 0 b
  · intro t ht
    have hb : ∀ b : Fin 2, γ (.inl 0) ((b : ℕ) : ℝ) 2 ∈ Icc (0 : ℝ) 1 := fun b => by
      rw [h.end_height 0 b]
      cases e (0, b) <;> simp [tangleBoundaryPoint]
    rcases ht.1.eq_or_lt with rfl | h0
    · simpa using hb 0
    rcases ht.2.eq_or_lt with rfl | h1
    · simpa using hb 1
    exact Ioo_subset_Icc_self (h.arc_mem_slab 0 t ⟨h0, h1⟩)

private lemma planarCoord_injOn
    (hinj : InjOn (fun t => (γ (.inl 0) t 1, γ (.inl 0) t 2)) (Icc 0 1)) :
    InjOn (planarCoord γ) (Icc 0 1) := fun s hs t ht he => hinj hs ht (by
  have h1 := congrArg Complex.re he
  have h2 := congrArg Complex.im he
  simp at h1 h2
  exact Prod.ext h1 h2)

/-- An arc from the bottom to the top is homotopic to the vertical segment. -/
theorem IsSlabBand.exists_straight_across {e : Fin 1 × Fin 2 ≃ Fin 1 ⊕ Fin 1}
    (h : IsSlabBand e γ W) (he : e (0, 0) = .inl 0)
    (hW : ∀ t ∈ Icc (0 : ℝ) 1, ∃ k > (0 : ℝ), W (.inl 0) t = !₂[k, 0, 0])
    (hinj : InjOn (fun t => (γ (.inl 0) t 1, γ (.inl 0) t 2)) (Icc 0 1)) :
    ∃ (g : ℝ → E) (_ : IsStraightBand e (fun _ => g : Fin 1 ⊕ Fin 0 → ℝ → E)
        fun _ _ => sightVector),
      Injective (fun t => (g t 0, g t 2)) ∧
      (∀ t ∈ Icc (0 : ℝ) 1, (deriv g t 0, deriv g t 2) ≠ 0) ∧
      SlabHomotopic e (γ, W) (fun _ => g, fun _ _ => sightVector) := by
  have he1 : e (0, 1) = .inr 0 := by
    rcases he1 : e (0, 1) with j | j
    · have := e.injective (he1.trans ((congrArg Sum.inl (Subsingleton.elim j 0)).trans he.symm))
      simp at this
    · rw [Subsingleton.elim j 0]
  set g : ℝ → E := fun t => !₂[1, 0, t] with hg
  have hgd : ∀ t, HasDerivAt g !₂[0, 0, 1] t := fun t => by
    rw [show g = fun t => !₂[(1 : ℝ), 0, 0] + t • !₂[(0 : ℝ), 0, 1] by
      funext t; ext j; fin_cases j <;> simp [hg]]
    simpa using ((hasDerivAt_id' t).smul_const (!₂[(0 : ℝ), 0, 1] : E)).const_add
      (!₂[(1 : ℝ), 0, 0] : E)
  have hgs : ContDiff ℝ ∞ g := (contDiff_piLp 2).2 fun j => by
    fin_cases j <;> simp [hg] <;> fun_prop
  have hgi : Injective fun t => (g t 0, g t 2) := fun s t hst => by
    simpa [hg] using congrArg Prod.snd hst
  have himm : ∀ t ∈ Icc (0 : ℝ) 1, (deriv g t 0, deriv g t 2) ≠ 0 := fun t _ => by
    simp [(hgd t).deriv]
  have hgb : IsStraightBand e (fun _ => g : Fin 1 ⊕ Fin 0 → ℝ → E) fun _ _ => sightVector := by
    refine isStraightBand_sightVector hgs hgi himm (fun t ht => by simpa [hg] using ht) one_pos
      fun b t _ => ?_
    ext j
    fin_cases b <;> fin_cases j <;>
      simp [hg, he, he1, endLine, tangleBoundaryPoint, faceSign, slabEndParam, endDir]
    ring
  obtain ⟨hs, hne, hsign, hrange⟩ := planarCoord_spec h hW
  obtain ⟨L, hL, hLe, hL0, hL1⟩ := exists_log_velocity_of_arc_across hs (planarCoord_injOn hinj) hne
    (fun t ht => by simpa using hrange t ht)
    (by simpa [he, tangleBoundaryPoint] using h.end_height 0 0)
    (by simpa [he1, tangleBoundaryPoint] using h.end_height 0 1)
    (by simpa [he, faceSign, endDir] using hsign 0)
    (by have := hsign 1; simp [he1, faceSign, endDir] at this; linarith)
  exact ⟨g, hgb, hgi, himm, slabHomotopic_sightVector h hW hinj
    (fun j k hjk => absurd hjk (by simp [Subsingleton.elim j k]))
    (fun j k hjk => absurd hjk (by simp [Subsingleton.elim j k])) hL hLe hL0 hL1 hgb
    fun s t _ => by simp [hg]⟩

/-- An arc with both ends on the top whose lower end is on the left is homotopic to a U. -/
theorem IsSlabBand.exists_straight_below {e : Fin 1 × Fin 2 ≃ Fin 0 ⊕ Fin 2}
    (h : IsSlabBand e γ W) (he : e (0, 0) = .inr 0)
    (hW : ∀ t ∈ Icc (0 : ℝ) 1, ∃ k > (0 : ℝ), W (.inl 0) t = !₂[k, 0, 0])
    (hinj : InjOn (fun t => (γ (.inl 0) t 1, γ (.inl 0) t 2)) (Icc 0 1))
    (horder : γ (.inl 0) 0 1 < γ (.inl 0) 1 1) :
    ∃ (g : ℝ → E) (_ : IsStraightBand e (fun _ => g : Fin 1 ⊕ Fin 0 → ℝ → E)
        fun _ _ => sightVector),
      Injective (fun t => (g t 0, g t 2)) ∧
      (∀ t ∈ Icc (0 : ℝ) 1, (deriv g t 0, deriv g t 2) ≠ 0) ∧
      SlabHomotopic e (γ, W) (fun _ => g, fun _ _ => sightVector) := by
  have he1 : e (0, 1) = .inr 1 := by
    rcases he1 : e (0, 1) with j | j
    · exact j.elim0
    · have : j ≠ 0 := fun hj => by
        have := e.injective (he1.trans ((congrArg Sum.inr hj).trans he.symm))
        simp at this
      exact congrArg Sum.inr (by omega)
  set σ : ℝ → ℝ := fun t => Real.smoothTransition (3 * t - 1) with hσ
  set g : ℝ → E := fun t => !₂[1 + σ t, 0, (1 - t) + σ t * (2 * t - 1)] with hg
  have hσs : ContDiff ℝ ∞ σ := Real.smoothTransition.contDiff.comp (by fun_prop)
  have hσm : Monotone σ := Real.smoothTransition.monotone.comp fun s t hst => by linarith
  have hσhalf : ∀ {t : ℝ}, σ t = 1 / 2 → t = 1 / 2 := fun {t} ht => by
    have h0 : 0 < 3 * t - 1 := not_le.1 fun hle => by
      simp [hσ, Real.smoothTransition.zero_of_nonpos hle] at ht
    have h1 : 3 * t - 1 < 1 := not_le.1 fun hle => by
      simp [hσ, Real.smoothTransition.one_of_one_le hle] at ht
    have := smoothTransition_strictMonoOn.injOn ⟨h0.le, h1.le⟩ ⟨by norm_num, by norm_num⟩
      (ht.trans smoothTransition_half.symm)
    linarith
  have hgs : ContDiff ℝ ∞ g := (contDiff_piLp 2).2 fun j => by
    fin_cases j
    exacts [contDiff_const.add hσs, contDiff_const,
      (contDiff_const.sub contDiff_id).add (hσs.mul (by fun_prop))]
  have hgi : Injective fun t => (g t 0, g t 2) := fun s t hst => by
    obtain ⟨h0, h2⟩ := Prod.ext_iff.1 hst
    simp [hg] at h0 h2
    rw [h0] at h2
    rcases mul_eq_zero.1 (show (s - t) * (2 * σ t - 1) = 0 by linear_combination h2) with h | h
    · linarith
    · rw [hσhalf (show σ s = 1 / 2 by linarith), hσhalf (show σ t = 1 / 2 by linarith)]
  have hgd : ∀ t, deriv g t 0 = deriv σ t ∧
      deriv g t 2 = -1 + (deriv σ t * (2 * t - 1) + σ t * 2) := fun t => by
    have hd := ((hgs.differentiable (by simp)) t).hasDerivAt
    have hdσ := ((hσs.differentiable (by simp)) t).hasDerivAt
    have hc : ∀ j : Fin 3, HasDerivAt (fun u => g u j) (deriv g t j) t := fun j =>
      (EuclideanSpace.proj (𝕜 := ℝ) j).hasFDerivAt.comp_hasDerivAt t hd
    exact ⟨(hc 0).unique (by simpa [hg] using hdσ.const_add 1), (hc 2).unique (by
      simpa [hg] using ((hasDerivAt_id' t).const_sub 1).fun_add
        (hdσ.fun_mul (((hasDerivAt_id' t).const_mul 2).sub_const 1)))⟩
  have himm : ∀ t ∈ Icc (0 : ℝ) 1, (deriv g t 0, deriv g t 2) ≠ 0 := fun t _ h0 => by
    simp only [Prod.mk_eq_zero, (hgd t).1, (hgd t).2] at h0
    obtain ⟨hz, h2⟩ := h0
    rw [hz] at h2
    obtain rfl := hσhalf (show σ t = 1 / 2 by linarith)
    have hd : HasDerivAt σ (2 * 3) (1 / 2) := by
      refine HasDerivAt.comp (1 / 2 : ℝ) (h₂ := Real.smoothTransition) ?_
        (by simpa using ((hasDerivAt_id' (1 / 2 : ℝ)).const_mul 3).sub_const 1)
      norm_num
      exact smoothTransition_hasDerivAt_half
    have := hd.deriv
    rw [hz] at this
    norm_num at this
  have hgb : IsStraightBand e (fun _ => g : Fin 1 ⊕ Fin 0 → ℝ → E) fun _ _ => sightVector := by
    refine isStraightBand_sightVector hgs hgi himm (fun t ht => ?_)
      (show (0 : ℝ) < 1 / 3 by norm_num) fun b t ht => ?_
    · have hv : g t 2 = (1 - t) * (1 - σ t) + t * σ t := by simp [hg]; ring
      rw [hv]
      have h0 : 0 ≤ σ t := Real.smoothTransition.nonneg _
      have h1 : σ t ≤ 1 := Real.smoothTransition.le_one _
      rcases h0.eq_or_lt with hz | hz
      · rw [← hz]
        constructor <;> linarith [ht.1, ht.2]
      · exact ⟨by nlinarith [mul_pos ht.1 hz, mul_nonneg (sub_nonneg.2 ht.2.le) (sub_nonneg.2 h1)],
          by nlinarith [mul_pos (sub_pos.2 ht.2) hz, mul_nonneg ht.1.le (sub_nonneg.2 h1)]⟩
    · have ht' := abs_lt.1 ht
      fin_cases b <;> simp at ht' ⊢
      · have : σ t = 0 := Real.smoothTransition.zero_of_nonpos (by linarith [ht'.2])
        ext j
        fin_cases j <;>
          simp [hg, this, he, endLine, tangleBoundaryPoint, faceSign, slabEndParam, endDir]
        ring
      · have : σ t = 1 := Real.smoothTransition.one_of_one_le (by linarith [ht'.1])
        ext j
        fin_cases j <;>
          simp [hg, this, he1, endLine, tangleBoundaryPoint, faceSign, slabEndParam, endDir]
        ring
  obtain ⟨hs, hne, hsign, hrange⟩ := planarCoord_spec h hW
  obtain ⟨L, hL, hLe, hL0, hL1⟩ := exists_log_velocity_of_arc_below hs (planarCoord_injOn hinj) hne
    (fun t ht => by simpa using (hrange t ht).2)
    (by simpa [he, tangleBoundaryPoint] using h.end_height 0 0)
    (by simpa [he1, tangleBoundaryPoint] using h.end_height 0 1)
    (by have := hsign 0; simp [he, faceSign, endDir] at this; linarith)
    (by have := hsign 1; simp [he1, faceSign, endDir] at this; linarith)
    (by simpa using horder)
  refine ⟨g, hgb, hgi, himm, slabHomotopic_sightVector h hW hinj (fun j => j.elim0) ?_ hL hLe hL0
    hL1 hgb fun s t hst => by simpa [hg] using hσm hst⟩
  have h0 : e.symm (.inr 0) = (0, 0) := e.symm_apply_eq.2 he.symm
  have h1 : e.symm (.inr 1) = (0, 1) := e.symm_apply_eq.2 he1.symm
  intro j k hjk
  fin_cases j <;> fin_cases k <;> simp [h0, h1] at hjk ⊢

end Canon
