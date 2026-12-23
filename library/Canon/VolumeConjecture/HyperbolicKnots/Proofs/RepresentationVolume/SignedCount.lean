import Canon.Bridge.Proofs.Hyperbolic.Structures
import Canon.Lemmas.FurtherNotions.IdealDegree.EqualCounts
import Canon.Manifold3.GromovNorm.Proofs.Smearing.Degree

/-!
# Signed counts of straight simplices

The signed number of the translates of a point in a straight simplex, in the two models of
hyperbolic space, and the simplices with one vertex at the centre of a horoball and the others in
it, which contain no point outside the horoball.

## Main results

* `KashaevVolumeConjecture.RepresentationVolume.ae_coverCount_eq`: the two counts agree up to sign.
* `KashaevVolumeConjecture.RepresentationVolume.sector_subset_above`
-/

noncomputable section

open Finset Module Hyperbolic Hyperbolic.SiteCells Hyperbolic.CompleteStructure MeasureTheory
  FurtherNotions.IdealDegree
open Canon (coneSign)
open Canon.UpperHalfSpace3 (lorentzPoint)
open Hyperbolic.UpperHalfSpace (toOther)
open Manifold3.GromovThurston (coverCount)
open scoped MatrixGroups OnePoint

namespace KashaevVolumeConjecture.RepresentationVolume

/-- The entries of a Hermitian matrix in the order of the other model. -/
def formVector : Space ≃ₗ[ℝ] (Fin 4 → ℝ) :=
  spaceEquiv.trans (LinearEquiv.funCongrLeft ℝ ℝ (Equiv.swap 2 3))

/-- The form of a point of the other model is the matrix of the point. -/
theorem formVector_ofPoint (p : UpperHalfSpace) :
    formVector (ofPoint p) = lorentzPoint (toOther p) := by
  have hp := p.t_pos.ne'
  rw [Canon.UpperHalfSpace3.lorentzPoint_eq, UpperHalfSpace.toOther_base,
    UpperHalfSpace.toOther_height]
  have e : p.z / (p.t : ℂ) = ((p.t⁻¹ : ℝ) : ℂ) * p.z := by
    rw [Complex.ofReal_inv, div_eq_inv_mul]
  funext i
  fin_cases i
  · show (Complex.normSq p.z + p.t ^ 2) / p.t = p.t⁻¹ * _
    rw [div_eq_inv_mul]; rfl
  · show 1 / p.t = p.t⁻¹ * 1
    rw [one_div, mul_one]
  · show (p.z / (p.t : ℂ)).re = p.t⁻¹ * p.z.re
    rw [e, Complex.re_ofReal_mul]
  · show (p.z / (p.t : ℂ)).im = p.t⁻¹ * p.z.im
    rw [e, Complex.im_ofReal_mul]

/-- The two orders of the entries have opposite orientations. -/
theorem det_formVector (x : Fin 4 → Space) :
    (Matrix.of fun i => formVector (x i)).det = -spaceFrame.det x := by
  rw [Basis.det_apply, ← Matrix.det_transpose (spaceFrame.toMatrix x),
    ← Matrix.det_transpose (Matrix.of _)]
  have := Matrix.det_permute (Equiv.swap (2 : Fin 4) 3) ((spaceFrame.toMatrix x))
  rw [Equiv.Perm.sign_swap (by decide)] at this
  rw [Matrix.det_transpose (spaceFrame.toMatrix x)]
  simp only [Units.val_neg, Units.val_one, Int.cast_neg, Int.cast_one, neg_mul, one_mul] at this
  rw [← this]
  rfl

/-- Outside the planes through three of them, a vector is counted by its signed cone with the
opposite of the sign of the determinant. -/
theorem coneSign_formVector (x : Fin 4 → Space) {q : Space}
    (hq : ∀ i, q ∉ Submodule.span ℝ (x '' {k | k ≠ i})) :
    coneSign (fun i => formVector (x i)) (formVector q) =
      -((SignType.sign (spaceFrame.det x) : ℤ) * (coneSpan x).indicator (fun _ => 1) q) := by
  classical
  by_cases h0 : spaceFrame.det x = 0
  · rw [Canon.coneSign_eq_zero_of_det_eq_zero (by rw [det_formVector, h0, neg_zero]), h0, sign_zero]
    simp
  have hdet : (Matrix.of fun i => formVector (x i)).det ≠ 0 := by
    rw [det_formVector]
    exact neg_ne_zero.2 h0
  obtain ⟨c, hc⟩ := Canon.exists_coords hdet (formVector q)
  have hcq : q = ∑ i, c i • x i := by
    refine formVector.injective ?_
    rw [← hc, map_sum]
    simp only [map_smul]
  have hc0 : ∀ i, c i ≠ 0 := fun i hi => hq i (by
    rw [hcq]
    refine Submodule.sum_mem _ fun k _ => ?_
    by_cases hk : k = i
    · rw [hk, hi, zero_smul]
      exact Submodule.zero_mem _
    · exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨k, hk, rfl⟩))
  have hli : LinearIndependent ℝ x :=
    ((Basis.is_basis_iff_det spaceFrame).2 (isUnit_iff_ne_zero.2 h0)).1
  have hmem : q ∈ coneSpan x ↔ ∀ i, 0 < c i := by
    refine ⟨fun ⟨d, hd, hqd⟩ i => ?_, fun h => ⟨c, fun i => (h i).le, hcq⟩⟩
    have h1 : ∑ k, (c k - d k) • x k = 0 := by
      simp only [sub_smul, sum_sub_distrib]
      rw [← hqd, ← hcq, sub_self]
    have h2 := Fintype.linearIndependent_iff.1 hli _ h1 i
    exact lt_of_le_of_ne (by rw [sub_eq_zero.1 h2]; exact hd i) (hc0 i).symm
  rw [← hc, Canon.coneSign_sum hdet, det_formVector, Left.sign_neg]
  by_cases h : ∀ i, 0 < c i
  · rw [if_pos h, Set.indicator_of_mem (hmem.2 h), mul_one]
    cases SignType.sign (spaceFrame.det x) <;> rfl
  · rw [if_neg h, Set.indicator_of_notMem (mt hmem.1 h), mul_zero, neg_zero]

variable {X : Type*} [TopologicalSpace X]

/-- **The two signed counts agree up to sign.** -/
theorem ae_coverCount_eq (S : CompleteStructure X) (v : Fin 4 → UpperHalfSpace) :
    ∀ᵐ q : UpperHalfSpace, coverCount (otherGroup S.Γ) (fun i => toOther (v i)) (toOther q) =
      -(signedCount S (fun i => ofPoint (v i)) q : ℝ) := by
  have := FiniteTypeFoundations.countable_group S
  have hgen : ∀ᵐ p : UpperHalfSpace, ∀ (γ : S.Γ) (i : Fin 4),
      ofPoint (γ • p) ∉ Submodule.span ℝ ((fun i => ofPoint (v i)) '' {k | k ≠ i}) := by
    refine ae_all_iff.2 fun γ => ae_all_iff.2 fun i => ?_
    have hW : Submodule.span ℝ ((fun i => ofPoint (v i)) '' {k | k ≠ i}) ≠ ⊤ := fun h => by
      have h1 := finrank_span_finset_le_card (R := ℝ)
        ((univ.filter fun k : Fin 4 => k ≠ i).image fun i => ofPoint (v i))
      rw [coe_image, coe_filter_univ, Set.finrank, h, finrank_top, finrank_eq_card_basis spaceFrame,
        Fintype.card_fin] at h1
      have h2 : ∀ i : Fin 4, (univ.filter fun k : Fin 4 => k ≠ i).card = 3 := by decide
      exact absurd (h1.trans (card_image_le.trans (h2 i).le)) (by norm_num)
    have h0 := (Hyperbolic.UpperHalfSpace.measurePreserving_isometryEquiv
      γ.1).quasiMeasurePreserving.preimage_null (volume_preimage_ofPoint_eq_zero hW)
    exact (measure_eq_zero_iff_ae_notMem.1 h0).mono fun p hp h => hp h
  filter_upwards [hgen] with q hq
  have h1 : coverCount (otherGroup S.Γ) (fun i => toOther (v i)) (toOther q) = ∑ᶠ γ : S.Γ,
      (coneSign (fun i => lorentzPoint (toOther (v i))) (lorentzPoint (toOther (γ.1 q))) : ℝ) :=
    (finsum_eq_of_bijective (otherGroupEquiv S.Γ) (otherGroupEquiv S.Γ).bijective fun γ => by
      rw [← otherGroupEquiv_smul γ q]
      rfl).symm
  have h2 : ∀ γ : S.Γ, (coneSign (fun i => lorentzPoint (toOther (v i)))
      (lorentzPoint (toOther (γ.1 q))) : ℝ) =
        -((SignType.sign (spaceFrame.det fun i => ofPoint (v i)) : ℤ) : ℝ) *
          {γ : S.Γ | γ • q ∈ sector fun i => ofPoint (v i)}.indicator (fun _ => 1) γ := fun γ => by
    simp only [← formVector_ofPoint]
    refine (congrArg Int.cast (coneSign_formVector _ (hq γ))).trans ?_
    push_cast
    rw [neg_mul]
    congr 2
    by_cases h : ofPoint (γ • q) ∈ coneSpan fun i => ofPoint (v i)
    · exact ((congrArg Int.cast (Set.indicator_of_mem h _)).trans Int.cast_one).trans
        (Set.indicator_of_mem (s := {γ : S.Γ | γ • q ∈ sector fun i => ofPoint (v i)})
          (f := fun _ => (1 : ℝ)) h).symm
    · exact ((congrArg Int.cast (Set.indicator_of_notMem h _)).trans Int.cast_zero).trans
        (Set.indicator_of_notMem (s := {γ : S.Γ | γ • q ∈ sector fun i => ofPoint (v i)})
          (f := fun _ => (1 : ℝ)) h).symm
  have h3 (A : Set S.Γ) : ∑ᶠ γ ∈ A, (1 : ℝ) = A.ncard := by
    obtain hA | hA := A.infinite_or_finite
    · rw [hA.ncard, finsum_mem_eq_zero_of_infinite (by simpa [Function.support_const] using hA),
        Nat.cast_zero]
    · simp [finsum_mem_eq_finite_toFinset_sum _ hA, Set.ncard_eq_toFinset_card A hA]
  rw [h1, finsum_congr h2, signedCount]
  refine (smul_finsum (-((SignType.sign (spaceFrame.det fun i => ofPoint (v i)) : ℤ) : ℝ))
    _).symm.trans ?_
  rw [← finsum_mem_def, h3, smul_eq_mul, neg_mul]
  push_cast
  rfl

/-- A simplex with one vertex at the centre of a horoball and the others inside lies inside. -/
theorem polar_lt_of_eq_sum {ι : Type*} [Fintype ι] {n : Space} (hn : n ∈ causal)
    (hn₀ : quad n = 0) {T : ℝ} (hT : 0 < T) {a : ι → UpperHalfSpace}
    (ha : ∀ i, polar n (ofPoint (a i)) < T) {c : ι → ℝ} (hc : ∀ i, 0 ≤ c i) {s : ℝ} (hs : 0 ≤ s)
    {q : UpperHalfSpace} (hq : ofPoint q = ∑ i, c i • ofPoint (a i) + s • n) :
    polar n (ofPoint q) < T := by
  have h1 : polar n (ofPoint q) = ∑ i, c i * polar n (ofPoint (a i)) := by
    rw [hq, map_add, map_sum, map_smul, polar_self, hn₀]
    simp
  have h2 : ∑ i, c i ≤ 1 := by
    have h3 : 2 = ∑ i, c i * polar (ofPoint q) (ofPoint (a i)) + s * polar (ofPoint q) n := by
      have e := polar_self (ofPoint q)
      rw [quad_ofPoint, mul_one] at e
      rw [← e]
      conv_lhs => rw [hq, map_add, map_sum, map_smul]
      rw [← hq]
      simp
    have h4 : ∑ i, c i * 2 ≤ ∑ i, c i * polar (ofPoint q) (ofPoint (a i)) :=
      sum_le_sum fun i _ => mul_le_mul_of_nonneg_left
        (by rw [polar_ofPoint]; linarith [Real.one_le_cosh (dist q (a i))]) (hc i)
    rw [← sum_mul] at h4
    linarith [mul_nonneg hs (polar_nonneg (future_subset_causal (ofPoint_mem_future q)) hn)]
  rw [h1]
  by_cases h0 : ∀ i, c i = 0
  · simpa [h0] using hT
  · push Not at h0
    obtain ⟨i, hi⟩ := h0
    calc ∑ i, c i * polar n (ofPoint (a i)) < ∑ i, c i * T :=
          sum_lt_sum (fun j _ => mul_le_mul_of_nonneg_left (ha j).le (hc j))
            ⟨i, mem_univ i, mul_lt_mul_of_pos_left (ha i) ((hc i).lt_of_ne' hi)⟩
      _ ≤ T := by rw [← sum_mul]; exact mul_le_of_le_one_left hT.le h2

variable {S : CompleteStructure X} {k : ℕ} {m l : Fin k → S.Γ}
  {g : Fin k → SL(2, ℂ)} {a b : Fin k → ℂ}

/-- The horoball of a parabolic fixed point in terms of the null vector of its coordinate. -/
theorem mem_above_iff (hΓ : S.IsOriented) (h : S.IsCuspCoordinates m l g a b) {T : ℝ} (hT : 0 < T)
    (p : S.Cusp) (q : UpperHalfSpace) : q ∈ h.above hΓ T p ↔
      polar (congruence (h.coord hΓ p) ((1, 0, 0) : Space)) (ofPoint q) < 1 / T := by
  constructor
  · rintro ⟨q, hq, rfl⟩
    rw [polar_congruence_infty_ofPoint]
    exact one_div_lt_one_div_of_lt hT hq
  · intro hq
    rw [← smul_inv_smul (h.coord hΓ p) q, polar_congruence_infty_ofPoint] at hq
    exact ⟨(h.coord hΓ p)⁻¹ • q, (one_div_lt_one_div (UpperHalfSpace.t_pos _) hT).1 hq,
      smul_inv_smul _ q⟩

/-- A simplex with three vertices in a horoball and the fourth at its centre lies in it. -/
theorem sector_subset_above (hΓ : S.IsOriented) (h : S.IsCuspCoordinates m l g a b) {T : ℝ}
    (hT : 0 < T) {p : S.Cusp} {u : Fin 3 → UpperHalfSpace} (hu : ∀ i, u i ∈ h.above hΓ T p) :
    sector ![ofPoint (u 0), ofPoint (u 1), ofPoint (u 2), infinityVector p.1] ⊆
      h.above hΓ T p := by
  rintro q ⟨c, hc, hq⟩
  obtain ⟨κ, hκ, e⟩ := exists_congruence_infinityVector (h.coord hΓ p) ∞
  rw [h.coord_infty hΓ p, show infinityVector ∞ = ((1, 0, 0) : Space) by
    simp [infinityVector, PreBloch.coord]] at e
  rw [mem_above_iff hΓ h hT]
  refine polar_lt_of_eq_sum (a := u) (c := fun i => c i.castSucc) (s := c 3 / κ) ?_ ?_
    (one_div_pos.2 hT) (fun i => (mem_above_iff hΓ h hT p _).1 (hu i)) (fun i => hc _)
    (div_nonneg (hc 3) hκ.le) ?_
  · rw [e]
    exact smul_mem_causal hκ.le (infinityVector_mem_causal _).1
  · rw [quad_congruence]
    simp [quad]
  · rw [e, smul_smul, div_mul_cancel₀ _ hκ.ne', hq, Fin.sum_univ_castSucc, Fin.sum_univ_three,
      Fin.sum_univ_three]
    rfl

end KashaevVolumeConjecture.RepresentationVolume
