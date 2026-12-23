import Canon.Other.Proofs.Lemmas.Subfactor.TraceUniqueness
import Mathlib.LinearAlgebra.Span.Basic

/-!
# Projections of a II₁ factor by trace

A II₁ factor has no minimal projections, so below every projection there are subprojections of
every smaller trace; two projections of equal trace that are near in the norm of the trace are
exchanged by a partial isometry that is near both.

## Main results

* `Canon.FiniteVonNeumannAlgebra.exists_le_of_tr`: subprojections of prescribed trace.
* `Canon.FiniteVonNeumannAlgebra.exists_partition`: equal pieces of a projection.
* `Canon.FiniteVonNeumannAlgebra.exists_partialIsometry_near`: near projections of equal trace.
-/

open Filter Topology
open scoped InnerProductSpace ComplexOrder

universe u

namespace Canon.FiniteVonNeumannAlgebra

attribute [local instance] CStarAlgebra.spectralOrder CStarAlgebra.spectralOrderedRing

variable {M : Type u} [CStarAlgebra M] [FiniteVonNeumannAlgebra M]

/-- The trace of a projection is real. -/
theorem tr_eq_re_of_isStarProjection {p : M} (hp : IsStarProjection p) :
    tr p = ((tr p).re : ℂ) := by
  have h := tr_star_mul_self_nonneg p
  rw [hp.isSelfAdjoint.star_eq, hp.isIdempotentElem.eq] at h
  exact Complex.eq_re_of_ofReal_le (r := 0) (by simpa using h)

/-- Two projections of equal trace, one below the other, are equal. -/
theorem eq_of_mul_eq_of_tr_eq {p q : M} (hp : IsStarProjection p) (hq : IsStarProjection q)
    (h : q * p = q) (htr : (tr p).re ≤ (tr q).re) : q = p := by
  have hd : IsStarProjection (p - q) := hq.sub_of_mul_eq_left hp h
  have := tr_re_isStarProjection hd
  rw [map_sub, Complex.sub_re] at this
  have h0 : ‖toL2 (p - q)‖ = 0 := by nlinarith [norm_nonneg (toL2 (p - q))]
  exact (sub_eq_zero.1 (toL2_injective (by rw [norm_eq_zero.1 h0, map_zero]))).symm

/-- The norm of the trace of a partial isometry is that of its initial projection. -/
theorem norm_toL2_of_star_mul_self {v p : M} (hp : IsStarProjection p) (h : star v * v = p) :
    ‖toL2 v‖ = ‖toL2 p‖ := by
  rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), norm_toL2_sq, h, tr_re_isStarProjection hp]

/-- An element of a projection's corner of minimal size is a multiple of it, in square. -/
theorem star_mul_self_eq_of_norm_le {p x : M} (hp : IsStarProjection p) (hx : x * p = x)
    (h : ‖x‖ * ‖toL2 p‖ ≤ ‖toL2 x‖) : star x * x = (‖x‖ ^ 2 : ℝ) • p := by
  have hpx : p * star x = star x := by
    simpa [hp.isSelfAdjoint.star_eq] using congrArg star hx
  set d := (‖x‖ ^ 2 : ℝ) • p - star x * x with hd
  have hd0 : 0 ≤ d := by
    have h1 := star_left_conjugate_le_conjugate
      (CStarAlgebra.star_mul_le_algebraMap_norm_sq (a := x)) p
    rw [hp.isSelfAdjoint.star_eq, Algebra.algebraMap_eq_smul_one, mul_smul_comm, smul_mul_assoc,
      mul_one, hp.isIdempotentElem.eq, ← mul_assoc, hpx, mul_assoc, hx] at h1
    exact sub_nonneg.2 h1
  have htr : (tr d).re ≤ 0 := by
    rw [hd, map_sub, ← Complex.coe_smul, map_smul, smul_eq_mul, Complex.sub_re,
      Complex.re_ofReal_mul, tr_re_isStarProjection hp, ← norm_toL2_sq, ← mul_pow]
    exact sub_nonpos.2 (pow_le_pow_left₀ (by positivity) h 2)
  obtain ⟨s, hs, hs'⟩ : ∃ s : M, 0 ≤ s ∧ s * s = d :=
    ⟨CFC.sqrt d, CFC.sqrt_nonneg d, CFC.sqrt_mul_sqrt_self d⟩
  have : s = 0 := eq_zero_of_trace_star_mul_self_re_le_zero (by
    rwa [(IsSelfAdjoint.of_nonneg hs).star_eq, hs'])
  rw [this, mul_zero] at hs'
  exact (sub_eq_zero.1 (hd ▸ hs'.symm)).symm

/-- A projection without proper subprojections has a corner of scalars. -/
theorem exists_mul_mul_eq_smul_of_minimal {p : M} (hp : IsStarProjection p) (hp0 : p ≠ 0)
    (hmin : ∀ q, IsStarProjection q → q * p = q → q = 0 ∨ q = p) (x : M) :
    ∃ c : ℂ, p * x * p = c • p := by
  have hnorm : ∀ y : M, y * p = y → ‖y‖ * ‖toL2 p‖ ≤ ‖toL2 y‖ := fun y hy => by
    refine le_of_forall_lt_imp_le_of_dense fun a ha => ?_
    rcases lt_or_ge a 0 with ha0 | ha0
    · exact ha0.le.trans (norm_nonneg _)
    obtain ⟨δ, hδ, hδy, rfl⟩ : ∃ δ, 0 ≤ δ ∧ δ < ‖y‖ ∧ δ * ‖toL2 p‖ = a := by
      have h0 : 0 < ‖toL2 p‖ := norm_pos_iff.2 fun h => hp0 (toL2_injective (by rw [h, map_zero]))
      exact ⟨a / ‖toL2 p‖, by positivity, (div_lt_iff₀ h0).2 ha, div_mul_cancel₀ _ h0.ne'⟩
    rcases hδ.eq_or_lt with rfl | hδ
    · simp
    obtain ⟨e, z, he, -, -, -, hdom, hcut, hbd, -⟩ := exists_isStarProjection_cut y hδ
    have hpe : p * e = e := hdom p (by simpa [hp.isSelfAdjoint.star_eq] using congrArg star hy)
    rcases hmin e he (by
      simpa [hp.isSelfAdjoint.star_eq, he.isSelfAdjoint.star_eq] using congrArg star hpe)
      with rfl | rfl
    · rw [sub_zero, mul_one] at hcut
      linarith
    · exact hbd
  have hscalar : ∀ y : M, IsSelfAdjoint y → y * p = y → tr y = 0 → y = 0 := fun y hy hyp hy0 => by
    have hpy : p * y = y := by
      simpa [hp.isSelfAdjoint.star_eq, hy.star_eq] using congrArg star hyp
    have hz : (y + p) * p = y + p := by rw [add_mul, hyp, hp.isIdempotentElem.eq]
    have h1 := star_mul_self_eq_of_norm_le hp hyp (hnorm y hyp)
    have h2 := star_mul_self_eq_of_norm_le hp hz (hnorm _ hz)
    rw [hy.star_eq] at h1
    rw [star_add, hy.star_eq, hp.isSelfAdjoint.star_eq, add_mul, mul_add, mul_add, hyp, hpy,
      hp.isIdempotentElem.eq, h1] at h2
    have h3 : (2 : ℝ) • y = (‖y + p‖ ^ 2 - ‖y‖ ^ 2 - 1 : ℝ) • p := by
      rw [sub_smul, sub_smul, one_smul, two_smul, ← h2]; abel
    have h4 := congrArg tr h3
    rw [← Complex.coe_smul, ← Complex.coe_smul, map_smul, map_smul, hy0, smul_zero] at h4
    rcases smul_eq_zero.1 h4.symm with h | h
    · rw [Complex.ofReal_eq_zero.1 h, zero_smul] at h3
      exact (smul_eq_zero.1 h3).resolve_left two_ne_zero
    · refine absurd ?_ hp0
      refine eq_zero_of_trace_star_mul_self_re_le_zero ?_
      rw [hp.isSelfAdjoint.star_eq, hp.isIdempotentElem.eq, h]
      simp
  have hmain : ∀ y : M, IsSelfAdjoint y → y * p = y → ∃ c : ℂ, y = c • p := fun y hy hyp => by
    refine ⟨(((tr y).re / (tr p).re : ℝ) : ℂ), sub_eq_zero.1 (hscalar _ ?_ ?_ ?_)⟩
    · rw [Complex.coe_smul]
      exact hy.sub ((IsSelfAdjoint.all ((tr y).re / (tr p).re)).smul hp.isSelfAdjoint)
    · rw [sub_mul, smul_mul_assoc, hp.isIdempotentElem.eq, hyp]
    · have h0 : (tr p).re ≠ 0 := by
        rw [tr_re_isStarProjection hp]
        exact pow_ne_zero 2 (norm_ne_zero_iff.2 fun h => hp0 (toL2_injective (by rw [h, map_zero])))
      have hreal : tr y = ((tr y).re : ℂ) := by
        refine Complex.ext rfl ?_
        rw [Complex.ofReal_im]
        have := congrArg Complex.im (tr_star y)
        rw [hy.star_eq, Complex.conj_im] at this
        linarith
      rw [map_sub, map_smul, smul_eq_mul, tr_eq_re_of_isStarProjection hp, hreal,
        ← Complex.ofReal_mul, ← Complex.ofReal_sub]
      simp [h0]
  have hreim := realPart_add_I_smul_imaginaryPart (p * x * p)
  have hcorner : ∀ a : M, p * a * p * p = p * a * p := fun a => by
    rw [mul_assoc, hp.isIdempotentElem.eq]
  have hstar : star (p * x * p) = p * star x * p := by
    simp [hp.isSelfAdjoint.star_eq, mul_assoc]
  obtain ⟨a, ha⟩ := hmain _ (realPart (p * x * p)).2 (by
    rw [realPart_apply_coe, smul_mul_assoc, add_mul, hcorner, hstar, hcorner])
  obtain ⟨b, hb⟩ := hmain _ (imaginaryPart (p * x * p)).2 (by
    rw [imaginaryPart_apply_coe, smul_mul_assoc, smul_mul_assoc, sub_mul, hcorner, hstar,
      hcorner])
  exact ⟨a + Complex.I * b, by rw [add_smul, mul_smul, ← ha, ← hb, hreim]⟩

omit [FiniteVonNeumannAlgebra M] in
/-- In a family of orthogonal copies of a projection, what is left of a larger projection. -/
theorem isStarProjection_sum_copies {p : M} {ι : Type*} [Fintype ι] [DecidableEq ι] {w : ι → M}
    (hw : ∀ i j, star (w i) * w j = if i = j then p else 0) (hwp : ∀ i, w i * p = w i) :
    IsStarProjection (∑ i, w i * star (w i)) := by
  refine ⟨?_, isSelfAdjoint_sum _ fun i _ => IsSelfAdjoint.mul_star_self (w i)⟩
  show (∑ i, w i * star (w i)) * (∑ i, w i * star (w i)) = ∑ i, w i * star (w i)
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.mul_sum, Finset.sum_eq_single i (fun j _ hj => ?_) (by simp)]
  · rw [show w i * star (w i) * (w i * star (w i)) = w i * (star (w i) * w i) * star (w i) by
      noncomm_ring, hw, if_pos rfl, hwp]
  · rw [show w i * star (w i) * (w j * star (w j)) = w i * (star (w i) * w j) * star (w j) by
      noncomm_ring, hw, if_neg (Ne.symm hj), mul_zero, zero_mul]

variable [IIOneFactor M]

/-- A II₁ factor has no minimal projection. -/
theorem exists_proper_subprojection {p : M} (hp : IsStarProjection p) (hp0 : p ≠ 0) :
    ∃ q, IsStarProjection q ∧ q * p = q ∧ q ≠ 0 ∧ q ≠ p := by
  classical
  by_contra hcon
  push Not at hcon
  have hmin : ∀ q, IsStarProjection q → q * p = q → q = 0 ∨ q = p := fun q h1 h2 => by
    by_cases h : q = 0
    · exact Or.inl h
    · exact Or.inr (hcon q h1 h2 h)
  let P : ℕ → Prop := fun n =>
    ∃ w : Fin n → M, (∀ i j, star (w i) * w j = if i = j then p else 0) ∧ ∀ i, w i * p = w i
  have hpos : 0 < (tr p).re := by
    rw [tr_re_isStarProjection hp]
    exact pow_pos (norm_pos_iff.2 fun h => hp0 (toL2_injective (by rw [h, map_zero]))) 2
  have hPle : ∀ n, P n → (n : ℝ) * (tr p).re ≤ 1 := fun n ⟨w, hw, hwp⟩ => by
    have h := (isStarProjection_sum_copies hw hwp).le_one
    have h' := (Complex.le_def.1 (OrderHomClass.mono (tracePos M) h)).1
    simp only [tracePos_apply, map_sum, Complex.re_sum, tr_one, Complex.one_re] at h'
    simpa [tr_mul_comm (w _) (star (w _)), hw] using h'
  obtain ⟨n, ⟨w, hw, hwp⟩, hmax⟩ : ∃ n, P n ∧ ¬ P (n + 1) := by
    by_contra! h
    have hall : ∀ n, P n := fun n => Nat.rec ⟨Fin.elim0, fun i => i.elim0, fun i => i.elim0⟩ h n
    obtain ⟨n, hn⟩ := exists_nat_gt (1 / (tr p).re)
    have := hPle n (hall n)
    rw [div_lt_iff₀ hpos] at hn
    linarith
  set R := ∑ i, w i * star (w i) with hR
  have hRp := isStarProjection_sum_copies hw hwp
  have hRsum : R = 1 := by
    by_contra hne
    have hr := hRp.one_sub
    have hr0 : 1 - R ≠ 0 := sub_ne_zero.2 (Ne.symm hne)
    rcases le_or_gt (tr p).re (tr (1 - R)).re with hle | hlt
    · obtain ⟨v, hv, hvp, hrv⟩ := exists_partialIsometry_of_tr_le hp hr hle
      refine hmax ⟨Fin.snoc w v, fun i j => ?_, fun i => ?_⟩
      · have hRw : ∀ i, R * w i = w i := fun i => by
          rw [hR, Finset.sum_mul, Finset.sum_eq_single i (fun k _ hk => by
            rw [mul_assoc, hw, if_neg hk, mul_zero]) (by simp), mul_assoc, hw, if_pos rfl, hwp]
        have hwv : ∀ i, star (w i) * v = 0 := fun i => by
          rw [← hrv, ← mul_assoc, mul_sub, mul_one, ← hRw i, star_mul,
            hRp.isSelfAdjoint.star_eq, mul_assoc, hRp.isIdempotentElem.eq, sub_self, zero_mul]
        have hvw : ∀ i, star v * w i = 0 := fun i => by simpa using congrArg star (hwv i)
        induction i using Fin.lastCases <;> induction j using Fin.lastCases <;>
          simp [hv, hw, hwv, hvw, Fin.castSucc_ne_last, Ne.symm (Fin.castSucc_ne_last _)]
      · induction i using Fin.lastCases <;> simp [hvp, hwp]
    · obtain ⟨v, hv, hvr, hpv⟩ := exists_partialIsometry_of_tr_le hr hp hlt.le
      have hvproj : IsStarProjection (v * star v) := ⟨by
        show v * star v * (v * star v) = v * star v
        rw [← mul_assoc, mul_assoc v (star v) v, hv, hvr], IsSelfAdjoint.mul_star_self v⟩
      have htr : (tr (v * star v)).re = (tr (1 - R)).re := by rw [tr_mul_comm, hv]
      rcases hmin _ hvproj (by
        have := congrArg star hpv
        rw [star_mul, hp.isSelfAdjoint.star_eq] at this
        rw [mul_assoc, this]) with h | h
      · rw [h, map_zero, Complex.zero_re, tr_re_isStarProjection hr] at htr
        exact hr0 (toL2_injective (by
          rw [map_zero, ← norm_eq_zero, ← sq_eq_zero_iff, ← htr]))
      · rw [h] at htr
        exact hlt.ne htr.symm
  refine IIOneFactor.not_finiteDimensional (M := M) ?_
  have hspan : Submodule.span ℂ (Set.range fun ij : Fin n × Fin n => w ij.1 * star (w ij.2)) =
      ⊤ := eq_top_iff.2 fun x _ => by
    rw [show x = R * x * R by rw [hRsum, one_mul, mul_one], hR, Finset.sum_mul, Finset.sum_mul]
    refine Submodule.sum_mem _ fun i _ => ?_
    rw [Finset.mul_sum]
    refine Submodule.sum_mem _ fun j _ => ?_
    obtain ⟨c, hc⟩ := exists_mul_mul_eq_smul_of_minimal hp hp0 hmin (star (w i) * x * w j)
    have hpw : p * star (w i) = star (w i) := by
      simpa [hp.isSelfAdjoint.star_eq] using congrArg star (hwp i)
    rw [show w i * star (w i) * x * (w j * star (w j)) =
        w i * (p * (star (w i) * x * w j) * p) * star (w j) by
      rw [show p * (star (w i) * x * w j) * p = (p * star (w i)) * x * (w j * p) by noncomm_ring,
        hpw, hwp]; noncomm_ring, hc, mul_smul_comm, hwp, smul_mul_assoc]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨(i, j), rfl⟩)
  exact ⟨hspan ▸ Submodule.fg_span (Set.finite_range _)⟩

/-- Below a nonzero projection there are nonzero projections of arbitrarily small trace. -/
theorem exists_subprojection_tr_lt {p : M} (hp : IsStarProjection p) (hp0 : p ≠ 0) {ε : ℝ}
    (hε : 0 < ε) : ∃ q, IsStarProjection q ∧ q * p = q ∧ q ≠ 0 ∧ (tr q).re < ε := by
  have key : ∀ n : ℕ, ∃ q, IsStarProjection q ∧ q * p = q ∧ q ≠ 0 ∧
      (tr q).re * 2 ^ n ≤ (tr p).re := fun n => by
    induction n with
    | zero => exact ⟨p, hp, hp.isIdempotentElem.eq, hp0, by simp⟩
    | succ n ih =>
      obtain ⟨q, hq, hqp, hq0, hle⟩ := ih
      obtain ⟨r, hr, hrq, hr0, hne⟩ := exists_proper_subprojection hq hq0
      have hrp : r * p = r := by rw [← hrq, mul_assoc, hqp]
      rcases le_or_gt (2 * (tr r).re) (tr q).re with h | h
      · exact ⟨r, hr, hrp, hr0, by
          rw [pow_succ]; nlinarith [pow_pos (two_pos (α := ℝ)) n]⟩
      · refine ⟨q - r, hr.sub_of_mul_eq_left hq hrq, by rw [sub_mul, hqp, hrp],
          sub_ne_zero.2 (Ne.symm hne), ?_⟩
        rw [map_sub, Complex.sub_re, pow_succ]
        nlinarith [pow_pos (two_pos (α := ℝ)) n]
  obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt ((tr p).re / ε) (one_lt_two (α := ℝ))
  obtain ⟨q, hq, hqp, hq0, hle⟩ := key n
  refine ⟨q, hq, hqp, hq0, ?_⟩
  rw [div_lt_iff₀ hε] at hn
  nlinarith [pow_pos (two_pos (α := ℝ)) n]

/-- Below a projection there are subprojections of every smaller trace. -/
theorem exists_le_of_tr {p : M} (hp : IsStarProjection p) {t : ℝ} (ht0 : 0 ≤ t)
    (ht : t ≤ (tr p).re) : ∃ q, IsStarProjection q ∧ q * p = q ∧ (tr q).re = t := by
  classical
  let S : Set M := {q | IsStarProjection q ∧ q * p = q ∧ (tr q).re ≤ t}
  let τ : M → ℝ := fun q => (tr q).re
  have h0 : (0 : M) ∈ S := ⟨.zero _, by simp, by simpa using ht0⟩
  have hstep : ∀ (k : ℕ) (q : S), ∃ r : S, (q : M) * r = q ∧
      ∀ r' ∈ S, (q : M) * r' = q → τ r' ≤ τ r + 1 / ((k : ℝ) + 1) := by
    intro k q
    set E := τ '' {r | r ∈ S ∧ (q : M) * r = q}
    have hne : E.Nonempty := ⟨_, q, ⟨q.2, q.2.1.isIdempotentElem.eq⟩, rfl⟩
    have hbd : BddAbove E := ⟨t, by rintro _ ⟨r, hr, rfl⟩; exact hr.1.2.2⟩
    obtain ⟨_, ⟨r, hr, rfl⟩, hlt⟩ :=
      exists_lt_of_lt_csSup hne (sub_lt_self (sSup E) (show (0 : ℝ) < 1 / (k + 1) by positivity))
    exact ⟨⟨r, hr.1⟩, hr.2, fun r' h1 h2 => by
      linarith [le_csSup hbd (show τ r' ∈ E from ⟨r', ⟨h1, h2⟩, rfl⟩)]⟩
  choose next hext hmax using hstep
  set V : ℕ → S := fun n => Nat.rec ⟨0, h0⟩ next n with hV
  have hVsucc : ∀ n, V (n + 1) = next n (V n) := fun n => rfl
  have hchain : ∀ n m, n ≤ m → (V n : M) * V m = V n := fun n m hnm => by
    induction m, hnm using Nat.le_induction with
    | base => exact (V n).2.1.isIdempotentElem.eq
    | succ m _ ih => rw [hVsucc, ← ih, mul_assoc, hext m (V m)]
  have hd : ∀ n m, n ≤ m → ‖toL2 ((V m : M) - V n)‖ ^ 2 = τ (V m) - τ (V n) := fun n m h => by
    rw [← tr_re_isStarProjection ((V n).2.1.sub_of_mul_eq_left (V m).2.1 (hchain n m h)),
      map_sub, Complex.sub_re]
  have hmono : Monotone fun n => τ (V n) := fun n m h => by
    show τ (V n) ≤ τ (V m)
    nlinarith [hd n m h, sq_nonneg ‖toL2 ((V m : M) - V n)‖]
  have hbdd : BddAbove (Set.range fun n => τ (V n)) :=
    ⟨t, by rintro _ ⟨n, rfl⟩; exact (V n).2.2.2⟩
  have hcau : CauchySeq fun n => toL2 (V n : M) := by
    refine Metric.cauchySeq_iff'.2 fun ε hε => ?_
    obtain ⟨K, hK⟩ := Metric.cauchySeq_iff'.1
      (tendsto_atTop_ciSup hmono hbdd).cauchySeq (ε ^ 2) (by positivity)
    refine ⟨K, fun n hn => ?_⟩
    have h := hK n hn
    rw [Real.dist_eq] at h
    rw [dist_eq_norm, ← map_sub]
    refine lt_of_pow_lt_pow_left₀ 2 hε.le ?_
    rw [hd K n hn]
    exact (le_abs_self _).trans_lt h
  have hVn : ∀ n, ‖(V n : M)‖ ≤ 1 := fun n => (V n).2.1.norm_le
  obtain ⟨q, -, hlim⟩ := exists_tendsto_toL2 hVn hcau
  have hqs : IsStarProjection q := ⟨toL2_injective <| tendsto_nhds_unique
      (tendsto_toL2_mul hVn hlim hlim) (hlim.congr fun n => by rw [(V n).2.1.isIdempotentElem.eq]),
    toL2_injective <| tendsto_nhds_unique (tendsto_toL2_star hlim)
      (hlim.congr fun n => by rw [(V n).2.1.isSelfAdjoint.star_eq])⟩
  have hqp : q * p = q := toL2_injective <| tendsto_nhds_unique
    (tendsto_toL2_mul (y := fun _ => p) (fun _ => le_rfl) hlim tendsto_const_nhds)
    (hlim.congr fun n => by rw [(V n).2.2.1])
  have hnq : ∀ n, (V n : M) * q = V n := fun n => toL2_injective <| tendsto_nhds_unique
    (tendsto_toL2_mul (x := fun _ => (V n : M)) hVn tendsto_const_nhds hlim)
    (tendsto_const_nhds.congr' (eventually_atTop.2 ⟨n, fun m hm => by simp only [hchain n m hm]⟩))
  have hτlim : Tendsto (fun n => τ (V n)) atTop (𝓝 (τ q)) := by
    refine ((hlim.norm.pow 2).congr fun n => ?_).trans_eq ?_
    · exact (tr_re_isStarProjection (V n).2.1).symm
    · rw [← tr_re_isStarProjection hqs]
  have hqt : τ q ≤ t := le_of_tendsto' hτlim fun n => (V n).2.2.2
  refine ⟨q, hqs, hqp, le_antisymm hqt (not_lt.1 fun hlt => ?_)⟩
  have hpq : IsStarProjection (p - q) := hqs.sub_of_mul_eq_left hp hqp
  have hne : p - q ≠ 0 := fun h => by rw [sub_eq_zero.1 h] at ht; linarith
  obtain ⟨r, hr, hrpq, hr0, hrlt⟩ := exists_subprojection_tr_lt hpq hne (sub_pos.2 hlt)
  have hpq' : p * q = q := by
    simpa [hp.isSelfAdjoint.star_eq, hqs.isSelfAdjoint.star_eq] using congrArg star hqp
  have hrq : r * q = 0 := by
    rw [← hrpq, mul_assoc, sub_mul, hpq', hqs.isIdempotentElem.eq, sub_self, mul_zero]
  have hqr : q * r = 0 := by
    simpa [hr.isSelfAdjoint.star_eq, hqs.isSelfAdjoint.star_eq] using congrArg star hrq
  have hrp : r * p = r := by
    rw [← hrpq, mul_assoc, sub_mul, hp.isIdempotentElem.eq, hqp]
  have hS : q + r ∈ S := ⟨hqs.add hr hqr, by rw [add_mul, hqp, hrp], by
    rw [map_add, Complex.add_re]; linarith⟩
  have hbig : ∀ k, τ (q + r) ≤ τ (V (k + 1)) + 1 / ((k : ℝ) + 1) := fun k => by
    rw [hVsucc]
    refine hmax k (V k) _ hS ?_
    rw [mul_add, hnq, ← hnq k, mul_assoc, hqr, mul_zero, add_zero]
  have hpos : 0 < (tr r).re := by
    rw [tr_re_isStarProjection hr]
    exact pow_pos (norm_pos_iff.2 fun h => hr0 (toL2_injective (by rw [h, map_zero]))) 2
  obtain ⟨k, hk⟩ := exists_nat_one_div_lt hpos
  have h1 := hbig k
  have h2 : τ (V (k + 1)) ≤ τ q := hmono.ge_of_tendsto hτlim (k + 1)
  simp only [τ, map_add, Complex.add_re] at h1 h2
  linarith

/-- A projection of trace at least `n t` has `n` orthogonal subprojections of trace `t`. -/
theorem exists_partition {p : M} (hp : IsStarProjection p) {t : ℝ} (ht0 : 0 ≤ t) (n : ℕ)
    (ht : n * t ≤ (tr p).re) :
    ∃ q : Fin n → M, (∀ i, IsStarProjection (q i)) ∧ (∀ i, q i * p = q i) ∧
      (∀ i j, i ≠ j → q i * q j = 0) ∧ ∀ i, (tr (q i)).re = t := by
  induction n generalizing p with
  | zero => exact ⟨Fin.elim0, fun i => i.elim0, fun i => i.elim0, fun i => i.elim0,
      fun i => i.elim0⟩
  | succ n ih =>
    push_cast at ht
    obtain ⟨r, hr, hrp, hrt⟩ := exists_le_of_tr hp ht0 (by nlinarith)
    have hpr : p * r = r := by
      simpa [hp.isSelfAdjoint.star_eq, hr.isSelfAdjoint.star_eq] using congrArg star hrp
    obtain ⟨q, hq, hqp, horth, hqt⟩ := ih (hr.sub_of_mul_eq_left hp hrp) (by
      rw [map_sub, Complex.sub_re]; linarith)
    have hqr : ∀ i, q i * r = 0 := fun i => by
      rw [← hqp i, mul_assoc, sub_mul, hpr, hr.isIdempotentElem.eq, sub_self, mul_zero]
    have hrq : ∀ i, r * q i = 0 := fun i => by
      simpa [hr.isSelfAdjoint.star_eq, (hq i).isSelfAdjoint.star_eq] using congrArg star (hqr i)
    refine ⟨Fin.cons r q, fun i => Fin.cases hr hq i, fun i => ?_, fun i j hij => ?_,
      fun i => Fin.cases hrt hqt i⟩
    · induction i using Fin.cases
      · simpa using hrp
      · rw [Fin.cons_succ, ← hqp _, mul_assoc, sub_mul, hp.isIdempotentElem.eq, hrp]
    · induction i using Fin.cases <;> induction j using Fin.cases
      · exact absurd rfl hij
      · simpa using hrq _
      · simpa using hqr _
      · simpa using horth _ _ fun h => hij (by rw [h])

/-- Projections of equal trace are exchanged by a partial isometry that is as near to the target
as a multiple of their distance. -/
theorem exists_partialIsometry_near {e f : M} (he : IsStarProjection e) (hf : IsStarProjection f)
    (htr : (tr e).re = (tr f).re) :
    ∃ v : M, star v * v = f ∧ v * star v = e ∧ v * f = v ∧ e * v = v ∧
      ‖toL2 (v - e)‖ ≤ 9 * ‖toL2 (e - f)‖ := by
  have hxf : e * f * f = e * f := by rw [mul_assoc, hf.isIdempotentElem.eq]
  obtain ⟨p, z, hp, hw, hwp, -, hdom, hcut, -, hnear⟩ :=
    exists_isStarProjection_cut (e * f) (δ := 1 / 2) one_half_pos
  have hfp : f * p = p := hdom f (by
    simpa [he.isSelfAdjoint.star_eq, hf.isSelfAdjoint.star_eq] using congrArg star hxf)
  have hpf : p * f = p := by
    simpa [hp.isSelfAdjoint.star_eq, hf.isSelfAdjoint.star_eq] using congrArg star hfp
  set d := ‖toL2 (e - f)‖ with hd
  set w := e * f * z with hwdef
  have hew : e * w = w := by
    rw [hwdef, ← mul_assoc, ← mul_assoc, he.isIdempotentElem.eq]
  have hfpd : ‖toL2 (f - p)‖ ≤ 2 * d := by
    have hs : f - p = (f - e) * (f - p) + e * f * (1 - p) * (f - p) := by
      rw [show e * f * (1 - p) * (f - p) = e * (f * (f - p) - f * p * (f - p)) by noncomm_ring,
        mul_sub f f p, hf.isIdempotentElem.eq, hfp, mul_sub p f p, hpf, hp.isIdempotentElem.eq,
        sub_self, sub_zero, ← add_mul, sub_add_cancel, mul_sub, hf.isIdempotentElem.eq, hfp]
    have h1 : ‖f - p‖ ≤ 1 := (hp.sub_of_mul_eq_left hf hpf).norm_le
    have h2 : ‖toL2 ((f - e) * (f - p))‖ ≤ d := by
      refine (norm_toL2_mul_le' _ _).trans ?_
      rw [map_sub, norm_sub_rev, ← map_sub, ← hd]
      exact mul_le_of_le_one_right (norm_nonneg _) h1
    have h3 := norm_toL2_mul_le (e * f * (1 - p)) (f - p)
    have h4 : ‖toL2 (f - p)‖ ≤ ‖toL2 ((f - e) * (f - p))‖ +
        ‖toL2 (e * f * (1 - p) * (f - p))‖ := by
      conv_lhs => rw [hs, map_add]
      exact norm_add_le _ _
    nlinarith [norm_nonneg (toL2 (f - p)),
      mul_le_mul_of_nonneg_right hcut (norm_nonneg (toL2 (f - p)))]
  have hfe : ‖toL2 (f * (f - e) * p)‖ ≤ d := by
    refine (norm_toL2_mul_le' _ _).trans ?_
    refine (mul_le_of_le_one_right (norm_nonneg _) hp.norm_le).trans
      ((norm_toL2_mul_le _ _).trans ?_)
    rw [map_sub, norm_sub_rev, ← map_sub, ← hd]
    exact mul_le_of_le_one_left (norm_nonneg _) hf.norm_le
  have hwd : ‖toL2 (w - e * p)‖ ≤ d := by
    rw [show e * p = e * f * p by rw [mul_assoc, hfp]]
    refine hnear.trans (le_of_eq_of_le ?_ hfe)
    congr 2
    rw [star_mul, he.isSelfAdjoint.star_eq, hf.isSelfAdjoint.star_eq,
      show f * e * (e * f) = f * (e * e) * f by noncomm_ring, he.isIdempotentElem.eq, sub_mul,
      one_mul, mul_sub f f e, hf.isIdempotentElem.eq, sub_mul, hfp, mul_assoc _ f p, hfp]
  have hQ : IsStarProjection (w * star w) := ⟨by
    show w * star w * (w * star w) = w * star w
    rw [← mul_assoc, mul_assoc w (star w) w, hw, hwp], IsSelfAdjoint.mul_star_self w⟩
  have hQe : w * star w * e = w * star w := by
    have := congrArg star hew
    rw [star_mul, he.isSelfAdjoint.star_eq] at this
    rw [mul_assoc, this]
  have hfr : IsStarProjection (f - p) := hp.sub_of_mul_eq_left hf hpf
  have her : IsStarProjection (e - w * star w) := hQ.sub_of_mul_eq_left he hQe
  have htrQ : (tr (w * star w)).re = (tr p).re := by rw [tr_mul_comm, hw]
  obtain ⟨r, hr, hrf, her'⟩ := exists_partialIsometry_of_tr_le hfr her (by
    rw [map_sub, map_sub, Complex.sub_re, Complex.sub_re, htrQ, htr])
  have hwr : star w * r = 0 := by
    rw [← her', ← mul_assoc, mul_sub,
      show star w * e = star w by simpa [he.isSelfAdjoint.star_eq] using congrArg star hew,
      ← mul_assoc, hw,
      show p * star w = star w by simpa [hp.isSelfAdjoint.star_eq] using congrArg star hwp,
      sub_self, zero_mul]
  have hrw : star r * w = 0 := by simpa using congrArg star hwr
  have hwf : w * f = w := by rw [← hwp, mul_assoc, hpf]
  have hrf' : r * f = r := by
    rw [← hrf, mul_assoc, sub_mul, hf.isIdempotentElem.eq, hpf]
  have her'' : e * r = r := by
    rw [← her', ← mul_assoc, mul_sub, he.isIdempotentElem.eq, ← mul_assoc, hew]
  have hev : e * (w + r) = w + r := by rw [mul_add, hew, her'']
  have hvv : star (w + r) * (w + r) = f := by
    rw [star_add, add_mul, mul_add, mul_add, hwr, hrw, hw, hr, add_zero, zero_add,
      add_sub_cancel]
  have hvf : (w + r) * f = w + r := by rw [add_mul, hwf, hrf']
  refine ⟨w + r, hvv, ?_, hvf, hev, ?_⟩
  · refine eq_of_mul_eq_of_tr_eq he ⟨?_, IsSelfAdjoint.mul_star_self _⟩ ?_ ?_
    · show (w + r) * star (w + r) * ((w + r) * star (w + r)) = (w + r) * star (w + r)
      rw [← mul_assoc, mul_assoc (w + r) (star (w + r)) (w + r), hvv, hvf]
    · have := congrArg star hev
      rw [star_mul, he.isSelfAdjoint.star_eq] at this
      rw [mul_assoc, this]
    · rw [tr_mul_comm, hvv, htr]
  · have hrd : ‖toL2 r‖ ≤ 2 * d := by rwa [norm_toL2_of_star_mul_self hfr hr]
    have hep : ‖toL2 (e * p - e * e)‖ ≤ 3 * d := by
      rw [← mul_sub]
      refine (norm_toL2_mul_le _ _).trans ((mul_le_of_le_one_left (norm_nonneg _)
        he.norm_le).trans ?_)
      rw [show p - e = -((e - f) + (f - p)) by abel, map_neg, norm_neg, map_add]
      refine (norm_add_le _ _).trans ?_
      linarith
    have hsplit : toL2 (w + r - e) = toL2 (w - e * p) + toL2 (e * p - e * e) + toL2 r := by
      rw [← map_add, ← map_add]
      refine congrArg toL2 ?_
      rw [he.isIdempotentElem.eq]; abel
    rw [hsplit]
    refine (norm_add₃_le).trans ?_
    nlinarith [norm_nonneg (toL2 (e - f))]

end Canon.FiniteVonNeumannAlgebra
