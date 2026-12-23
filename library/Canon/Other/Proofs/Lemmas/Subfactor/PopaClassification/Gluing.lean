import Canon.Other.Proofs.Lemmas.Subfactor.PopaClassification.Tools
import Canon.Other.Proofs.Lemmas.Subfactor.TraceUniqueness

/-!
# Exhaustion and gluing of pieces

Pieces are chosen greedily for the compressions of a finite set to what the previous ones leave.
They fill all but a small projection,
and after packing their ranges into a common relative commutant they add up to a partial isometry
that carries a given finite set almost into that relative commutant.

## Main results

* `Canon.Subfactor.PopaClassification.exists_exhaustion`
* `Canon.Subfactor.PopaClassification.twoNorm_conj_le`
-/

noncomputable section

universe u

namespace Canon.Subfactor.PopaClassification

open FiniteVonNeumannAlgebra Filter

variable {M : Type u} [CStarAlgebra M] [FiniteVonNeumannAlgebra M]

omit [FiniteVonNeumannAlgebra M] in
/-- A partial isometry is fixed by its range projection. -/
theorem mul_star_mul_self_of_isStarProjection {v : M} (h : IsStarProjection (v * star v)) :
    v * star v * v = v := by
  refine sub_eq_zero.1 ((CStarRing.mul_star_self_eq_zero_iff _).1 ?_)
  calc (v * star v * v - v) * star (v * star v * v - v)
      = v * star v * (v * star v) * (v * star v) - v * star v * (v * star v)
          - (v * star v * (v * star v) - v * star v) := by
        simp only [star_sub, star_mul, star_star]; noncomm_ring
    _ = 0 := by simp [h.isIdempotentElem.eq]

omit [FiniteVonNeumannAlgebra M] in
/-- The support of a partial isometry is a projection. -/
theorem isStarProjection_star_mul_self {v : M} (h : IsStarProjection (v * star v)) :
    IsStarProjection (star v * v) :=
  ⟨show star v * v * (star v * v) = star v * v by
    rw [mul_assoc, ← mul_assoc v, mul_star_mul_self_of_isStarProjection h],
    IsSelfAdjoint.star_mul_self v⟩

omit [FiniteVonNeumannAlgebra M] in
/-- A partial isometry is a contraction. -/
theorem norm_le_one_of_isStarProjection_star_mul_self {v : M}
    (h : IsStarProjection (star v * v)) : ‖v‖ ≤ 1 := by
  have h1 := h.norm_le
  rw [CStarRing.norm_star_mul_self] at h1
  nlinarith [norm_nonneg v]

/-- Multiplication by contractions on both sides decreases the norm of the trace. -/
theorem norm_toL2_mul_mul_le {a b : M} (ha : ‖a‖ ≤ 1) (hb : ‖b‖ ≤ 1) (x : M) :
    ‖toL2 (a * x * b)‖ ≤ ‖toL2 x‖ := by
  refine (norm_toL2_mul_le' _ _).trans ?_
  calc ‖toL2 (a * x)‖ * ‖b‖ ≤ (‖a‖ * ‖toL2 x‖) * ‖b‖ := by
        gcongr; exact norm_toL2_mul_le a x
    _ ≤ (1 * ‖toL2 x‖) * 1 := by gcongr
    _ = ‖toL2 x‖ := by ring

/-- Elements `z` with `z k * star (z l) = 0` are orthogonal for the trace. -/
theorem norm_toL2_sum_sq {ι : Type*} (s : Finset ι) (z : ι → M)
    (hz : ∀ k ∈ s, ∀ l ∈ s, k ≠ l → z k * star (z l) = 0) :
    ‖toL2 (∑ k ∈ s, z k)‖ ^ 2 = ∑ k ∈ s, ‖toL2 (z k)‖ ^ 2 := by
  simp only [norm_toL2_sq]
  rw [star_sum, Finset.sum_mul, map_sum, Complex.re_sum]
  refine Finset.sum_congr rfl fun k hk => ?_
  rw [Finset.mul_sum, map_sum, Finset.sum_eq_single_of_mem k hk fun l hl hlk => ?_]
  rw [tr_mul_comm, hz l hl k hk hlk, map_zero]

/-- Partial isometries `V k`, chosen greedily among the `p (R k)` below the projections `R k`
that the previous ones leave, exhaust `1` when below each nonzero projection there is one that is
admissible for all slightly larger projections. -/
theorem exists_exhaustion (A : StarSubalgebra ℂ M) (p : M → M → Prop)
    (hp : ∀ R v, p R v → v ∈ A ∧ IsStarProjection (v * star v)) (h0 : ∀ R, p R 0)
    (hlim : ∀ R : ℕ → M, (∀ k, R k ∈ A) → (∀ k, IsStarProjection (R k)) →
      (∀ k, R (k + 1) * R k = R (k + 1)) → ∃ R' ∈ A, IsStarProjection R' ∧
        (∀ k, R' * R k = R') ∧ Tendsto (fun k => twoNorm (R k - R')) atTop (nhds 0))
    (hbelow : ∀ R' ∈ A, IsStarProjection R' → R' ≠ 0 → ∃ v, v ≠ 0 ∧ v * R' = v ∧
      ∃ ρ > (0 : ℝ), ∀ R ∈ A, IsStarProjection R → R' * R = R' → twoNorm (R - R') < ρ → p R v)
    {η : ℝ} (hη : 0 < η) :
    ∃ (r : ℕ) (V R : Fin r → M), (∀ k, p (R k) (V k)) ∧
      (∀ k, R k ∈ A ∧ IsStarProjection (R k) ∧ V k * R k = V k) ∧
      (∀ j k, j ≠ k → V j * star (V k) = 0) ∧
      (∀ j k, V j * (R k - star (V k) * V k) = if k < j then V j else 0) ∧
      1 - η ≤ ∑ k, (tr (V k * star (V k))).re ∧ ∑ k, (tr (V k * star (V k))).re ≤ 1 := by
  classical
  set μ : M → ℝ := fun v => (tr (v * star v)).re with hμdef
  have hμ : ∀ R v, p R v → μ v ≤ 1 := fun R v hv => by
    have h1 := tr_re_isStarProjection (hp R v hv).2
    have h2 : ‖toL2 (v * star v)‖ ≤ 1 := by
      rw [norm_toL2, twoNorm, Real.sqrt_le_one]
      exact (tr_star_mul_self_re_le _).trans
        (pow_le_one₀ (norm_nonneg _) (hp R v hv).2.norm_le)
    simp only [hμdef]; nlinarith [norm_nonneg (toL2 (v * star v))]
  have step : ∀ R : {R : M // R ∈ A ∧ IsStarProjection R}, ∃ v, p R.1 v ∧ v * R.1 = v ∧
      ∀ w, p R.1 w → w * R.1 = w → μ w ≤ 2 * μ v := by
    intro R
    set T := μ '' {w | p R.1 w ∧ w * R.1 = w} with hT
    have hbdd : BddAbove T := ⟨1, by rintro _ ⟨w, hw, rfl⟩; exact hμ _ w hw.1⟩
    have hne : T.Nonempty := ⟨_, 0, ⟨h0 _, zero_mul _⟩, rfl⟩
    rcases le_or_gt (sSup T) 0 with hs | hs
    · exact ⟨0, h0 _, zero_mul _, fun w hw hwR => by
        simpa [hμdef] using (le_csSup hbdd ⟨w, ⟨hw, hwR⟩, rfl⟩).trans hs⟩
    · obtain ⟨_, ⟨v, hv, rfl⟩, hlt⟩ := exists_lt_of_lt_csSup hne (half_lt_self hs)
      exact ⟨v, hv.1, hv.2, fun w hw hwR =>
        (le_csSup hbdd ⟨w, ⟨hw, hwR⟩, rfl⟩).trans (by linarith)⟩
  choose v hv hvR hmax using step
  have hE : ∀ R, IsStarProjection (star (v R) * v R) := fun R =>
    isStarProjection_star_mul_self (hp _ _ (hv R)).2
  let next : {R : M // R ∈ A ∧ IsStarProjection R} → {R : M // R ∈ A ∧ IsStarProjection R} :=
    fun R => ⟨R.1 - star (v R) * v R,
      sub_mem R.2.1 (mul_mem (star_mem (hp _ _ (hv R)).1) (hp _ _ (hv R)).1),
      (hE R).sub_of_mul_eq_left R.2.2 (by rw [mul_assoc, hvR R])⟩
  let R : ℕ → {R : M // R ∈ A ∧ IsStarProjection R} :=
    fun k => next^[k] ⟨1, one_mem A, IsStarProjection.one M⟩
  let V : ℕ → M := fun k => v (R k)
  have hR0 : (R 0).1 = 1 := rfl
  have hRsucc : ∀ k, (R (k + 1)).1 = (R k).1 - star (V k) * V k := fun k => by
    simp only [R, Function.iterate_succ_apply']; rfl
  have hRV : ∀ k, (R k).1 * star (V k) = star (V k) := fun k => by
    simpa [(R k).2.2.isSelfAdjoint.star_eq] using congrArg star (hvR (R k))
  have hmono : ∀ k, (R (k + 1)).1 * (R k).1 = (R (k + 1)).1 := fun k => by
    rw [hRsucc, sub_mul, (R k).2.2.isIdempotentElem.eq, mul_assoc, hvR (R k)]
  have hkill : ∀ j, (R (j + 1)).1 * star (V j) = 0 := fun j => by
    have h : star (V j) * V j * star (V j) = star (V j) := by
      simpa [mul_assoc] using
        congrArg star (mul_star_mul_self_of_isStarProjection (hp _ _ (hv (R j))).2)
    rw [hRsucc, sub_mul, hRV, h, sub_self]
  have hkill' : ∀ j k, j < k → (R k).1 * star (V j) = 0 := fun j k hjk => by
    induction k, hjk using Nat.le_induction with
    | base => exact hkill j
    | succ k _ ih => rw [← hmono k, mul_assoc, ih, mul_zero]
  have horth : ∀ j k, j ≠ k → V j * star (V k) = 0 := fun j k hjk => by
    rcases lt_or_gt_of_ne hjk with h | h
    · have h' : V j * (R k).1 = 0 := by
        simpa [(R k).2.2.isSelfAdjoint.star_eq] using congrArg star (hkill' j k h)
      rw [← hRV k, ← mul_assoc, h', zero_mul]
    · show v (R j) * star (V k) = 0
      rw [← hvR (R j), mul_assoc, hkill' k j h, mul_zero]
  have hsum : ∀ r, ∑ k ∈ Finset.range r, μ (V k) = 1 - (tr (R r).1).re := fun r => by
    induction r with
    | zero => simp [hR0, tr_one]
    | succ r ih =>
      rw [Finset.sum_range_succ, ih, hRsucc, map_sub, Complex.sub_re, hμdef]
      simp only [tr_mul_comm (star (V r)) (V r)]
      ring
  have hle : ∀ r, ∑ k ∈ Finset.range r, μ (V k) ≤ 1 := fun r => by
    rw [hsum, tr_re_isStarProjection (R r).2.2]
    nlinarith [norm_nonneg (toL2 (R r).1)]
  obtain ⟨R', hR'A, hR', hR'R, hRlim⟩ := hlim (fun k => (R k).1) (fun k => (R k).2.1)
    (fun k => (R k).2.2) hmono
  have hzero : R' = 0 := by
    by_contra hne
    obtain ⟨w, hw0, hwR, ρ, hρ, hwp⟩ := hbelow R' hR'A hR' hne
    have hpos : 0 < μ w := by
      simp only [hμdef]
      rw [show w * star w = star (star w) * star w by rw [star_star]]
      exact (Complex.pos_iff.1 (tr_star_mul_self_pos _ (star_ne_zero.2 hw0))).1
    obtain ⟨K, hK⟩ := eventually_atTop.1 (hRlim.eventually (gt_mem_nhds hρ))
    obtain ⟨r, hr⟩ := exists_nat_gt (2 / μ w)
    have hbig : ∀ k ∈ Finset.Ico K (K + r), μ w / 2 ≤ μ (V k) := fun k hk => by
      have := hmax (R k) w (hwp _ (R k).2.1 (R k).2.2 (hR'R k) (hK k (Finset.mem_Ico.1 hk).1))
        (by rw [← hwR, mul_assoc, hR'R k])
      linarith
    have := Finset.card_nsmul_le_sum (Finset.Ico K (K + r)) _ _ hbig
    rw [Nat.card_Ico, Nat.add_sub_cancel_left, nsmul_eq_mul,
      Finset.sum_Ico_eq_sub _ (Nat.le_add_right K r)] at this
    rw [div_lt_iff₀ hpos] at hr
    have hnn : 0 ≤ ∑ k ∈ Finset.range K, μ (V k) := Finset.sum_nonneg fun k _ =>
      (tr_re_isStarProjection (hp _ _ (hv (R k))).2).ge.trans' (sq_nonneg _)
    linarith [hle (K + r)]
  obtain ⟨r, hr⟩ := ((hRlim.pow 2).eventually (gt_mem_nhds (by simpa using hη))).exists
  have hrel : ∀ j k, V j * (R (k + 1)).1 = if k < j then V j else 0 := fun j k => by
    split_ifs with h
    · have hle' : (R j).1 * (R (k + 1)).1 = (R j).1 := by
        induction j, Nat.succ_le_of_lt h using Nat.le_induction with
        | base => exact (R (k + 1)).2.2.isIdempotentElem.eq
        | succ j hj ih => rw [← hmono j, mul_assoc, ih hj]
      show v (R j) * (R (k + 1)).1 = v (R j)
      rw [← hvR (R j), mul_assoc, hle']
    · simpa [(R (k + 1)).2.2.isSelfAdjoint.star_eq] using
        congrArg star (hkill' j (k + 1) (Nat.lt_succ_of_le (not_lt.1 h)))
  refine ⟨r, fun k => V k, fun k => (R k).1, fun k => hv _,
    fun k => ⟨(R k).2.1, (R k).2.2, hvR _⟩, fun j k hjk => horth _ _ (Fin.val_ne_of_ne hjk),
    fun j k => ?_, ?_, ?_⟩
  · rw [← hRsucc]
    exact (hrel j k).trans (if_congr Fin.lt_def.symm rfl rfl)
  · rw [Fin.sum_univ_eq_sum_range (fun k => μ (V k)) r, hsum, tr_re_isStarProjection (R r).2.2,
      norm_toL2]
    simp only [hzero, sub_zero] at hr
    linarith
  · exact (Fin.sum_univ_eq_sum_range (fun k => μ (V k)) r).trans_le (hle r)

omit [FiniteVonNeumannAlgebra M] in
/-- Packing the range of `v` by `w`: `w v v⋆ = w`. -/
theorem mul_eq_self_of_packing {w p : M} (hp : IsSelfAdjoint p)
    (hw : IsStarProjection (star w * w)) (h : p * (star w * w) = star w * w) : w * p = w := by
  have hwq : w * (star w * w) = w := by
    simpa [mul_assoc] using congrArg star
      (mul_star_mul_self_of_isStarProjection (v := star w) (by rwa [star_star]))
  have h' : star w * w * p = star w * w := by
    simpa [mul_assoc, hp.star_eq] using congrArg star h
  calc w * p = w * (star w * w) * p := by rw [hwq]
    _ = w := by rw [mul_assoc, h', hwq]

/-- Partial isometries with orthogonal supports, composed with packings of their ranges, add up to
a partial isometry whose range has the trace of the packed ranges. -/
theorem isStarProjection_gluing {r : ℕ} {V w : Fin r → M}
    (hV : ∀ j k, j ≠ k → V j * star (V k) = 0)
    (hw : ∀ k, IsStarProjection (star (w k) * w k) ∧
      V k * star (V k) * (star (w k) * w k) = star (w k) * w k)
    (hw' : ∀ j k, j ≠ k → star (w j) * w k = 0) :
    IsStarProjection ((∑ k, w k * V k) * star (∑ k, w k * V k)) ∧
      tr ((∑ k, w k * V k) * star (∑ k, w k * V k)) = ∑ k, tr (star (w k) * w k) := by
  classical
  have hterm : ∀ j k, w j * V j * star (w k * V k) = if j = k then w k * star (w k) else 0 :=
    fun j k => by
      rw [star_mul, mul_assoc, ← mul_assoc (V j)]
      split_ifs with h
      · subst h
        rw [← mul_assoc,
          mul_eq_self_of_packing (IsSelfAdjoint.mul_star_self _) (hw j).1 (hw j).2]
      · rw [hV j k h, zero_mul, mul_zero]
  have hWW : (∑ k, w k * V k) * star (∑ k, w k * V k) = ∑ k, w k * star (w k) := by
    simp_rw [star_sum, Finset.mul_sum, Finset.sum_mul, hterm, Finset.sum_ite_eq',
      Finset.mem_univ, if_true]
  have hwq : ∀ k, w k * (star (w k) * w k) = w k := fun k =>
    mul_eq_self_of_packing (IsSelfAdjoint.star_mul_self _) (hw k).1 (hw k).1.isIdempotentElem.eq
  rw [hWW]
  refine ⟨⟨?_, isSelfAdjoint_sum _ fun k _ => IsSelfAdjoint.mul_star_self (w k)⟩, ?_⟩
  · show (∑ k, w k * star (w k)) * (∑ k, w k * star (w k)) = ∑ k, w k * star (w k)
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Finset.mul_sum, Finset.sum_eq_single j (fun k _ hk => ?_) (by simp)]
    · rw [show w j * star (w j) * (w j * star (w j)) =
        w j * (star (w j) * w j) * star (w j) by noncomm_ring, hwq]
    · rw [show w j * star (w j) * (w k * star (w k)) =
        w j * (star (w j) * w k) * star (w k) by noncomm_ring, hw' j k (Ne.symm hk), mul_zero,
        zero_mul]
  · rw [map_sum]
    exact Finset.sum_congr rfl fun k _ => tr_mul_comm _ _

/-- Pieces with orthogonal supports and packed ranges add up to a partial isometry that carries
the finite set almost into a relative commutant; `Q k` is what the first pieces, up to the `k`-th,
leave. -/
theorem twoNorm_conj_le {r : ℕ} {V Q w a : Fin r → M} {x : M} {δ : ℝ} (hδ : 0 ≤ δ)
    (hV : ∀ j k, j ≠ k → V j * star (V k) = 0)
    (hP : ∀ k, IsStarProjection (V k * star (V k)))
    (hQ : ∀ k, star (Q k) = Q k) (hVQ : ∀ j k, V j * Q k = if k < j then V j else 0)
    (hsum : ∑ k, (tr (V k * star (V k))).re ≤ 1)
    (hw : ∀ k, IsStarProjection (star (w k) * w k) ∧
      V k * star (V k) * (star (w k) * w k) = star (w k) * w k)
    (hw' : ∀ j k, j ≠ k → star (w j) * w k = 0)
    (hx : ∀ k, twoNorm (Q k * x * (star (V k) * V k)) ^ 2 ≤ δ * (tr (V k * star (V k))).re ∧
      twoNorm (star (V k) * V k * x * Q k) ^ 2 ≤ δ * (tr (V k * star (V k))).re ∧
      twoNorm (V k * x * star (V k) - a k) ^ 2 ≤ δ * (tr (V k * star (V k))).re) :
    twoNorm ((∑ k, w k * V k) * x * star (∑ k, w k * V k) - ∑ k, w k * a k * star (w k)) ≤
      3 * Real.sqrt δ := by
  classical
  set u : Fin r → M := fun k => w k * V k with hu
  set W := ∑ k, w k * V k with hW
  have hproj := (isStarProjection_gluing hV hw hw').1
  have hnw : ∀ k, ‖w k‖ ≤ 1 := fun k => norm_le_one_of_isStarProjection_star_mul_self (hw k).1
  have hnV : ∀ k, ‖V k‖ ≤ 1 := fun k =>
    norm_le_one_of_isStarProjection_star_mul_self (isStarProjection_star_mul_self (hP k))
  have hnW : ‖W‖ ≤ 1 :=
    norm_le_one_of_isStarProjection_star_mul_self (isStarProjection_star_mul_self hproj)
  have hnu : ∀ k, ‖star (u k)‖ ≤ 1 := fun k => by
    rw [norm_star]
    exact (norm_mul_le _ _).trans (mul_le_one₀ (hnw k) (norm_nonneg _) (hnV k))
  -- the off-diagonal terms
  have huE : ∀ k, u k * (star (V k) * V k) = u k := fun k => by
    rw [hu, mul_assoc, ← mul_assoc (V k), mul_star_mul_self_of_isStarProjection (hP k)]
  have hEu : ∀ k, star (V k) * V k * star (u k) = star (u k) := fun k => by
    simpa [mul_assoc] using congrArg star (huE k)
  have hWQ : ∀ k, W * Q k = ∑ j with k < j, u j := fun k => by
    rw [hW, Finset.sum_mul, Finset.sum_filter]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [hu, mul_assoc, hVQ]
    split_ifs <;> simp
  have hQW : ∀ k, Q k * star W = ∑ j with k < j, star (u j) := fun k => by
    rw [← star_sum, ← hWQ, star_mul, hQ]
  have hsplit : W * x * star W = ∑ k, (u k * x * star (u k) +
      (W * (Q k * x * (star (V k) * V k)) * star (u k) +
        u k * (star (V k) * V k * x * Q k) * star W)) := by
    have hA : ∀ k, W * (Q k * x * (star (V k) * V k)) * star (u k) =
        ∑ j with k < j, u j * x * star (u k) := fun k => by
      rw [show W * (Q k * x * (star (V k) * V k)) * star (u k) =
          W * Q k * x * (star (V k) * V k * star (u k)) by noncomm_ring, hEu, hWQ,
        Finset.sum_mul, Finset.sum_mul]
    have hB : ∀ k, u k * (star (V k) * V k * x * Q k) * star W =
        ∑ j with k < j, u k * x * star (u j) := fun k => by
      rw [show u k * (star (V k) * V k * x * Q k) * star W =
          u k * (star (V k) * V k) * x * (Q k * star W) by noncomm_ring, huE, hQW, Finset.mul_sum]
    have hall : W * x * star W = ∑ k, ∑ j, u j * x * star (u k) := by
      conv_lhs => rw [hW, star_sum, Finset.mul_sum]
      simp_rw [Finset.sum_mul]
      rfl
    rw [hall, Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_congr rfl fun k _ => hA k,
      Finset.sum_congr rfl fun k _ => hB k,
      Finset.sum_comm' (t' := Finset.univ) (s' := fun j => {k | k < j}) (by simp)
        (f := fun k j => u k * x * star (u j)), ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [← Finset.sum_erase_add Finset.univ _ (Finset.mem_univ k), add_comm,
      ← Finset.sum_filter_add_sum_filter_not (Finset.univ.erase k) (fun j => k < j)]
    congr 1
    congr 1
    · exact Finset.sum_congr (Finset.ext fun j => by simp; omega) fun _ _ => rfl
    · exact Finset.sum_congr (Finset.ext fun j => by simp; omega) fun _ _ => rfl
  have hb : ∀ (z : Fin r → M), (∀ j k, j ≠ k → z j * star (z k) = 0) →
      (∀ k, ‖toL2 (z k)‖ ^ 2 ≤ δ * (tr (V k * star (V k))).re) →
        ‖toL2 (∑ k, z k)‖ ≤ Real.sqrt δ := fun z hz hzb => by
    refine Real.le_sqrt_of_sq_le ?_
    rw [norm_toL2_sum_sq _ z fun j _ k _ h => hz j k h]
    refine (Finset.sum_le_sum fun k _ => hzb k).trans ?_
    rw [← Finset.mul_sum]
    exact mul_le_of_le_one_right hδ hsum
  have huu' : ∀ j k, j ≠ k → star (u j) * u k = 0 := fun j k h => by
    rw [hu, star_mul, mul_assoc, ← mul_assoc (star (w j)), hw' j k h, zero_mul, mul_zero]
  have h1 : ‖toL2 (∑ k, W * (Q k * x * (star (V k) * V k)) * star (u k))‖ ≤ Real.sqrt δ := by
    refine hb _ (fun j k h => ?_) fun k => ?_
    · rw [star_mul (W * _) (star (u k)), star_star,
        show W * (Q j * x * (star (V j) * V j)) * star (u j) *
            (u k * star (W * (Q k * x * (star (V k) * V k)))) =
          W * (Q j * x * (star (V j) * V j)) * (star (u j) * u k) *
            star (W * (Q k * x * (star (V k) * V k))) by noncomm_ring,
        huu' j k h, mul_zero, zero_mul]
    · refine le_trans ?_ (hx k).1
      rw [← norm_toL2]
      gcongr
      exact norm_toL2_mul_mul_le hnW (hnu k) _
  have h1' : ‖toL2 (∑ k, u k * (star (V k) * V k * x * Q k) * star W)‖ ≤ Real.sqrt δ := by
    have he : star (∑ k, u k * (star (V k) * V k * x * Q k) * star W) =
        ∑ k, W * star (star (V k) * V k * x * Q k) * star (u k) := by
      rw [star_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      simp only [star_mul, star_star, mul_assoc]
    rw [← norm_toL2_star, he]
    refine hb _ (fun j k h => ?_) fun k => ?_
    · rw [star_mul (W * _) (star (u k)), star_star,
        show W * star (star (V j) * V j * x * Q j) * star (u j) *
            (u k * star (W * star (star (V k) * V k * x * Q k))) =
          W * star (star (V j) * V j * x * Q j) * (star (u j) * u k) *
            star (W * star (star (V k) * V k * x * Q k)) by noncomm_ring,
        huu' j k h, mul_zero, zero_mul]
    · refine le_trans ?_ (hx k).2.1
      rw [← norm_toL2, ← norm_toL2_star (star (V k) * V k * x * Q k)]
      gcongr
      exact norm_toL2_mul_mul_le hnW (hnu k) _
  have h2 : ‖toL2 (∑ k, w k * (V k * x * star (V k) - a k) * star (w k))‖ ≤ Real.sqrt δ := by
    refine hb _ (fun j k h => ?_) fun k => ?_
    · rw [star_mul, star_mul, star_star,
        show w j * (V j * x * star (V j) - a j) * star (w j) *
            (w k * (star (V k * x * star (V k) - a k) * star (w k))) =
          w j * (V j * x * star (V j) - a j) * (star (w j) * w k) *
            (star (V k * x * star (V k) - a k) * star (w k)) by noncomm_ring,
        hw' j k h, mul_zero, zero_mul]
    · refine le_trans ?_ (hx k).2.2
      rw [← norm_toL2]
      gcongr
      exact norm_toL2_mul_mul_le (hnw k) ((norm_star _).trans_le (hnw k)) _
  have heq : W * x * star W - ∑ k, w k * a k * star (w k) =
      ((∑ k, W * (Q k * x * (star (V k) * V k)) * star (u k)) +
        ∑ k, u k * (star (V k) * V k * x * Q k) * star W) +
          ∑ k, w k * (V k * x * star (V k) - a k) * star (w k) := by
    rw [hsplit, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ => ?_
    simp only [hu, star_mul, mul_sub, sub_mul, mul_assoc]
    abel
  rw [← norm_toL2, heq, map_add, map_add]
  have h12 := (norm_add_le
    (toL2 (∑ k, W * (Q k * x * (star (V k) * V k)) * star (u k)))
    (toL2 (∑ k, u k * (star (V k) * V k * x * Q k) * star W))).trans (add_le_add h1 h1')
  exact (norm_add_le _ _).trans (by linarith)

/-- The corners of `R x R` off a subprojection `v⋆ v` are bounded by its commutator. -/
theorem twoNorm_corner_le {v R : M} (hvR : v * R = v)
    (hv : IsStarProjection (star v * v)) (hRv : R * star v = star v) (x : M) :
    twoNorm ((R - star v * v) * x * (star v * v)) ≤
        twoNorm (R * x * R * (star v * v) - star v * v * (R * x * R)) ∧
      twoNorm (star v * v * x * (R - star v * v)) ≤
        twoNorm (R * x * R * (star v * v) - star v * v * (R * x * R)) := by
  set q := star v * v with hqdef
  have hq2 := hv.isIdempotentElem.eq
  have hqR : q * R = q := by rw [hqdef, mul_assoc, hvR]
  have hRq : R * q = q := by rw [hqdef, ← mul_assoc, hRv]
  have h1 : (R - q) * x * q = (1 - q) * (R * x * R * q - q * (R * x * R)) * q := by
    have : (1 - q) * (R * x * R * q - q * (R * x * R)) * q =
        R * x * (R * q) * q - q * R * x * (R * q) * q
          - (q * (R * x * R) * q - q * q * (R * x * R) * q) := by noncomm_ring
    rw [this, hRq, hqR, hq2, mul_assoc (R * x), mul_assoc (q * x), hq2]
    noncomm_ring
  have h2 : q * x * (R - q) = -(q * (R * x * R * q - q * (R * x * R)) * (1 - q)) := by
    have : -(q * (R * x * R * q - q * (R * x * R)) * (1 - q)) =
        q * q * R * x * R - q * q * R * x * (R * q)
          - (q * R * x * (R * q) - q * R * x * (R * q) * q) := by noncomm_ring
    rw [this, hRq, hq2, hqR, mul_assoc (q * x), hq2]
    noncomm_ring
  have hn1 : ‖1 - q‖ ≤ 1 := hv.one_sub.norm_le
  rw [← norm_toL2, ← norm_toL2, ← norm_toL2, h1, h2, map_neg, norm_neg]
  exact ⟨norm_toL2_mul_mul_le hn1 hv.norm_le _, norm_toL2_mul_mul_le hv.norm_le hn1 _⟩

variable [IIOneFactor M]

theorem relComm_le_relComm {S : ℕ → Subfactor M} (hS : ∀ j, (S (j + 1) : Set M) ⊆ S j)
    {i i' n n' : ℕ} (hi : i' ≤ i) (hn : n ≤ n') : relComm S i n ≤ relComm S i' n' := by
  have hanti : Antitone fun j => (S j : Set M) := antitone_nat_of_succ_le hS
  intro x hx
  rw [mem_relComm_iff] at hx ⊢
  exact ⟨hanti hi hx.1, fun y hy => hx.2 y (hanti hn hy)⟩

open scoped Classical in
/-- A piece for the compressions to `R'`, with a smaller error, is one for the compressions to
every projection above `R'` that is close enough to it. -/
theorem exists_radius_isPiece {S : ℕ → Subfactor M} {i n : ℕ} {F : Finset M} {δ : ℝ} {v R' : M}
    (hvS : v ∈ S (i + 1)) (hn : i + 1 ≤ n) (hvP : v * star v ∈ relComm S (i + 1) n)
    (hvproj : IsStarProjection (v * star v)) (hR' : IsStarProjection R') (hvR : v * R' = v)
    (hv0 : v ≠ 0) (hδ : 0 < δ)
    (hF : ∀ y ∈ F.image fun x => R' * x * R',
      twoNorm (y * (star v * v) - star v * v * y) ^ 2 ≤ δ / 8 * (tr (v * star v)).re ∧
        ∃ a ∈ relComm S i n, twoNorm (v * y * star v - a) ^ 2 ≤ δ / 8 * (tr (v * star v)).re) :
    ∃ ρ > (0 : ℝ), ∀ R ∈ (S (i + 1)).toStarSubalgebra, IsStarProjection R → R' * R = R' →
      twoNorm (R - R') < ρ → IsPiece S i (F.image fun x => R * x * R) δ v := by
  set τ := (tr (v * star v)).re with hτdef
  have hτ : 0 < τ := by
    rw [hτdef, show v * star v = star (star v) * star v by rw [star_star]]
    exact (Complex.pos_iff.1 (tr_star_mul_self_pos _ (star_ne_zero.2 hv0))).1
  set B := ∑ x ∈ F, ‖x‖ + 1 with hB
  have hB0 : 0 < B := add_pos_of_nonneg_of_pos (Finset.sum_nonneg fun _ _ => norm_nonneg _) one_pos
  refine ⟨Real.sqrt (δ * τ / 4) / (4 * B), by positivity, fun R _ hR hR'R hdist => ?_⟩
  refine ⟨hvS, n, hn, hvP, hvproj, Finset.forall_mem_image.2 fun x hx => ?_⟩
  obtain ⟨hc, a, ha, hva⟩ := hF _ (Finset.mem_image_of_mem _ hx)
  rw [← hτdef]
  have hδτ : 0 < δ * τ := mul_pos hδ hτ
  have hvR2 : v * R = v := by rw [← hvR, mul_assoc, hR'R]
  have hRv : R * star v = star v := by
    simpa [hR.isSelfAdjoint.star_eq] using congrArg star hvR2
  have hR'v : R' * star v = star v := by
    simpa [hR'.isSelfAdjoint.star_eq] using congrArg star hvR
  refine ⟨?_, a, ha, ?_⟩
  · set q := star v * v with hqdef
    have hq : ‖q‖ ≤ 1 := (isStarProjection_star_mul_self hvproj).norm_le
    have hxB : ‖x‖ ≤ B := (Finset.single_le_sum (fun y _ => norm_nonneg y) hx).trans
      (le_add_of_nonneg_right zero_le_one)
    rw [← norm_toL2] at hc hdist ⊢
    set d := R * x * R - R' * x * R' with hd
    have hdn : ‖toL2 d‖ ≤ 2 * B * ‖toL2 (R - R')‖ := by
      rw [hd, show R * x * R - R' * x * R' = (R - R') * (x * R) + R' * x * (R - R') by noncomm_ring,
        map_add]
      refine (norm_add_le _ _).trans ?_
      have e1 : ‖x * R‖ ≤ B * 1 :=
        (norm_mul_le _ _).trans (mul_le_mul hxB hR.norm_le (norm_nonneg _) hB0.le)
      have e2 : ‖R' * x‖ ≤ 1 * B :=
        (norm_mul_le _ _).trans (mul_le_mul hR'.norm_le hxB (norm_nonneg _) zero_le_one)
      calc ‖toL2 ((R - R') * (x * R))‖ + ‖toL2 (R' * x * (R - R'))‖
          ≤ ‖toL2 (R - R')‖ * ‖x * R‖ + ‖R' * x‖ * ‖toL2 (R - R')‖ :=
            add_le_add (norm_toL2_mul_le' _ _) (norm_toL2_mul_le _ _)
        _ ≤ ‖toL2 (R - R')‖ * (B * 1) + (1 * B) * ‖toL2 (R - R')‖ := by gcongr
        _ = 2 * B * ‖toL2 (R - R')‖ := by ring
    have hcd : ‖toL2 (d * q - q * d)‖ ≤ 2 * ‖toL2 d‖ := by
      rw [map_sub]
      refine (norm_sub_le _ _).trans ?_
      nlinarith [norm_toL2_mul_le' d q, norm_toL2_mul_le q d, norm_nonneg (toL2 d)]
    have hsum : ‖toL2 (R * x * R * q - q * (R * x * R))‖ ≤
        ‖toL2 (R' * x * R' * q - q * (R' * x * R'))‖ + Real.sqrt (δ * τ / 4) := by
      rw [show R * x * R * q - q * (R * x * R) =
        R' * x * R' * q - q * (R' * x * R') + (d * q - q * d) by rw [hd]; noncomm_ring, map_add]
      refine (norm_add_le _ _).trans (add_le_add le_rfl (hcd.trans ?_))
      rw [lt_div_iff₀ (by positivity)] at hdist
      nlinarith
    have h1 : ‖toL2 (R' * x * R' * q - q * (R' * x * R'))‖ ≤ Real.sqrt (δ * τ / 4) :=
      Real.le_sqrt_of_sq_le (hc.trans (by linarith))
    refine (pow_le_pow_left₀ (norm_nonneg _) (hsum.trans (add_le_add h1 le_rfl)) 2).trans ?_
    nlinarith [Real.sq_sqrt (show 0 ≤ δ * τ / 4 by positivity)]
  · rw [show v * (R * x * R) * star v = v * R * x * (R * star v) by noncomm_ring, hvR2, hRv]
    rw [show v * (R' * x * R') * star v = v * R' * x * (R' * star v) by noncomm_ring, hvR,
      hR'v] at hva
    linarith [mul_pos hδ hτ]

end Canon.Subfactor.PopaClassification

end
