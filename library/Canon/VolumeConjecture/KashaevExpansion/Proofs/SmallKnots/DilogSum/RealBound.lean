import Canon.Other.Proofs.Lemmas.KnotPolynomial.VolumeConjecture.PochhammerModulus
import Canon.VolumeConjecture.KashaevExpansion.Proofs.SmallKnots.DilogSum.Exponent

/-!
# Bounds of the potential of a q-Pochhammer sum from real points

On real arguments the real part of the potential is a combination of Lobachevsky's function, which
also bounds the summands.  Along an imaginary direction its slope at a real point is affine and
its second derivative is a curvature form; along a real direction the second derivative is minus
the same form.  So one form bounds the potential on imaginary segments and gives its maximum on
the plane through a critical point.

## Main definitions

* `DilogData.realValue`, `DilogData.slope`, `DilogData.form`.

## Main results

* `DilogData.norm_summand_le`: the bound of the summands.
* `DilogData.re_potential_le_of_form`: the maximum on the plane through a critical point.
-/

noncomputable section

open Complex Finset Canon Canon.QuantumDilog Filter Topology
open Canon.FiveTwo (strip logTerm logTermDeriv curvature hasDerivAt_dilog hasDerivAt_logTerm
  re_logTermDeriv logTerm_real re_dilog_real le_add_of_deriv2_le)

namespace VolumeConjecture.Expansion

variable {n : ℕ} {N : ℕ}

namespace DilogTerm

variable (T : DilogTerm n)

/-- The argument of the dilogarithm at a real point. -/
def realArg (x : Fin n → ℝ) : ℝ := ∑ i, (T.coeff i : ℝ) * x i + T.atN

/-- The change of the argument along a real direction. -/
def dir (v : Fin n → ℝ) : ℝ := ∑ i, (T.coeff i : ℝ) * v i

theorem arg_complexPoint (x v : Fin n → ℝ) :
    T.arg (complexPoint x v) = T.realArg x + T.dir v * I := by
  simp only [arg, realArg, dir, complexPoint_apply, ofReal_add, ofReal_sum, ofReal_mul,
    ofReal_intCast, mul_add, sum_add_distrib, Finset.sum_mul, mul_assoc]
  ring

@[fun_prop]
theorem continuous_realArg : Continuous T.realArg := by
  unfold realArg
  fun_prop

theorem dir_smul (s : ℝ) (v : Fin n → ℝ) : T.dir (s • v) = s * T.dir v := by
  simp only [dir, Pi.smul_apply, smul_eq_mul, mul_sum, mul_left_comm]

end DilogTerm

namespace DilogData

variable (D : DilogData n)

/-- The real part of the potential at a real point. -/
def realValue (x : Fin n → ℝ) : ℝ :=
  -∑ j, ((D.term j).sign : ℝ) * (lobachevsky (Real.pi * (D.term j).realArg x) / Real.pi)

/-- The slope of the real part of the potential at a real point in the imaginary direction `v`. -/
def slope (x v : Fin n → ℝ) : ℝ :=
  -∑ j, ((D.term j).sign : ℝ) * (Real.pi * ((D.term j).realArg x - 1 / 2) * (D.term j).dir v) -
    2 * Real.pi * (∑ i, ∑ j, (D.quad i j : ℝ) * (x i * v j + v i * x j) +
      ∑ i, (D.linN i : ℝ) * v i)

/-- The curvature form at the point `x + i y`. -/
def form (x y h : Fin n → ℝ) : ℝ :=
  -∑ j, ((D.term j).sign : ℝ) *
    (curvature ((D.term j).realArg x) ((D.term j).dir y) * (D.term j).dir h ^ 2)

/-- The derivative of the potential at `z` along `q`. -/
def lineDeriv (z q : Fin n → ℂ) : ℂ :=
  ∑ j, ((D.term j).sign : ℂ) * (logTerm ((D.term j).arg z) * ∑ i, ((D.term j).coeff i : ℂ) * q i) +
    2 * Real.pi * I * (∑ i, ∑ j, (D.quad i j : ℂ) * (z i * q j + q i * z j) +
      ∑ i, (D.linN i : ℂ) * q i)

/-- The second derivative of the potential at `z` along `q`. -/
def lineDeriv2 (z q : Fin n → ℂ) : ℂ :=
  ∑ j, ((D.term j).sign : ℂ) *
      (logTermDeriv ((D.term j).arg z) * (∑ i, ((D.term j).coeff i : ℂ) * q i) ^ 2) +
    2 * Real.pi * I * (2 * ∑ i, ∑ j, (D.quad i j : ℂ) * (q i * q j))

theorem hasDerivAt_arg_line (j : Fin D.numTerms) (z q : Fin n → ℂ) (t : ℂ) :
    HasDerivAt (fun s : ℂ => (D.term j).arg (z + s • q))
      (∑ i, ((D.term j).coeff i : ℂ) * q i) t := by
  simp only [DilogTerm.arg, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  exact (HasDerivAt.fun_sum fun i _ =>
    (((hasDerivAt_id t).mul_const (q i)).const_add (z i)).const_mul _).add_const _ |>.congr_deriv
      (by simp)

/-- The derivative of the potential along a complex line. -/
theorem hasDerivAt_potential_line {z q : Fin n → ℂ} {t : ℂ} (h : z + t • q ∈ D.domain) :
    HasDerivAt (fun s : ℂ => D.potential (z + s • q)) (D.lineDeriv (z + t • q) q) t := by
  have h1 := HasDerivAt.fun_sum (u := univ) fun j (_ : j ∈ univ) =>
    (((hasDerivAt_dilog (h j).1 (h j).2).comp t (D.hasDerivAt_arg_line j z q t)).sub_const
      (dilog (1 / 2))).const_mul ((D.term j).sign : ℂ)
  have hx : ∀ i, HasDerivAt (fun s : ℂ => (z + s • q) i) (q i) t := fun i => by
    simpa using ((hasDerivAt_id t).mul_const (q i)).const_add (z i)
  have h2 := ((HasDerivAt.fun_sum (u := univ) fun i (_ : i ∈ univ) =>
      HasDerivAt.fun_sum (u := univ) fun j (_ : j ∈ univ) =>
        ((hx i).const_mul (D.quad i j : ℂ)).mul (hx j)).add
      (HasDerivAt.fun_sum (u := univ) fun i (_ : i ∈ univ) =>
        (hx i).const_mul (D.linN i : ℂ))).const_mul (2 * Real.pi * I)
  refine (h1.neg.add h2).congr_deriv ?_
  simp only [lineDeriv, neg_mul, mul_neg, sum_neg_distrib, neg_neg]
  congr 3
  exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by ring

/-- The derivative of the slope along a complex line. -/
theorem hasDerivAt_lineDeriv {z q : Fin n → ℂ} {t : ℂ} (h : z + t • q ∈ D.domain) :
    HasDerivAt (fun s : ℂ => D.lineDeriv (z + s • q) q) (D.lineDeriv2 (z + t • q) q) t := by
  have h1 := HasDerivAt.fun_sum (u := univ) fun j (_ : j ∈ univ) =>
    ((((hasDerivAt_logTerm (h j).1 (h j).2).comp t (D.hasDerivAt_arg_line j z q t))).mul_const
      (∑ i, ((D.term j).coeff i : ℂ) * q i)).const_mul ((D.term j).sign : ℂ)
  have hx : ∀ i, HasDerivAt (fun s : ℂ => (z + s • q) i) (q i) t := fun i => by
    simpa using ((hasDerivAt_id t).mul_const (q i)).const_add (z i)
  have h2 := ((HasDerivAt.fun_sum (u := univ) fun i (_ : i ∈ univ) =>
      HasDerivAt.fun_sum (u := univ) fun j (_ : j ∈ univ) =>
        (((hx i).mul_const (q j)).add ((hx j).const_mul (q i))).const_mul
          (D.quad i j : ℂ)).add_const (∑ i, (D.linN i : ℂ) * q i)).const_mul (2 * Real.pi * I)
  refine (h1.add h2).congr_deriv ?_
  simp only [lineDeriv2]
  refine congrArg₂ (· + ·) (sum_congr rfl fun j _ => by ring) (congrArg _ ?_)
  rw [mul_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [mul_sum]
  exact sum_congr rfl fun j _ => by ring

/-- The real part along a line in a real parameter, with its two derivatives. -/
theorem hasDerivAt_re_line {z q : Fin n → ℂ} {s : ℝ} (h : z + (s : ℂ) • q ∈ D.domain) :
    HasDerivAt (fun s : ℝ => (D.potential (z + (s : ℂ) • q)).re)
        (D.lineDeriv (z + (s : ℂ) • q) q).re s ∧
      HasDerivAt (fun s : ℝ => (D.lineDeriv (z + (s : ℂ) • q) q).re)
        (D.lineDeriv2 (z + (s : ℂ) • q) q).re s :=
  ⟨(D.hasDerivAt_potential_line h).real_of_complex, (D.hasDerivAt_lineDeriv h).real_of_complex⟩

/-- A point over a real point with all arguments in the unit interval is in the domain. -/
theorem complexPoint_mem_domain {x : Fin n → ℝ}
    (hx : ∀ j, (D.term j).realArg x ∈ Set.Ioo (0 : ℝ) 1) (y : Fin n → ℝ) :
    complexPoint x y ∈ D.domain := fun j => by
  rw [DilogTerm.arg_complexPoint]
  simpa [strip] using hx j

variable {x v h : Fin n → ℝ}

/-- The second derivative in an imaginary direction is the form. -/
theorem re_lineDeriv2_imag (hx : ∀ j, (D.term j).realArg x ∈ Set.Ioo (0 : ℝ) 1)
    (y : Fin n → ℝ) :
    (D.lineDeriv2 (complexPoint x y) (complexPoint 0 h)).re = D.form x y h := by
  have e : ∀ j, ∑ i, ((D.term j).coeff i : ℂ) * complexPoint 0 h i = (D.term j).dir h * I :=
    fun j => by simp [DilogTerm.dir, Finset.sum_mul, mul_assoc]
  have hr : ∀ j, (logTermDeriv ((D.term j).arg (complexPoint x y))).re =
      curvature ((D.term j).realArg x) ((D.term j).dir y) := fun j => by
    rw [re_logTermDeriv (D.complexPoint_mem_domain hx y j).1 (D.complexPoint_mem_domain hx y j).2,
      DilogTerm.arg_complexPoint]
    simp
  simp only [lineDeriv2, form, e]
  simp only [complexPoint_apply, Pi.zero_apply, ofReal_zero, zero_add, add_re, re_sum, mul_pow,
    I_sq]
  simp [hr, ← ofReal_pow]

/-- The second derivative in a real direction is minus the form. -/
theorem re_lineDeriv2_real (hx : ∀ j, (D.term j).realArg x ∈ Set.Ioo (0 : ℝ) 1)
    (y : Fin n → ℝ) :
    (D.lineDeriv2 (complexPoint x y) (complexPoint h 0)).re = -D.form x y h := by
  have e : ∀ j, ∑ i, ((D.term j).coeff i : ℂ) * complexPoint h 0 i = (D.term j).dir h :=
    fun j => by simp [DilogTerm.dir]
  have hr : ∀ j, (logTermDeriv ((D.term j).arg (complexPoint x y))).re =
      curvature ((D.term j).realArg x) ((D.term j).dir y) := fun j => by
    rw [re_logTermDeriv (D.complexPoint_mem_domain hx y j).1 (D.complexPoint_mem_domain hx y j).2,
      DilogTerm.arg_complexPoint]
    simp
  simp only [lineDeriv2, form, e]
  simp only [complexPoint_apply, Pi.zero_apply, ofReal_zero, zero_mul, add_zero, add_re, re_sum,
    neg_neg]
  simp [hr, ← ofReal_pow]

/-- The real part of the potential at a real point. -/
theorem re_potential_real (hx : ∀ j, (D.term j).realArg x ∈ Set.Ioo (0 : ℝ) 1) :
    (D.potential (complexPoint x 0)).re = D.realValue x := by
  have h : ∀ j, (dilog ((D.term j).arg (complexPoint x 0))).re - (dilog (1 / 2)).re =
      lobachevsky (Real.pi * (D.term j).realArg x) / Real.pi := fun j => by
    rw [DilogTerm.arg_complexPoint]
    simpa [DilogTerm.dir] using re_dilog_real (hx j).1 (hx j).2
  have hp : (2 * Real.pi * I * (∑ i, ∑ j, (D.quad i j : ℂ) * complexPoint x 0 i *
      complexPoint x 0 j + ∑ i, (D.linN i : ℂ) * complexPoint x 0 i)).re = 0 := by simp
  simp only [potential, realValue, add_re, neg_re, re_sum, mul_re (_ : ℂ) (_ - _), sub_re,
    intCast_re, intCast_im, zero_mul, sub_zero, h, hp, add_zero]

/-- The first derivative at a real point in an imaginary direction is the slope. -/
theorem re_lineDeriv_real (hx : ∀ j, (D.term j).realArg x ∈ Set.Ioo (0 : ℝ) 1) :
    (D.lineDeriv (complexPoint x 0) (complexPoint 0 v)).re = D.slope x v := by
  have e : ∀ j, ∑ i, ((D.term j).coeff i : ℂ) * complexPoint 0 v i = (D.term j).dir v * I :=
    fun j => by simp [DilogTerm.dir, Finset.sum_mul, mul_assoc]
  have ha : ∀ j, (D.term j).arg (complexPoint x 0) = ((D.term j).realArg x : ℂ) := fun j => by
    simp [DilogTerm.arg_complexPoint, DilogTerm.dir]
  simp only [lineDeriv, slope, e, ha, fun j => logTerm_real (hx j).1 (hx j).2]
  simp only [complexPoint_apply, Pi.zero_apply, ofReal_zero, zero_mul, add_zero, zero_add, add_re,
    re_sum]
  simp [mul_assoc, sub_eq_add_neg, mul_add]
  ring

/-- On the plane through a critical point the real part is maximal there, to second order, along
segments on which the form is positive. -/
theorem re_potential_le_of_form {x₀ : Fin n → ℝ} {c : ℝ}
    (hcrit : ∀ q, D.lineDeriv (complexPoint x₀ v) q = 0)
    (hseg : ∀ s ∈ Set.Icc (0 : ℝ) 1,
      ∀ j, (D.term j).realArg (x₀ + s • (x - x₀)) ∈ Set.Ioo (0 : ℝ) 1)
    (hform : ∀ s ∈ Set.Icc (0 : ℝ) 1, c ≤ D.form (x₀ + s • (x - x₀)) v (x - x₀)) :
    (D.potential (complexPoint x v)).re ≤ (D.potential (complexPoint x₀ v)).re - c / 2 := by
  have e : ∀ s : ℝ, complexPoint x₀ v + (s : ℂ) • complexPoint (x - x₀) 0 =
      complexPoint (x₀ + s • (x - x₀)) v := fun s => by
    funext i
    simp
    ring
  have hd := fun (s : ℝ) (hs : s ∈ Set.Icc (0 : ℝ) 1) =>
    D.hasDerivAt_re_line (z := complexPoint x₀ v) (q := complexPoint (x - x₀) 0)
      (s := s) (by rw [e]; exact D.complexPoint_mem_domain (hseg s hs) _)
  simp only [e] at hd
  have h := le_add_of_deriv2_le (K := -c) (fun s hs => (hd s hs).1) (fun s hs => (hd s hs).2)
    fun s hs => ?_
  · simp only [zero_smul, add_zero, hcrit, zero_re, one_smul, add_sub_cancel] at h
    linarith
  · rw [D.re_lineDeriv2_real (hseg s hs)]
    exact neg_le_neg (hform s hs)

/-- The real value is continuous. -/
theorem continuous_realValue : Continuous D.realValue :=
  (continuous_finsetSum _ fun j _ => ((continuous_lobachevsky.comp
    (continuous_const.mul (D.term j).continuous_realArg)).div_const _).const_mul _).neg

/-- The summands are bounded by the real value at the cell centres. -/
theorem norm_summand_le {ε : ℝ} (hε : 0 < ε) : ∀ᶠ N : ℕ in atTop, ∀ k ∈ D.indices N,
    ‖D.summand N k‖ ≤ Real.exp (N * (D.realValue (cellCenter N k) + ε)) := by
  set c : ℝ := ∑ j, |((D.term j).sign : ℝ)| with hc
  have hc0 : 0 ≤ c := sum_nonneg fun j _ => abs_nonneg _
  set e₁ := ε / (2 * (c + 1)) with he₁
  have he₁0 : 0 < e₁ := by positivity
  set Λ : ℝ → ℝ := fun t => lobachevsky (Real.pi * t) / Real.pi
  obtain ⟨δ, hδ, hunif⟩ := Metric.uniformContinuousOn_iff.1
    ((isCompact_Icc (a := (-1 : ℝ)) (b := 2)).uniformContinuousOn_of_continuous
      ((continuous_lobachevsky.comp (continuous_const.mul continuous_id)).div_const
        Real.pi).continuousOn (f := Λ)) e₁ he₁0
  have hlog : Tendsto (fun N : ℕ => (Real.log N + 4) / N) atTop (𝓝 0) := by
    have h1 := (Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp
      tendsto_natCast_atTop_atTop (α := ℕ)).add
        (tendsto_const_nhds (x := (4 : ℝ)).div_atTop (tendsto_natCast_atTop_atTop (R := ℝ)))
    simpa [Function.comp_def, add_div] using h1
  obtain ⟨B, hB⟩ : ∃ B : ℝ, ∀ j, |((D.term j).shift).re| ≤ B :=
    ⟨∑ j, |((D.term j).shift).re|, fun j =>
      single_le_sum (f := fun j => |((D.term j).shift).re|) (fun _ _ => abs_nonneg _) (mem_univ j)⟩
  filter_upwards [hlog.eventually_lt_const he₁0, eventually_ge_atTop 6,
    (tendsto_natCast_atTop_atTop (R := ℝ)).eventually_gt_atTop ((|B| + 1) / min δ 1)] with
      N hN hN6 hNB k hk
  have hN' : (0 : ℝ) < N := Nat.cast_pos.2 (by omega)
  have hsmall : (|B| + 1) / N < min δ 1 := by
    rw [div_lt_iff₀ (lt_min hδ one_pos)] at hNB
    rw [div_lt_iff₀ hN']
    linarith
  have hterm : ∀ j, ((D.term j).sign : ℝ) *
      Real.log ‖qPochhammer (root N) ((D.term j).index N k).toNat‖ ≤
        -(N * (((D.term j).sign : ℝ) *
          (lobachevsky (Real.pi * (D.term j).realArg (cellCenter N k)) / Real.pi))) +
          |((D.term j).sign : ℝ)| * (N * (2 * e₁)) := fun j => by
    obtain ⟨h0, h1⟩ := (mem_filter.1 hk).2 j
    obtain ⟨m, hm⟩ := Int.eq_ofNat_of_zero_le h0
    rw [hm] at h1
    have hmN : m < N := by omega
    have ha := abs_log_norm_qPochhammer_add_le (N := N) hN6 hmN
    have harg : (D.term j).realArg (cellCenter N k) + ((D.term j).shift).re / N =
        (2 * (m : ℝ) + 1) / (2 * N) := by
      have h := congrArg re ((D.term j).arg_cellCenter (by omega : 0 < N) k)
      rw [DilogTerm.arg_complexPoint, hm,
        show (2 * ((m : ℤ) : ℂ) + 1) / (2 * N) = (((2 * (m : ℝ) + 1) / (2 * N) : ℝ) : ℂ) by
          push_cast; ring] at h
      rw [ofReal_re] at h
      simpa [Complex.div_natCast_re] using h
    have hd : |(D.term j).realArg (cellCenter N k) - (m : ℝ) / N| < min δ 1 := by
      refine lt_of_le_of_lt ?_ hsmall
      have : (D.term j).realArg (cellCenter N k) - (m : ℝ) / N =
          (1 / 2 - ((D.term j).shift).re) / N := by
        rw [eq_sub_of_add_eq harg]; field_simp; ring
      rw [this, abs_div, abs_of_pos hN']
      refine div_le_div_of_nonneg_right ?_ hN'.le
      have h2 := hB j
      refine (abs_sub _ _).trans (le_trans (b := 1 / 2 + B) ?_ ?_)
      · rw [abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]; linarith
      · linarith [le_abs_self B]
    have hm01 : 0 ≤ (m : ℝ) / N ∧ (m : ℝ) / N ≤ 1 :=
      ⟨by positivity, (div_le_one hN').2 (Nat.cast_le.2 hmN.le)⟩
    have hd' := abs_lt.1 (hd.trans_le (min_le_right _ _))
    have hu := hunif _ ⟨by linarith, by linarith⟩ _ ⟨by linarith [hm01.1], by linarith [hm01.2]⟩
      (hd.trans_le (min_le_left _ _))
    rw [Real.dist_eq] at hu
    rw [hm, Int.toNat_natCast]
    have hlogN : (Real.log N + 4) ≤ N * e₁ := by
      rw [mul_comm]; exact ((div_lt_iff₀ hN').1 hN).le
    have key : |Real.log ‖qPochhammer (root N) m‖ +
        N * Λ ((D.term j).realArg (cellCenter N k))| ≤ N * (2 * e₁) := by
      have h2 : |(N : ℝ) * Λ ((D.term j).realArg (cellCenter N k)) - N * Λ ((m : ℝ) / N)| ≤
          N * e₁ := by
        rw [← mul_sub, abs_mul, abs_of_pos hN']
        exact mul_le_mul_of_nonneg_left hu.le hN'.le
      have h3 : |Real.log ‖qPochhammer (root N) m‖ + N * Λ ((m : ℝ) / N)| ≤ Real.log N + 4 := by
        simpa [Λ, root, mul_div_assoc] using ha
      rw [abs_le] at h2 h3 ⊢
      constructor <;> linarith
    have := mul_le_mul_of_nonneg_left key (abs_nonneg ((D.term j).sign : ℝ))
    rw [← abs_mul, mul_add] at this
    linarith [le_abs_self (((D.term j).sign : ℝ) * Real.log ‖qPochhammer (root N) m‖ +
      ((D.term j).sign : ℝ) * (N * Λ ((D.term j).realArg (cellCenter N k))))]
  have hne : ∀ j, (0 : ℝ) < ‖qPochhammer (root N) ((D.term j).index N k).toNat‖ := fun j => by
    obtain ⟨h0, h1⟩ := (mem_filter.1 hk).2 j
    refine norm_pos_iff.2 (prod_ne_zero_iff.2 fun r hr => sub_ne_zero.2
      ((isPrimitiveRoot_root (by omega : N ≠ 0)).pow_ne_one_of_pos_of_lt r.succ_ne_zero
        (by have := mem_range.1 hr; omega)).symm)
  have hphase : ‖exp (2 * Real.pi * I / N * D.phase N fun i => (k i : ℂ))‖ = 1 := by
    have : D.phase N (fun i => (k i : ℂ)) = ((D.phase N fun i => (k i : ℂ)).re : ℝ) :=
      (Complex.conj_eq_iff_re.1 (by simp [phase])).symm
    rw [this, show 2 * (Real.pi : ℂ) * I / N * ((D.phase N fun i => (k i : ℂ)).re : ℝ) =
      ((2 * Real.pi / N * (D.phase N fun i => (k i : ℂ)).re : ℝ) : ℂ) * I by push_cast; ring,
      norm_exp_ofReal_mul_I]
  rw [summand, norm_mul, hphase, mul_one, norm_prod]
  simp only [norm_zpow]
  rw [← Real.exp_log (prod_pos fun j _ => zpow_pos (hne j) _)]
  refine Real.exp_le_exp.2 ?_
  rw [Real.log_prod fun j _ => (zpow_pos (hne j) _).ne']
  simp only [Real.log_zpow]
  refine (sum_le_sum fun j _ => hterm j).trans ?_
  rw [sum_add_distrib, sum_neg_distrib, ← mul_sum, ← sum_mul, ← hc, realValue, mul_add]
  have hce : c * (2 * e₁) ≤ ε := by
    rw [he₁, show c * (2 * (ε / (2 * (c + 1)))) = ε * (c / (c + 1)) by field_simp]
    exact mul_le_of_le_one_right hε.le ((div_le_one (by linarith)).2 (by linarith))
  nlinarith [mul_le_mul_of_nonneg_left hce hN'.le]

end DilogData

end VolumeConjecture.Expansion

end
