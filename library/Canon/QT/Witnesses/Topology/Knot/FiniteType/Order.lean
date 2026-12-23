import Canon.Topology.Knot.FiniteType.Order


noncomputable section

open Set Function Real
open scoped ContDiff InnerProductSpace Manifold

local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)

namespace QT.Witnesses.Topology.Knot.FiniteType.Order

theorem hasDerivAt_vec {f g h : ℝ → ℝ} {f' g' h' t : ℝ} (hf : HasDerivAt f f' t)
    (hg : HasDerivAt g g' t) (hh : HasDerivAt h h' t) :
    HasDerivAt (fun t => !₂[f t, g t, h t]) !₂[f', g', h'] t := by
  have hd : HasDerivAt (fun t => ![f t, g t, h t]) ![f', g', h'] t :=
    hasDerivAt_pi.2 fun i => by fin_cases i; exacts [hf, hg, hh]
  exact (PiLp.continuousLinearEquiv 2 ℝ fun _ : Fin 3 => ℝ).symm.hasFDerivAt.comp_hasDerivAt t hd

theorem re_exp (t : ℝ) : (Circle.exp t : ℂ).re = cos t := by
  simp [Circle.coe_exp, Complex.exp_ofReal_mul_I_re]

theorem im_exp (t : ℝ) : (Circle.exp t : ℂ).im = sin t := by
  simp [Circle.coe_exp, Complex.exp_ofReal_mul_I_im]

theorem standardCircle_exp (t : ℝ) :
    ParametrizedKnot.standardCircle.toFun (Circle.exp t) = !₂[cos t, sin t, 0] := by
  simp only [ParametrizedKnot.standardCircle, re_exp, im_exp]

theorem standardCircle_hasDerivAt (t : ℝ) :
    HasDerivAt (fun t => ParametrizedKnot.standardCircle.toFun (Circle.exp t))
      !₂[-sin t, cos t, 0] t := by
  simp only [standardCircle_exp]
  exact hasDerivAt_vec (hasDerivAt_cos t) (hasDerivAt_sin t) (hasDerivAt_const t 0)

def frameField (c : ℝ) (z : Circle) : ℝ³ :=
  !₂[(c + (z : ℂ).re) * (z : ℂ).re, (c + (z : ℂ).re) * (z : ℂ).im, (z : ℂ).im]

theorem frameField_exp (c t : ℝ) :
    frameField c (Circle.exp t) = !₂[(c + cos t) * cos t, (c + cos t) * sin t, sin t] := by
  simp only [frameField, re_exp, im_exp]

theorem frameField_hasDerivAt (c t : ℝ) :
    HasDerivAt (fun t => frameField c (Circle.exp t))
      !₂[-sin t * cos t + (c + cos t) * -sin t, -sin t * sin t + (c + cos t) * cos t, cos t] t := by
  simp only [frameField_exp]
  have hc : HasDerivAt (fun t => c + cos t) (-sin t) t := by
    simpa using (hasDerivAt_cos t).const_add c
  exact hasDerivAt_vec (hc.mul (hasDerivAt_cos t)) (hc.mul (hasDerivAt_sin t)) (hasDerivAt_sin t)

theorem frameField_contDiff (c : ℝ) : ContDiff ℝ ∞ fun t => frameField c (Circle.exp t) := by
  simp only [frameField_exp]
  exact contDiff_euclidean.2 fun i => by
    fin_cases i <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] <;> fun_prop

theorem frameField_normal (c t : ℝ) :
    ⟪frameField c (Circle.exp t),
      deriv (fun t => ParametrizedKnot.standardCircle.toFun (Circle.exp t)) t⟫_ℝ = 0 := by
  rw [(standardCircle_hasDerivAt t).deriv, frameField_exp]
  simp only [PiLp.inner_apply, Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons, RCLike.inner_apply, conj_trivial]
  ring

theorem frameField_eq_zero_iff (c : ℝ) (z : Circle) :
    frameField c z = 0 ↔ (z : ℂ).im = 0 ∧ (c + (z : ℂ).re) * (z : ℂ).re = 0 := by
  constructor
  · intro h
    exact ⟨by simpa [frameField] using congrArg (· 2) h,
      by simpa [frameField] using congrArg (· 0) h⟩
  · rintro ⟨h1, h2⟩
    ext i; fin_cases i <;> simp [frameField, h1, h2]

theorem re_eq_one_or_of_im_eq_zero {z : Circle} (h : (z : ℂ).im = 0) :
    (z : ℂ).re = 1 ∨ (z : ℂ).re = -1 := by
  have hn := Circle.normSq_coe z
  rw [Complex.normSq_apply, h, mul_zero, add_zero] at hn
  have : ((z : ℂ).re - 1) * ((z : ℂ).re + 1) = 0 := by linear_combination hn
  rcases mul_eq_zero.1 this with h1 | h1
  · left; linarith
  · right; linarith

theorem frameField_ne_zero {c : ℝ} (h1 : c ≠ 1) (h2 : c ≠ -1) (z : Circle) :
    frameField c z ≠ 0 := by
  intro h
  obtain ⟨him, hre⟩ := (frameField_eq_zero_iff c z).1 h
  rcases re_eq_one_or_of_im_eq_zero him with h' | h' <;> rw [h'] at hre
  · exact h2 (by linarith)
  · exact h1 (by linarith)

theorem frameField_one_eq_zero_iff (z : Circle) : frameField 1 z = 0 ↔ z = Circle.exp π := by
  rw [frameField_eq_zero_iff]
  constructor
  · rintro ⟨him, hre⟩
    rcases re_eq_one_or_of_im_eq_zero him with h' | h'
    · rw [h'] at hre; norm_num at hre
    · apply Circle.ext; apply Complex.ext
      · rw [h', re_exp, cos_pi]
      · rw [him, im_exp, sin_pi]
  · rintro rfl
    rw [re_exp, im_exp, cos_pi, sin_pi]
    norm_num

theorem cos_sin_of_frameField_one {t : ℝ} (h : frameField 1 (Circle.exp t) = 0) :
    cos t = -1 ∧ sin t = 0 := by
  have h' := (frameField_one_eq_zero_iff _).1 h
  refine ⟨?_, ?_⟩
  · rw [← re_exp, h', re_exp, cos_pi]
  · rw [← im_exp, h', im_exp, sin_pi]

def framedCircle (c : ℝ) (h1 : c ≠ 1) (h2 : c ≠ -1) : FramedKnot where
  toParametrizedKnot := ParametrizedKnot.standardCircle
  frame := frameField c
  frame_contDiff := frameField_contDiff c
  frame_normal := frameField_normal c
  frame_ne_zero := frameField_ne_zero h1 h2

def framedUnknot : FramedKnot where
  toParametrizedKnot := ParametrizedKnot.standardCircle
  frame _ := !₂[0, 0, 1]
  frame_contDiff := contDiff_const
  frame_normal t := by
    rw [(standardCircle_hasDerivAt t).deriv]
    simp [PiLp.inner_apply, Fin.sum_univ_three]
  frame_ne_zero _ h := by simpa using congrArg (· 2) h

theorem not_isDoublePoint_standardCircle (p : ℝ³) :
    ¬ Manifold.IsDoublePoint (𝓡 1) ParametrizedKnot.standardCircle.toFun p := by
  rintro ⟨a, b, hab, hpre, -⟩
  have ha : a ∈ _ ⁻¹' {p} := hpre ▸ Set.mem_insert a {b}
  have hb : b ∈ _ ⁻¹' {p} := hpre ▸ Set.mem_insert_of_mem a (Set.mem_singleton b)
  exact hab (ParametrizedKnot.standardCircle.injective' (ha.trans hb.symm))

def singularCircle : SingularFramedKnot where
  toFun := ParametrizedKnot.standardCircle.toFun
  contDiff' := ParametrizedKnot.standardCircle.contDiff'
  deriv_ne_zero' := ParametrizedKnot.standardCircle.deriv_ne_zero'
  isDoublePoint' _ _ hzw h := absurd (ParametrizedKnot.standardCircle.injective' h) hzw
  frame :=
    { toFun := frameField 1
      contDiff' := frameField_contDiff 1
      normal' := frameField_normal 1
      finite_zeros' := (Set.finite_singleton (Circle.exp π)).subset
        fun z hz => (frameField_one_eq_zero_iff z).1 hz
      simple' := fun t ht => by
        rw [(frameField_hasDerivAt 1 t).deriv]
        intro h
        have := congrArg (· 2) h
        simp only [PiLp.zero_apply] at this
        have hc := (cos_sin_of_frameField_one ht).1
        simp [hc] at this }
  disjoint' := Set.disjoint_right.2 fun p hp _ => not_isDoublePoint_standardCircle p hp
  finite_doublePoints' := Set.finite_empty.subset fun p hp =>
    not_isDoublePoint_standardCircle p hp

def resolutionSign (W : Finset Circle) : ℝ :=
  open Classical in if Circle.exp π ∈ W then -1 else 1

theorem resolutionSign_eq (W : Finset Circle) : resolutionSign W = 1 ∨ resolutionSign W = -1 := by
  unfold resolutionSign; split_ifs <;> simp

theorem one_add_smul_ne {δ s : ℝ} (hδ : δ = 1 ∨ δ = -1) (hs : s ∈ Ioc (0 : ℝ) 1) :
    1 + s * δ ≠ 1 ∧ 1 + s * δ ≠ -1 := by
  obtain ⟨hs0, hs1⟩ := hs
  rcases hδ with rfl | rfl <;> constructor <;> intro h <;> linarith

def resolutionKnot (W : Finset Circle) : FramedKnot :=
  framedCircle (1 + resolutionSign W)
    (by simpa using (one_add_smul_ne (resolutionSign_eq W) ⟨one_pos, le_rfl⟩).1)
    (by simpa using (one_add_smul_ne (resolutionSign_eq W) ⟨one_pos, le_rfl⟩).2)

theorem frameField_interp (δ s : ℝ) (z : Circle) :
    frameField 1 z + s • (frameField (1 + δ) z - frameField 1 z) = frameField (1 + s * δ) z := by
  ext i; fin_cases i <;> simp [frameField] <;> ring

theorem isResolution_resolutionKnot (N : Set ℝ³) (W : Finset Circle) :
    singularCircle.IsResolution N ↑W (resolutionKnot W) := by
  have hK : singularCircle.toFun = ParametrizedKnot.standardCircle.toFun := rfl
  have hL : (resolutionKnot W).toFun = ParametrizedKnot.standardCircle.toFun := rfl
  have hKf : singularCircle.frame.toFun = frameField 1 := rfl
  have hLf : (resolutionKnot W).frame = frameField (1 + resolutionSign W) := rfl
  refine ⟨fun s hs => ⟨?_, fun t => ?_⟩, fun a b hab h => ?_, fun t ht => ?_⟩
  · simp only [hK, hL, sub_self, smul_zero, add_zero]
    exact ParametrizedKnot.standardCircle.injective'
  · simp only [hK, hL, hKf, hLf, sub_self, smul_zero, add_zero, frameField_interp]
    obtain ⟨h1, h2⟩ := one_add_smul_ne (resolutionSign_eq W) hs
    refine linearIndependent_of_ne_zero_of_inner_eq_zero (fun i => ?_) fun i j hij => ?_
    · fin_cases i
      · exact ParametrizedKnot.standardCircle.deriv_ne_zero' t
      · exact frameField_ne_zero h1 h2 _
    · fin_cases i <;> fin_cases j
      · exact absurd rfl hij
      · simp only [Fin.zero_eta, Fin.isValue, Matrix.cons_val_zero, Fin.mk_one,
          Matrix.cons_val_one]
        rw [real_inner_comm]; exact frameField_normal _ t
      · simp only [Fin.mk_one, Fin.isValue, Matrix.cons_val_one, Fin.zero_eta,
          Matrix.cons_val_zero]
        exact frameField_normal _ t
      · exact absurd rfl hij
  · exact absurd (ParametrizedKnot.standardCircle.injective' h) hab
  · rw [hKf] at ht
    obtain ⟨hc, hs⟩ := cos_sin_of_frameField_one ht
    have hexp : Circle.exp t = Circle.exp π := (frameField_one_eq_zero_iff _).1 ht
    have hmem : Circle.exp t ∈ (W : Set Circle) ↔ Circle.exp π ∈ W := by rw [hexp, Finset.mem_coe]
    simp only [hK, hKf, hLf]
    rw [(standardCircle_hasDerivAt t).deriv, (frameField_hasDerivAt 1 t).deriv, frameField_exp]
    simp only [hc, hs]
    unfold resolutionSign
    by_cases h₁ : Circle.exp π ∈ W
    · rw [if_pos h₁, if_pos (hmem.2 h₁)]; simp [Matrix.det_fin_three]
    · rw [if_neg h₁, if_neg (mt hmem.1 h₁)]; simp [Matrix.det_fin_three]

def oneZeroFamily : singularCircle.Resolutions where
  doubles := ∅
  zeros := {Circle.exp π}
  coe_doubles := by
    ext p
    simp only [Finset.coe_empty, Set.mem_empty_iff_false, false_iff]
    exact not_isDoublePoint_standardCircle p
  coe_zeros := by
    ext z
    simp only [Finset.coe_singleton, Set.mem_singleton_iff, Set.mem_ofPred_eq]
    exact (frameField_one_eq_zero_iff z).symm
  resolution _ W := resolutionKnot W
  isResolution N _ W _ := isResolution_resolutionKnot (↑N) W

end QT.Witnesses.Topology.Knot.FiniteType.Order
