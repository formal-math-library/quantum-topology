import Canon.Other.Proofs.Lemmas.TQFT.Surface.LevelEnds
import Canon.Other.Proofs.Lemmas.TQFT.Surface.Straighten
import Canon.Other.Proofs.Lemmas.TQFT.Surface.PotentialExamples.Saddles

/-!
# An annulus with a cancelling pair of critical points

The function `log |z| + log (|z - 1|² + 1/4)` has a saddle at `1/2` and a minimum at `5/6`, and
below a level between them a component inside the circle of radius `1/2` about `1`. On a small
hole about `0` in a big disc it gives a Morse function on a bordism that is a cylinder, as `log |z|`
has no critical point. With the opposite sign the minimum becomes a maximum.

## Main results

* `exists_annulus_no_localMax`: saddle and minimum, with an island below a regular level;
* `exists_annulus_no_localMin`: the negative.
-/

open Metric Set Filter CategoryTheory Canon.Manifold
open scoped Manifold Topology ContDiff ComplexConjugate

noncomputable section

namespace Canon.TQFT

/-- The squared distance to `1` raised by a quarter is positive. -/
theorem bump_pos (z : ℂ) : (0 : ℝ) < ‖z - 1‖ ^ 2 + 1 / 4 := by positivity

/-- A logarithmic pole at `0` together with a dip about `1`, with the given sign. -/
def dipPotential (s : ℝ) (hs : s ≠ 0) : Potential 1 where
  centre := ![0]
  weight := ![s]
  total := 3 * s
  toFun z := s * (Real.log ‖z‖ + Real.log (‖z - 1‖ ^ 2 + 1 / 4))
  injective_centre := Function.injective_of_subsingleton _
  weight_ne i := by rw [Matrix.cons_val_fin_one]; exact hs
  total_ne := mul_ne_zero three_ne_zero hs
  contDiffAt z hz := by
    have hz0 : z ≠ 0 := fun h ↦ hz ⟨0, h.symm⟩
    exact contDiffAt_const.mul (((contDiffAt_norm ℝ hz0).log (norm_ne_zero_iff.2 hz0)).add
      ((((contDiff_id.sub contDiff_const).norm_sq ℝ).contDiffAt.add contDiffAt_const).log
        (bump_pos z).ne'))
  near i := by
    refine ⟨1, one_pos, fun z ↦ s * Real.log (‖z - 1‖ ^ 2 + 1 / 4),
      (contDiff_const.mul ((((contDiff_id.sub contDiff_const).norm_sq ℝ).add
        contDiff_const).log fun z ↦ (bump_pos z).ne')).contDiffOn, fun z _ _ ↦ ?_⟩
    simp [mul_add]
  far := by
    have hpos : ∀ u : ℂ, (0 : ℝ) < ‖1 - u‖ ^ 2 + ‖u‖ ^ 2 / 4 := fun u ↦ by
      rcases eq_or_ne u 0 with rfl | hu
      · simp
      · have := norm_pos_iff.2 hu
        positivity
    refine ⟨1, one_pos, fun u ↦ s * Real.log (‖1 - u‖ ^ 2 + ‖u‖ ^ 2 / 4),
      (contDiff_const.mul ((((contDiff_const.sub contDiff_id).norm_sq ℝ).add
        ((contDiff_norm_sq ℝ).div_const 4)).log fun u ↦ (hpos u).ne')).contDiffOn,
      fun z hz ↦ ?_⟩
    have hz0 : 0 < ‖z‖ := by rw [inv_one] at hz; linarith
    have he : ‖z - 1‖ ^ 2 + 1 / 4 = ‖z‖ ^ 2 * (‖1 - z⁻¹‖ ^ 2 + ‖z⁻¹‖ ^ 2 / 4) := by
      rw [mul_add, ← mul_pow, ← norm_mul, mul_sub, mul_one, mul_inv_cancel₀ (norm_pos_iff.1 hz0),
        norm_inv]
      field_simp
    rw [he, Real.log_mul (pow_ne_zero 2 hz0.ne') (hpos _).ne', Real.log_pow]
    push_cast
    ring

variable {s : ℝ} {hs : s ≠ 0}

/-- The slope of the potential with a dip. -/
def dipSlope (z : ℂ) : ℂ :=
  z⁻¹ + ((2 : ℝ) / (‖z - 1‖ ^ 2 + 1 / 4)) • conj (z - 1)

/-- The real and the imaginary part of the slope. -/
theorem dipSlope_re_im (z : ℂ) :
    (dipSlope z).re = z⁻¹.re + 2 / (‖z - 1‖ ^ 2 + 1 / 4) * (z.re - 1) ∧
      (dipSlope z).im = z⁻¹.im - 2 / (‖z - 1‖ ^ 2 + 1 / 4) * z.im := by
  simp only [dipSlope, Complex.add_re, Complex.add_im, Complex.smul_re, Complex.smul_im,
    smul_eq_mul, Complex.conj_re, Complex.conj_im, Complex.sub_re, Complex.sub_im, Complex.one_re,
    Complex.one_im, sub_zero, mul_neg, ← sub_eq_add_neg, and_self]

/-- The differential of the potential with a dip. -/
theorem hasFDerivAt_dipPotential {z : ℂ} (hz : z ≠ 0) :
    HasFDerivAt (dipPotential s hs).toFun
      (s • Complex.reCLM.comp (ContinuousLinearMap.mul ℝ ℂ (dipSlope z))) z := by
  have h₁ := hasFDerivAt_log_norm_sub 0 hz
  simp only [sub_zero] at h₁
  have h₂ := (((hasFDerivAt_id (𝕜 := ℝ) z).sub_const 1).norm_sq.add_const (1 / 4 : ℝ)).log
    (bump_pos z).ne'
  refine ((h₁.add h₂).const_mul s).congr_fderiv ?_
  ext v
  simp [dipSlope_re_im, Complex.inner, -one_div]
  ring

/-- The critical points of the potential with a dip are `1/2` and `5/6`. -/
theorem isCrit_dipPotential_iff {z : ℂ} :
    (dipPotential s hs).IsCrit z ↔ z = (1 / 2 : ℝ) ∨ z = (5 / 6 : ℝ) := by
  have hc : z ∉ range (dipPotential s hs).centre ↔ z ≠ 0 := by simp [dipPotential]
  rw [Potential.IsCrit, hc]
  refine ⟨fun ⟨hz, h⟩ ↦ ?_, fun h ↦ ?_⟩
  · rw [(hasFDerivAt_dipPotential hz).fderiv] at h
    have h1 := DFunLike.congr_fun h 1
    have h2 := DFunLike.congr_fun h Complex.I
    simp [hs] at h1 h2
    have hG : dipSlope z = 0 := Complex.ext h1 h2
    have h0 : z * dipSlope z = 0 := by rw [hG, mul_zero]
    rw [dipSlope, mul_add, mul_inv_cancel₀ hz, mul_smul_comm] at h0
    have hre := congrArg Complex.re h0
    have him := congrArg Complex.im h0
    have hD := (bump_pos z).ne'
    simp only [Complex.add_re, Complex.add_im, Complex.smul_re, Complex.smul_im, Complex.mul_re,
      Complex.mul_im, Complex.one_re, Complex.one_im, smul_eq_mul, Complex.conj_re,
      Complex.conj_im, Complex.sub_re, Complex.sub_im, sub_zero, zero_add, Complex.zero_re,
      Complex.zero_im] at hre him
    have hy : z.im = 0 := by
      field_simp at him
      linarith
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply] at hre hD
    simp [hy] at hre hD
    field_simp at hre
    have hx : (z.re - 1 / 2) * (z.re - 5 / 6) = 0 := by linarith
    rcases mul_eq_zero.1 hx with hx | hx
    · exact .inl (Complex.ext (by simp; linarith) (by simp [hy]))
    · exact .inr (Complex.ext (by simp; linarith) (by simp [hy]))
  · obtain ⟨hz, hG⟩ : z ≠ 0 ∧ dipSlope z = 0 := by
      rcases h with rfl | rfl <;> refine ⟨by norm_num, ?_⟩ <;>
        simp only [dipSlope, ← Complex.ofReal_inv, ← Complex.ofReal_one, ← Complex.ofReal_sub,
          Complex.norm_real, Complex.conj_ofReal, Complex.real_smul, ← Complex.ofReal_mul,
          ← Complex.ofReal_add, Real.norm_eq_abs, sq_abs] <;> norm_num
    refine ⟨hz, ?_⟩
    rw [(hasFDerivAt_dipPotential hz).fderiv, hG]
    simp

/-- The Hessian of the potential with a dip at its critical points. -/
theorem dipPotential_hessian {z : ℂ} (hz : (dipPotential s hs).IsCrit z) :
    ∃ A B : ℝ, A ≠ 0 ∧ 0 < B ∧ ∀ u v, fderiv ℝ (fderiv ℝ (dipPotential s hs).toFun) z u v =
      s * (A * u.re * v.re + B * u.im * v.im) := by
  have hz0 : z ≠ 0 := fun h ↦ hz.1 ⟨0, h.symm⟩
  have hev : fderiv ℝ (dipPotential s hs).toFun =ᶠ[𝓝 z]
      fun x ↦ s • Complex.reCLM.comp (ContinuousLinearMap.mul ℝ ℂ (dipSlope x)) := by
    filter_upwards [isOpen_ne.mem_nhds hz0] with x hx
    exact (hasFDerivAt_dipPotential hx).fderiv
  have hinv := (hasDerivAt_inv hz0).hasFDerivAt.restrictScalars ℝ
  have hsub := (hasFDerivAt_id (𝕜 := ℝ) z).sub_const 1
  have hD := hsub.norm_sq.add_const (1 / 4 : ℝ)
  have hc := ((hasDerivAt_inv (bump_pos z).ne').comp_hasFDerivAt z hD).const_mul 2
  have hconj := Complex.conjCLE.hasFDerivAt.comp z hsub
  have hG : HasFDerivAt dipSlope _ z := (hinv.add (hc.smul hconj)).congr_of_eventuallyEq
    (.of_forall fun x ↦ by simp [dipSlope, div_eq_mul_inv])
  have h : HasFDerivAt (fun x ↦ s • Complex.reCLM.comp (ContinuousLinearMap.mul ℝ ℂ (dipSlope x)))
      _ z :=
    ((ContinuousLinearMap.compL ℝ ℂ ℂ ℝ Complex.reCLM).hasFDerivAt.comp z
      ((ContinuousLinearMap.mul ℝ ℂ).hasFDerivAt.comp z hG)).const_smul s
  rcases isCrit_dipPotential_iff.1 hz with rfl | rfl
  · refine ⟨-4, 8, by norm_num, by norm_num, fun u v ↦ ?_⟩
    rw [hev.fderiv_eq, h.fderiv]
    simp [Complex.inner, Complex.normSq_apply, pow_two, map_ofNat]
    norm_num
    ring
  · refine ⟨108 / 25, 216 / 25, by norm_num, by norm_num, fun u v ↦ ?_⟩
    rw [hev.fderiv_eq, h.fderiv]
    simp [Complex.inner, Complex.normSq_apply, pow_two, map_ofNat]
    norm_num
    ring

/-- On the circle of radius `1/2` about `1` the potential is above the level `log (6/25)`. -/
theorem log_lt_dip {z : ℂ} (hz : ‖z - 1‖ = 1 / 2) :
    Real.log (6 / 25) < Real.log ‖z‖ + Real.log (‖z - 1‖ ^ 2 + 1 / 4) := by
  have hn : (1 / 2 : ℝ) ≤ ‖z‖ := by
    have := norm_sub_le z (z - 1)
    rw [sub_sub_cancel, norm_one] at this
    linarith
  rw [hz, ← Real.log_mul (by linarith) (by norm_num)]
  exact Real.log_lt_log (by norm_num) (by norm_num; linarith)

/-- The Morse function of a potential with a dip on an annulus, and the class of the annulus. -/
theorem exists_dip_function (s : ℝ) (hs : s = 1 ∨ s = -1) (c d : Fin 1 → Option (Fin 1))
    (h : Function.Bijective (Sum.elim c d)) (hc : ∀ i, 0 < (c i).elim (-s) fun _ ↦ s)
    (hd : ∀ i, (d i).elim (-s) (fun _ ↦ s) < 0) :
    ∃ (D : HoledDisc 1) (f : (D.bordism c d h).carrier → ℝ) (t : ℝ),
      D.centre = ![0] ∧ D.radius < 1 / 4 ∧
      IsAdaptedMorseFunction (collarModel 1) f (D.bordism c d h).inBoundary
        (D.bordism c d h).outBoundary ∧
      t ∈ Ioo (0 : ℝ) 1 ∧ (∀ x, IsCriticalPoint (collarModel 1) f x → f x ≠ t) ∧
      (∃ x₁ x₂, {x | IsCriticalPoint (collarModel 1) f x} = {x₁, x₂} ∧ f x₁ < t ∧ t < f x₂) ∧
      (∀ x, IsCriticalPoint (collarModel 1) f x →
        (s = 1 → ¬IsLocalMax f x) ∧ (s = -1 → ¬IsLocalMin f x) ∧
          ‖(D.domain (HoledDisc.boundary c d h)).val x - 1‖ ≤ 1 / 2) ∧
      (∀ x, ‖(D.domain (HoledDisc.boundary c d h)).val x - 1‖ = 1 / 2 → 0 < s * (f x - t)) ∧
      Bord.homMk (X := circlePower 1) (Y := circlePower 1) (D.bordism c d h) =
        𝟙 (circlePower 1) := by
  have hs0 : s ≠ 0 := by rcases hs with rfl | rfl <;> norm_num
  set P := dipPotential s hs0
  have hmin : Real.log ‖((5 / 6 : ℝ) : ℂ)‖ + Real.log (‖((5 / 6 : ℝ) : ℂ) - 1‖ ^ 2 + 1 / 4) <
      Real.log (6 / 25) := by
    rw [← Complex.ofReal_one, ← Complex.ofReal_sub, Complex.norm_real, Complex.norm_real,
      Real.norm_eq_abs, Real.norm_eq_abs, sq_abs, ← Real.log_mul (by norm_num) (by norm_num)]
    exact Real.log_lt_log (by norm_num) (by norm_num)
  have hsad : Real.log (6 / 25) <
      Real.log ‖((1 / 2 : ℝ) : ℂ)‖ + Real.log (‖((1 / 2 : ℝ) : ℂ) - 1‖ ^ 2 + 1 / 4) :=
    log_lt_dip (by rw [← Complex.ofReal_one, ← Complex.ofReal_sub, Complex.norm_real]; norm_num)
  obtain ⟨z₁, z₂, hcrit, h₁, h₂⟩ : ∃ z₁ z₂, (∀ z, P.IsCrit z ↔ z = z₁ ∨ z = z₂) ∧
      P.toFun z₁ < s * Real.log (6 / 25) ∧ s * Real.log (6 / 25) < P.toFun z₂ := by
    rcases hs with rfl | rfl
    · exact ⟨_, _, fun z ↦ isCrit_dipPotential_iff.trans or_comm,
        mul_lt_mul_of_pos_left hmin one_pos, mul_lt_mul_of_pos_left hsad one_pos⟩
    · exact ⟨_, _, fun z ↦ isCrit_dipPotential_iff,
        mul_lt_mul_of_neg_left hsad (by norm_num), mul_lt_mul_of_neg_left hmin (by norm_num)⟩
  have hnd : ∀ z, P.IsCrit z → ∀ u, (∀ v, fderiv ℝ (fderiv ℝ P.toFun) z u v = 0) → u = 0 := by
    intro z hz u hu
    obtain ⟨A, B, hA, hB, hH⟩ := dipPotential_hessian hz
    have h1 := hu 1
    have h2 := hu Complex.I
    rw [hH] at h1 h2
    simp [hs0, hA, hB.ne'] at h1 h2
    exact Complex.ext h1 h2
  obtain ⟨r₁, hr₁, key⟩ := P.exists_two_point_function (p := 1) (q := 1) hcrit h₁ h₂
    (sub_one_lt _) (lt_add_one _) hnd (show (0 : ℝ) < 1 / 4 by norm_num)
  have hlin : ∀ z, ¬(logPotential ![(0 : ℂ)] ![s] (Function.injective_of_subsingleton _)
      (fun i ↦ by rw [Matrix.cons_val_fin_one]; exact hs0) (by simpa using hs0)).IsCrit z := by
    intro z hz
    obtain ⟨hza, h0⟩ := isCrit_logPotential_iff.1 hz
    have hz0 : z ≠ 0 := fun h ↦ hza ⟨0, h.symm⟩
    simp [logSumSlope, hs0, hz0] at h0
  obtain ⟨r₂, hr₂, key'⟩ := Potential.exists_function (p := 1) (q := 1) _ one_pos
    (by simp only [hlin]; exact finite_empty) (fun z hz ↦ absurd hz (hlin z)) (lo := 0) (hi := 1)
    one_pos (fun z hz ↦ absurd hz (hlin z)) (fun z hz ↦ absurd hz (hlin z))
    fun z hz ↦ absurd hz (hlin z)
  set r := min (min r₁ r₂) (1 / 4)
  have hr : 0 < r := lt_min (lt_min hr₁ hr₂) (by norm_num)
  have hrr₁ : r ≤ r₁ := (min_le_left _ _).trans (min_le_left _ _)
  have hrr₂ : r ≤ r₂ := (min_le_left _ _).trans (min_le_right _ _)
  obtain ⟨D, hD, hDr, hDR⟩ := exists_holedDisc
    (a := ![(0 : ℂ)]) (Function.injective_of_subsingleton _) hr
  have hside : ∀ e, (0 < e.elim (-s) (fun _ ↦ s) ↔ 0 < P.side e) ∧
      (e.elim (-s) (fun _ ↦ s) < 0 ↔ P.side e < 0) := fun e ↦ by
    cases e with
    | none => exact ⟨⟨fun h ↦ show 0 < -(3 * s) by simp at h; linarith,
        fun h ↦ by simp [P, Potential.side, dipPotential] at h ⊢; linarith⟩,
        ⟨fun h ↦ show -(3 * s) < 0 by simp at h; linarith,
        fun h ↦ by simp [P, Potential.side, dipPotential] at h ⊢; linarith⟩⟩
    | some i => simp [P, Potential.side, dipPotential]
  obtain ⟨f, α, β, hα, hf, ht, hreg, htwo, hext, hzone⟩ := key D hD (hDr.trans_le hrr₁)
    ((one_div_le_one_div_of_le hr hrr₁).trans_lt hDR) c d h (fun i ↦ (hside _).1.1 (hc i))
    fun i ↦ (hside _).2.1 (hd i)
  obtain ⟨g, -, -, -, hg, hgc, -⟩ := key' D hD (hDr.trans_le hrr₂)
    ((one_div_le_one_div_of_le hr hrr₂).trans_lt hDR) c d h
    (fun i ↦ by have := hc i; revert this; cases c i <;> simp [logPotential, Potential.side])
    (fun i ↦ by have := hd i; revert this; cases d i <;> simp [logPotential, Potential.side])
  refine ⟨D, f, _, hD, hDr.trans_le (min_le_right _ _), hf, ht, hreg, htwo, fun x hx ↦ ?_,
    fun x hx ↦ ?_, ?_⟩
  · obtain ⟨hP, hmax, hmin⟩ := hext x hx
    obtain ⟨A, B, -, hB, hH⟩ := dipPotential_hessian hP
    have h2 : ContDiffAt ℝ 2 P.toFun _ :=
      (P.contDiffAt _ hP.1).of_le (WithTop.coe_le_coe.2 le_top)
    refine ⟨fun h1 h' ↦ not_isLocalMax_of_hessian_pos (v := Complex.I) h2 hP.2 ?_ (hmax h'),
      fun h1 h' ↦ not_isLocalMin_of_hessian_neg (v := Complex.I) h2 hP.2 ?_ (hmin h'), ?_⟩
    · rw [hH]; simp [h1, hB]
    · rw [hH]; simp [h1, hB]
    · rcases isCrit_dipPotential_iff.1 hP with e | e <;>
        rw [e, ← Complex.ofReal_one, ← Complex.ofReal_sub, Complex.norm_real] <;> norm_num
  · rcases hzone x with he | ⟨e, he, hv⟩
    · rw [he, show ∀ P' : ℝ, s * (α * P' + β - (α * (s * Real.log (6 / 25)) + β)) =
        α * (s * (P' - s * Real.log (6 / 25))) from fun _ ↦ by ring]
      refine mul_pos hα ?_
      show 0 < s * (s * (_ + _) - s * _)
      rw [← mul_sub, ← mul_assoc, mul_self_eq_one_iff.2 hs, one_mul, sub_pos]
      exact log_lt_dip hx
    · have hn : 1 / 2 ≤ ‖(D.domain (HoledDisc.boundary c d h)).val x‖ := by
        have := norm_sub_le ((D.domain (HoledDisc.boundary c d h)).val x)
          ((D.domain (HoledDisc.boundary c d h)).val x - 1)
        rw [sub_sub_cancel, norm_one] at this
        linarith
      cases e with
      | some i =>
        simp [P, dipPotential] at he
        linarith
      | none =>
        have hlo : α * (P.toFun z₁ - 1) < α * (s * Real.log (6 / 25)) :=
          mul_lt_mul_of_pos_left (by linarith) hα
        have hhi : α * (s * Real.log (6 / 25)) < α * (P.toFun z₂ + 1) :=
          mul_lt_mul_of_pos_left (by linarith) hα
        have hsi : P.side none = -(3 * s) := rfl
        rw [hsi] at hv
        rcases hv with ⟨h0, hv⟩ | ⟨h0, hv⟩ <;> rcases hs with rfl | rfl <;> linarith
  · obtain ⟨g', hg', hmod, -⟩ := Bordism.exists_isStandardMorse_isModification hg isOpen_univ
      (subset_univ _) (subset_univ _) (subset_univ _) finite_empty fun z _ ↦ notMem_empty _
    obtain ⟨σ, hσ, he⟩ := exists_ofDiffeomorph_of_noCriticalPoint hg'
      fun z hz ↦ hlin _ ((hgc z).1 ((hmod.isCriticalPoint_iff z).1 hz))
    exact he.trans (ofDiffeomorph_circlePower_one σ hσ)

/-- There is a bordism equivalent to a cylinder with a function with two critical points, neither
a local maximum, on either side of a regular value below which a component avoids the incoming
end. -/
theorem exists_annulus_no_localMax :
    ∃ (W : Bordism (circlePower 1).manifold (circlePower 1).manifold) (f : W.carrier → ℝ) (t : ℝ)
      (K : Set W.carrier),
      IsAdaptedMorseFunction (collarModel 1) f W.inBoundary W.outBoundary ∧
      t ∈ Ioo (0 : ℝ) 1 ∧ (∀ x, IsCriticalPoint (collarModel 1) f x → f x ≠ t) ∧
      (∃ x₁ x₂, {x | IsCriticalPoint (collarModel 1) f x} = {x₁, x₂} ∧ f x₁ < t ∧ t < f x₂) ∧
      (∀ x, IsCriticalPoint (collarModel 1) f x → ¬IsLocalMax f x) ∧
      K.Nonempty ∧ IsClosed K ∧ (∃ U, IsOpen U ∧ K = {x | f x ≤ t} ∩ U) ∧
      Disjoint K W.inBoundary ∧
      Bord.homMk (X := circlePower 1) (Y := circlePower 1) W = 𝟙 (circlePower 1) := by
  obtain ⟨D, f, t, hD, hr, hf, ht, hreg, htwo, hcr, hcirc, hone⟩ := exists_dip_function 1 (.inl rfl)
    (fun _ ↦ some 0) (fun _ ↦ none) (by decide) (fun _ ↦ one_pos) fun _ ↦ by simp
  set Ω := D.domain (HoledDisc.boundary (fun _ : Fin 1 ↦ some 0) (fun _ : Fin 1 ↦ none) (by decide))
  have hc : Continuous fun x ↦ ‖Ω.val x - 1‖ :=
    continuous_norm.comp ((continuous_sub_right _).comp Ω.continuous_val)
  refine ⟨_, f, t, {x | f x ≤ t ∧ ‖Ω.val x - 1‖ ≤ 1 / 2}, hf, ht, hreg, htwo,
    fun x hx ↦ (hcr x hx).1 rfl, ?_, ?_, ⟨{x | ‖Ω.val x - 1‖ < 1 / 2},
      isOpen_lt hc continuous_const, ?_⟩, ?_, hone⟩
  · obtain ⟨x₁, x₂, he, h₁, -⟩ := htwo
    exact ⟨x₁, h₁.le, (hcr x₁ (he.ge (mem_insert x₁ _))).2.2⟩
  · exact (isClosed_le hf.isMorse.1.continuous continuous_const).inter
      (isClosed_le hc continuous_const)
  · ext x
    refine ⟨fun ⟨h1, h2⟩ ↦ ⟨h1, h2.lt_of_ne fun he ↦ ?_⟩, fun ⟨h1, h2⟩ ↦ ⟨h1, le_of_lt h2⟩⟩
    linarith [hcirc x he]
  · refine disjoint_left.2 fun x hx ↦ ?_
    rintro ⟨y, rfl⟩
    obtain ⟨i, u, rfl⟩ := exists_circlePowerIncl y
    have h2 := hx.2
    rw [D.val_inCollar] at h2
    have hn := D.norm_endCollar_some 0
      (HoledDisc.turn (HoledDisc.runs (some (0 : Fin 1)) true) u, halfLineCoord 0)
    rw [hD] at hn
    simp [halfLineCoord_eq_zero.2, collarProfile_zero] at hn h2
    have := norm_sub_norm_le (1 : ℂ) (D.endCollar (some 0)
      (HoledDisc.turn (HoledDisc.runs (some (0 : Fin 1)) true) u, 0))
    rw [norm_one, norm_sub_rev] at this
    linarith

/-- There is a bordism equivalent to a cylinder with a function with two critical points, neither
a local minimum, on either side of a regular value above which a component avoids the outgoing
end. -/
theorem exists_annulus_no_localMin :
    ∃ (W : Bordism (circlePower 1).manifold (circlePower 1).manifold) (f : W.carrier → ℝ) (t : ℝ)
      (K : Set W.carrier),
      IsAdaptedMorseFunction (collarModel 1) f W.inBoundary W.outBoundary ∧
      t ∈ Ioo (0 : ℝ) 1 ∧ (∀ x, IsCriticalPoint (collarModel 1) f x → f x ≠ t) ∧
      (∃ x₁ x₂, {x | IsCriticalPoint (collarModel 1) f x} = {x₁, x₂} ∧ f x₁ < t ∧ t < f x₂) ∧
      (∀ x, IsCriticalPoint (collarModel 1) f x → ¬IsLocalMin f x) ∧
      K.Nonempty ∧ IsClosed K ∧ (∃ U, IsOpen U ∧ K = {x | t ≤ f x} ∩ U) ∧
      Disjoint K W.outBoundary ∧
      Bord.homMk (X := circlePower 1) (Y := circlePower 1) W = 𝟙 (circlePower 1) := by
  obtain ⟨D, f, t, hD, hr, hf, ht, hreg, htwo, hcr, hcirc, hone⟩ :=
    exists_dip_function (-1) (.inr rfl) (fun _ ↦ none) (fun _ ↦ some 0) (by decide)
      (fun _ ↦ by simp) fun _ ↦ by simp
  set Ω := D.domain (HoledDisc.boundary (fun _ : Fin 1 ↦ none) (fun _ : Fin 1 ↦ some 0) (by decide))
  have hc : Continuous fun x ↦ ‖Ω.val x - 1‖ :=
    continuous_norm.comp ((continuous_sub_right _).comp Ω.continuous_val)
  refine ⟨_, f, t, {x | t ≤ f x ∧ ‖Ω.val x - 1‖ ≤ 1 / 2}, hf, ht, hreg, htwo,
    fun x hx ↦ (hcr x hx).2.1 rfl, ?_, ?_, ⟨{x | ‖Ω.val x - 1‖ < 1 / 2},
      isOpen_lt hc continuous_const, ?_⟩, ?_, hone⟩
  · obtain ⟨x₁, x₂, he, -, h₂⟩ := htwo
    exact ⟨x₂, h₂.le, (hcr x₂ (he.ge (mem_insert_of_mem _ rfl))).2.2⟩
  · exact (isClosed_le continuous_const hf.isMorse.1.continuous).inter
      (isClosed_le hc continuous_const)
  · ext x
    refine ⟨fun ⟨h1, h2⟩ ↦ ⟨h1, h2.lt_of_ne fun he ↦ ?_⟩, fun ⟨h1, h2⟩ ↦ ⟨h1, le_of_lt h2⟩⟩
    linarith [hcirc x he]
  · refine disjoint_left.2 fun x hx ↦ ?_
    rintro ⟨y, rfl⟩
    obtain ⟨i, u, rfl⟩ := exists_circlePowerIncl y
    have h2 := hx.2
    rw [D.val_outCollar] at h2
    have hn := D.norm_endCollar_some 0
      (HoledDisc.turn (HoledDisc.runs (some (0 : Fin 1)) false) u, halfLineCoord 0)
    rw [hD] at hn
    simp [halfLineCoord_eq_zero.2, collarProfile_zero] at hn h2
    have := norm_sub_norm_le (1 : ℂ) (D.endCollar (some 0)
      (HoledDisc.turn (HoledDisc.runs (some (0 : Fin 1)) false) u, 0))
    rw [norm_one, norm_sub_rev] at this
    linarith

end Canon.TQFT
