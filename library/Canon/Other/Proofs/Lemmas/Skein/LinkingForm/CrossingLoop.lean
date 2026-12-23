import Canon.Other.Proofs.Lemmas.Knot.LinkingNumberDiagram
import Canon.Other.Proofs.Lemmas.Skein.LinkingForm.ChartShift
import Canon.Other.Proofs.Lemmas.Skein.LinkingForm.Relates
import Canon.Other.Proofs.Lemmas.Skein.UnionIsotopy

/-!
# Meridians of the lower strand of a crossing

A small meridian of the lower strand of a crossing links only the component through that strand,
once in the direction of the strand. In a region off the lower strand the meridian deforms into
the loop along the upper strand and back below it.
-/

noncomputable section

open Set Filter
open scoped Manifold ContDiff Topology Real RealInnerProductSpace

namespace Canon.Skein.LinkingForm

open FrameParity GaussIntegral

/-- The potential is continuous where it is defined. -/
lemma continuous_polePotential {X : Type*} [TopologicalSpace X] {a v w : X → E3}
    (ha : Continuous a) (hv : Continuous v) (hw : Continuous w)
    (h : ∀ x, ‖v x‖ * (‖v x‖ + ⟪a x, v x⟫) ≠ 0) :
    Continuous fun x => polePotential (a x) (v x) (w x) := by
  have hc : ∀ (f : X → E3), Continuous f → ∀ i : Fin 3, Continuous fun x => f x i := fun f hf i =>
    (PiLp.continuous_apply 2 (fun _ : Fin 3 => ℝ) i).comp hf
  have := hc a ha; have := hc v hv; have := hc w hw
  refine Continuous.div ?_ (hv.norm.mul (hv.norm.add (ha.inner hv))) h
  simp only [triple_def]
  fun_prop

/-- Far from a small closed curve the phase of the curve has a logarithm. -/
lemma exists_log_gaussPhase {δ : ℝ → E3} (hδ : ContDiff ℝ 1 δ) (hp : Function.Periodic δ 1)
    {p : E3} {r : ℝ} (hr : 0 < r) (hδr : ∀ s, ‖δ s - p‖ ≤ r / 2) :
    ∃ Λ : E3 → ℂ, ContinuousOn Λ {x | r ≤ ‖x - p‖} ∧
      ∀ x ∈ {x | r ≤ ‖x - p‖}, Complex.exp (Λ x) = gaussPhase δ x := by
  obtain ⟨a, hadef⟩ : ∃ a : E3 → E3, ∀ x, a x = ‖x - p‖⁻¹ • (x - p) := ⟨_, fun _ => rfl⟩
  have hpole : ∀ x, r ≤ ‖x - p‖ → ∀ s, 0 < ‖x - δ s‖ + ⟪a x, x - δ s⟫ := fun x hx s => by
    have hd : ‖x - p‖ ≠ 0 := (hr.trans_le hx).ne'
    have ha : ‖a x‖ = 1 := by
      rw [hadef]; exact norm_smul_inv_norm (norm_ne_zero_iff.1 hd)
    have h1 : ⟪a x, x - p⟫ = ‖x - p‖ := by
      rw [hadef, real_inner_smul_left, real_inner_self_eq_norm_sq]; field_simp
    have h2 := abs_real_inner_le_norm (a x) (δ s - p)
    rw [ha, one_mul] at h2
    rw [show x - δ s = (x - p) - (δ s - p) by abel, inner_sub_right, h1]
    linarith [le_abs_self ⟪a x, δ s - p⟫, norm_nonneg (x - p - (δ s - p)), hδr s]
  have hne : ∀ x, r ≤ ‖x - p‖ → ∀ s, δ s ≠ x := fun x hx s e => by
    linarith [e ▸ hδr s]
  refine ⟨fun x => ((primitive δ (fun _ => x) (a x) 0 / 2 : ℝ) : ℂ) * Complex.I, ?_, fun x hx => ?_⟩
  · rw [continuousOn_iff_continuous_domRestrict]
    have hδ' := hδ.continuous_deriv le_rfl
    have hδc := hδ.continuous
    have ha : Continuous fun x : {x : E3 | r ≤ ‖x - p‖} => a x := by
      simp only [hadef]
      exact (Continuous.inv₀ (f := fun x : {x : E3 | r ≤ ‖x - p‖} => ‖x.1 - p‖)
        ((continuous_subtype_val.sub continuous_const).norm) fun x => (hr.trans_le x.2).ne').smul
        (continuous_subtype_val.sub continuous_const)
    have hc : Continuous fun x : {x : E3 | r ≤ ‖x - p‖} =>
        ∫ s in (0 : ℝ)..1, polePotential (a x) (x.1 - δ s) (deriv δ s) := by
      refine intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
        (f := fun (x : {x : E3 | r ≤ ‖x - p‖}) s => polePotential (a x) (x.1 - δ s) (deriv δ s))
        ?_ 0 1
      have ha' : Continuous fun z : {x : E3 | r ≤ ‖x - p‖} × ℝ => a z.1 := ha.comp continuous_fst
      exact continuous_polePotential ha'
        ((continuous_subtype_val.comp continuous_fst).sub (hδc.comp continuous_snd))
        (hδ'.comp continuous_snd) fun z => mul_ne_zero
        (norm_ne_zero_iff.2 (sub_ne_zero.2 (hne _ z.1.2 _).symm)) (hpole _ z.1.2 _).ne'
    exact (Complex.continuous_ofReal.comp (hc.div_const 2)).mul continuous_const
  · exact (gaussPhase_eq hδ hp (hne x hx)
      ⟨by rw [hadef]; exact norm_smul_inv_norm (norm_ne_zero_iff.1 (hr.trans_le hx).ne'),
        fun s => (hpole x hx s).ne'⟩).symm

/-- A round meridian of the lower strand about the centre. -/
def meridian (η t : ℝ) : E3 :=
  modelPoint (-η * Real.cos (2 * π * t)) 0 (η * Real.sin (2 * π * t))

/-- A closed horizontal curve through the lower strand that leaves it behind the meridians. -/
def crossingLoop (t : ℝ) : E3 :=
  modelPoint (-(Real.smoothTransition (4 - 5 * Real.sin (2 * π * t)) *
    (1 - Real.sin (2 * π * t)))) (-2 * Real.cos (2 * π * t)) 0

lemma periodic_meridian (η : ℝ) : Function.Periodic (meridian η) 1 := fun t => by
  simp [meridian, mul_add]

lemma periodic_crossingLoop : Function.Periodic crossingLoop 1 := fun t => by
  simp [crossingLoop, mul_add]

lemma contDiff_meridian (η : ℝ) : ContDiff ℝ 1 (meridian η) := by
  refine contDiff_piLp' 2 fun i => ?_
  fin_cases i <;> simp [meridian, modelPoint] <;> fun_prop

lemma contDiff_crossingLoop : ContDiff ℝ 1 crossingLoop := by
  have hs : ContDiff ℝ 1 Real.smoothTransition := Real.smoothTransition.contDiff
  refine contDiff_piLp' 2 fun i => ?_
  fin_cases i <;> simp [crossingLoop, modelPoint] <;> fun_prop

lemma meridian_ne_crossingLoop {η : ℝ} (hη : η ∈ Ioo (0 : ℝ) 1) (a b : ℝ) :
    crossingLoop a ≠ meridian η b := by
  intro e
  have e0 := congrArg (· 0) e; have e1 := congrArg (· 1) e; have e2 := congrArg (· 2) e
  simp [crossingLoop, meridian] at e0 e1 e2
  have hb : Real.sin (2 * π * b) = 0 := e2.resolve_left hη.1.ne'
  have ha := Real.sin_sq_add_cos_sq (2 * π * a)
  have hbb := Real.sin_sq_add_cos_sq (2 * π * b)
  rw [e1] at ha; rw [hb] at hbb
  rcases eq_or_ne (Real.sin (2 * π * a)) 1 with h | h
  · rw [h, sub_self, mul_zero] at e0
    rcases sq_eq_one_iff.1 (by linarith : Real.cos (2 * π * b) ^ 2 = 1) with h'' | h'' <;>
      rw [h''] at e0 <;> linarith [hη.1]
  · have h' : Real.sin (2 * π * a) = -1 := by
      rcases sq_eq_one_iff.1 (by linarith : Real.sin (2 * π * a) ^ 2 = 1) with h'' | h''
      exacts [absurd h'' h, h'']
    rw [h', Real.smoothTransition.one_of_one_le (by norm_num)] at e0
    rcases sq_eq_one_iff.1 (by linarith : Real.cos (2 * π * b) ^ 2 = 1) with h'' | h'' <;>
      rw [h''] at e0 <;> linarith [hη.1, hη.2]

/-- The meridian links the curve through the lower strand once. -/
lemma gaussLinkingIntegral_crossingLoop {η : ℝ} (hη : η ∈ Ioo (0 : ℝ) 1) :
    AreDisjointLoops crossingLoop (meridian η) ∧
      gaussLinkingIntegral crossingLoop (meridian η) = 1 := by
  have h : AreDisjointLoops crossingLoop (meridian η) := ⟨contDiff_crossingLoop,
    contDiff_meridian η, periodic_crossingLoop, periodic_meridian η, meridian_ne_crossingLoop hη⟩
  refine ⟨h, ?_⟩
  have s14 : Real.sin (2 * π * (1 / 4)) = 1 := by
    rw [show 2 * π * (1 / 4) = π / 2 by ring, Real.sin_pi_div_two]
  have c14 : Real.cos (2 * π * (1 / 4)) = 0 := by
    rw [show 2 * π * (1 / 4) = π / 2 by ring, Real.cos_pi_div_two]
  have s34 : Real.sin (2 * π * (3 / 4)) = -1 := by
    rw [show 2 * π * (3 / 4) = π / 2 + π by ring, Real.sin_add_pi, Real.sin_pi_div_two]
  have c34 : Real.cos (2 * π * (3 / 4)) = 0 := by
    rw [show 2 * π * (3 / 4) = π / 2 + π by ring, Real.cos_add_pi, Real.cos_pi_div_two, neg_zero]
  have hz : Real.smoothTransition (4 - 5 * 1 : ℝ) = 0 :=
    Real.smoothTransition.zero_of_nonpos (by norm_num)
  -- the only coincidences of shadows
  have hshadow : ∀ a b, crossingLoop a 0 = meridian η b 0 → crossingLoop a 1 = meridian η b 1 →
      Real.sin (2 * π * a) = 1 ∧ Real.cos (2 * π * b) = 0 := by
    intro a b e0 e1
    simp [crossingLoop, meridian] at e0 e1
    have ha := Real.sin_sq_add_cos_sq (2 * π * a)
    rw [e1] at ha
    have h1 : Real.sin (2 * π * a) = 1 := by
      rcases sq_eq_one_iff.1 (by linarith : Real.sin (2 * π * a) ^ 2 = 1) with h' | h'
      · exact h'
      · rw [h', Real.smoothTransition.one_of_one_le (by norm_num)] at e0
        nlinarith [Real.abs_cos_le_one (2 * π * b), abs_le.1 (Real.abs_cos_le_one (2 * π * b)),
          hη.1, hη.2]
    rw [h1] at e0
    simp [hη.1.ne'] at e0
    exact ⟨h1, e0⟩
  have hd : ∀ {γ : ℝ → E3}, ContDiff ℝ 1 γ → ∀ (k : Fin 3) {t d : ℝ},
      HasDerivAt (fun x => γ x k) d t → deriv γ t k = d := fun {γ} hγ k {t d} hk =>
    ((EuclideanSpace.proj (𝕜 := ℝ) k).hasFDerivAt.comp_hasDerivAt t
      (hγ.differentiable one_ne_zero t).hasDerivAt).unique hk
  have hsd : ∀ t, HasDerivAt (fun x => 2 * π * x) (2 * π) t := fun t => by
    simpa using (hasDerivAt_id t).const_mul (2 * π)
  have dQ0 : deriv crossingLoop (1 / 4) 0 = 0 := by
    refine hd contDiff_crossingLoop 0 (HasDerivAt.congr_of_eventuallyEq (hasDerivAt_const _ 0) ?_)
    filter_upwards [(show Continuous fun x => Real.sin (2 * π * x) by fun_prop).continuousAt.eventually
      (Ioi_mem_nhds (show (4 / 5 : ℝ) < Real.sin (2 * π * (1 / 4)) by rw [s14]; norm_num))]
      with x hx
    simp only [crossingLoop, modelPoint_zero]
    rw [Real.smoothTransition.zero_of_nonpos (by linarith [hx]), zero_mul, neg_zero]
  have dQ1 : deriv crossingLoop (1 / 4) 1 = 4 * π := by
    refine hd contDiff_crossingLoop 1 ?_
    simp only [crossingLoop, modelPoint_one]
    exact ((hsd _).cos.const_mul (-2)).congr_deriv (by rw [s14]; ring)
  have dm0 : deriv (meridian η) (3 / 4) 0 = -2 * π * η := by
    refine hd (contDiff_meridian η) 0 ?_
    simp only [meridian, modelPoint_zero]
    exact ((hsd _).cos.const_mul (-η)).congr_deriv (by rw [s34]; ring)
  have dm1 : deriv (meridian η) (3 / 4) 1 = 0 := by
    refine hd (contDiff_meridian η) 1 ?_
    simp only [meridian, modelPoint_one]
    exact hasDerivAt_const _ 0
  have hcross : 0 < Link.planeCross (deriv crossingLoop (1 / 4) 0, deriv crossingLoop (1 / 4) 1)
      (deriv (meridian η) (3 / 4) 0, deriv (meridian η) (3 / 4) 1) := by
    rw [dQ0, dQ1, dm0, dm1, Link.planeCross]
    have := Real.pi_pos; have := hη.1
    nlinarith [mul_pos (mul_pos Real.pi_pos Real.pi_pos) hη.1]
  have := linkingNumber_eq_sum_underSign h (ι := Unit) (fun _ => 1 / 4) (fun _ => 3 / 4)
    (fun _ => by norm_num) (fun _ _ _ => rfl)
    (fun _ => by
      simp only [crossingLoop, meridian, modelPoint_zero, modelPoint_one, s14, c14, c34, hz]
      simp)
    (fun _ => by
      simp only [crossingLoop, meridian, modelPoint_two, s34]
      linarith [hη.1])
    (fun _ a e0 e1 => by
      obtain ⟨k, hk⟩ := (Real.sin_eq_one_iff).1 (hshadow a _ e0 e1).1
      exact ⟨k, mul_left_cancel₀ (mul_ne_zero two_ne_zero Real.pi_ne_zero) (by linarith)⟩)
    (fun a b e0 e1 hlt => by
      obtain ⟨-, hb⟩ := hshadow a b e0 e1
      simp [crossingLoop, meridian] at hlt
      have hs := Real.sin_sq_add_cos_sq (2 * π * b)
      rw [hb] at hs
      have hsb : Real.sin (2 * π * b) = -1 :=
        (sq_eq_one_iff.1 (by linarith : Real.sin (2 * π * b) ^ 2 = 1)).resolve_left fun h' => by
          rw [h'] at hlt; linarith [hη.1]
      obtain ⟨k, hk⟩ := Real.sin_eq_neg_one_iff.1 hsb
      exact ⟨(), k - 1, mul_left_cancel₀ (mul_ne_zero two_ne_zero Real.pi_ne_zero)
        (by push_cast; linarith)⟩)
    (fun _ => hcross.ne')
  rw [← linkingNumber_cast h, this, Finset.univ_unique, Finset.sum_singleton, if_pos hcross]
  simp

variable {φ : E3 → E3} {K : Set (TangentBundle (𝓡 3) E3)} {L : FramedLink (𝓡 3) E3}

/-- A small meridian of the lower strand links the component through it, and no other. -/
theorem eventually_gaussLinkingIntegral_meridian
    (hφ : IsPositiveEmbedding (standardOrientation 3) φ) (h : AgreesWith φ K crossingModel L)
    {iu : Fin L.numComponents} {εu : ℤˣ}
    (hu : IsArcWinding L ((⟨φ, hφ.1.continuous⟩ : C(E3, E3)).comp underArc) iu εu) :
    ∀ᶠ η in 𝓝[>] (0 : ℝ), ∀ i, AreDisjointLoops (L.curve i) (φ ∘ meridian η) ∧
      gaussLinkingIntegral (L.curve i) (φ ∘ meridian η) =
        ((Pi.single iu (εu : ℤ) : Fin L.numComponents → ℤ) i : ℤ) := by
  let α : C(ℝ, E3) := (⟨φ, hφ.1.continuous⟩ : C(E3, E3)).comp underArc
  have hα : ∀ u, α u = φ (underArc u) := fun _ => rfl
  have hs := contDiff_of_isPositiveEmbedding hφ
  -- only the lower strand comes near the centre
  let W : Set E3 := modelBox ∩ {p | |p 2| < bend (p 0 ^ 2)}
  have hW : IsOpen W := isOpen_modelBox.inter (isOpen_lt
    (show Continuous fun p : E3 => p 2 by fun_prop).abs
    (show Continuous fun p : E3 => bend (p 0 ^ 2) by fun_prop))
  have hLW : ∀ x ∈ L.image, x ∈ φ '' W → x ∈ α '' Ioo 0 1 := by
    rintro _ hx ⟨p, ⟨hbox, hp⟩, rfl⟩
    have hpW : p ∈ overArc '' Ioo 0 1 ∪ underArc '' Ioo 0 1 :=
      crossingModel_inter_modelBox ▸ ⟨mem_piece_of_mem hφ h hbox hx, hbox⟩
    rcases hpW with ⟨u, -, rfl⟩ | ⟨u, hu', rfl⟩
    · simp [overArc, abs_of_nonneg (bend_nonneg _)] at hp
    · exact ⟨u, hu', rfl⟩
  have hrest : ∀ t ∈ Icc (1 / 3 : ℝ) (7 / 6), crossingLoop t ≠ 0 := by
    intro t ht e
    have e0 := congrArg (· 0) e; have e1 := congrArg (· 1) e
    simp [crossingLoop] at e0 e1
    have hs2 := Real.sin_sq_add_cos_sq (2 * π * t)
    rw [e1] at hs2
    have hsin : Real.sin (2 * π * t) = -1 := by
      rcases sq_eq_one_iff.1 (by linarith : Real.sin (2 * π * t) ^ 2 = 1) with h' | h'
      · obtain ⟨k, hk⟩ := Real.sin_eq_one_iff.1 h'
        have hk' : (1 / 4 : ℝ) + k = t :=
          mul_left_cancel₀ (mul_ne_zero two_ne_zero Real.pi_ne_zero) (by linarith)
        have h1 : (0 : ℝ) < k := by linarith [ht.1]
        have h2 : (k : ℝ) < 1 := by linarith [ht.2]
        norm_cast at h1 h2
        omega
      · exact h'
    rw [hsin] at e0
    norm_num at e0
  let C : Set E3 := (L.image \ φ '' W) ∪ (φ ∘ crossingLoop) '' Icc (1 / 3) (7 / 6)
  have hC : IsCompact C := ((FramedLink.isCompact_image L).diff (hφ.1.isOpenMap _ hW)).union
    (isCompact_Icc.image (hφ.1.continuous.comp contDiff_crossingLoop.continuous))
  have h0W : (0 : E3) ∈ W := ⟨by simp [modelBox], by simpa using bend_pos (by norm_num)⟩
  have h0C : φ 0 ∉ C := by
    rintro (⟨-, hn⟩ | ⟨t, ht, e⟩)
    · exact hn ⟨0, h0W, rfl⟩
    · exact hrest t ht (hφ.1.injective e)
  obtain ⟨r, hr, hball⟩ := Metric.nhds_basis_closedBall.mem_iff.1
    (hC.isClosed.isOpen_compl.mem_nhds h0C)
  have hsmall : ∀ᶠ η in 𝓝 (0 : ℝ), ∀ t ∈ Icc (0 : ℝ) 1, ‖φ (meridian η t) - φ 0‖ < r / 2 := by
    refine isCompact_Icc.eventually_forall_of_forall_eventually fun t _ => ?_
    have hc : Continuous fun z : ℝ × ℝ => ‖φ (meridian z.1 z.2) - φ 0‖ := by
      have : Continuous fun z : ℝ × ℝ => meridian z.1 z.2 := by
        unfold meridian; exact continuous_modelPoint (by fun_prop) continuous_const (by fun_prop)
      exact ((hφ.1.continuous.comp this).sub continuous_const).norm
    exact (hc.continuousAt (x := (0, t))).eventually (Iio_mem_nhds (by
      simpa [meridian, show modelPoint 0 0 0 = (0 : E3) by ext i; fin_cases i <;> rfl]
        using half_pos hr))
  filter_upwards [nhdsWithin_le_nhds hsmall, Ioo_mem_nhdsGT one_pos] with η hη₁ hη i
  have hm : ∀ t, ‖φ (meridian η t) - φ 0‖ ≤ r / 2 := fun t => by
    obtain ⟨t', ht', e⟩ := (periodic_meridian η).exists_mem_Ico₀ one_pos t
    rw [e]; exact (hη₁ t' (Ico_subset_Icc_self ht')).le
  have hmc : ContDiff ℝ 1 (φ ∘ meridian η) := (hs.of_le (by simp)).comp (contDiff_meridian η)
  have hmp : Function.Periodic (φ ∘ meridian η) 1 := (periodic_meridian η).comp φ
  obtain ⟨Λ, hΛ, heΛ⟩ := exists_log_gaussPhase hmc hmp hr hm
  have hout : ∀ x ∈ C, r ≤ ‖x - φ 0‖ := fun x hx => by
    by_contra hlt
    exact hball (Metric.mem_closedBall.2 (by rw [dist_eq_norm]; exact (not_le.1 hlt).le)) hx
  have hLmer : ∀ s t, L.curve i s ≠ (φ ∘ meridian η) t := fun s t e => by
    have hx : φ (meridian η t) ∈ L.image := L.image_eq_iUnion ▸ mem_iUnion.2 ⟨i, s, e⟩
    have hin : φ (meridian η t) ∈ φ '' W := by
      by_contra hn
      linarith [hout _ (.inl ⟨hx, hn⟩), hm t]
    obtain ⟨u, -, eu⟩ := hLW _ hx hin
    have e' := hφ.1.injective eu
    have e0 := congrArg (· 0) e'; have e2 := congrArg (· 2) e'
    simp [underArc, meridian, hη.1.ne'] at e0 e2
    nlinarith [Real.sin_sq_add_cos_sq (2 * π * t)]
  have hd : AreDisjointLoops (L.curve i) (φ ∘ meridian η) :=
    ⟨(contDiff_curve L i).of_le (by simp), hmc, L.periodic_curve i, hmp, hLmer⟩
  refine ⟨hd, ?_⟩
  -- the excess along the lower strand is the linking number with the closed curve
  obtain ⟨hQm, hQ1⟩ := gaussLinkingIntegral_crossingLoop hη
  have hQ : AreDisjointLoops (φ ∘ meridian η) (φ ∘ crossingLoop) := ⟨hmc,
    (hs.of_le (by simp)).comp contDiff_crossingLoop, hmp, periodic_crossingLoop.comp φ,
    fun a b e => hQm.apply_ne b a (hφ.1.injective e).symm⟩
  obtain ⟨θ, hθ, eθ, pθ⟩ := hasLogShift_gaussPhase hQ
  have hlk : linkingNumber hQ = 1 := linkingNumber_eq_of_eq_intCast _ (by
    rw [gaussLinkingIntegral_comm hQ.symm, gaussLinkingIntegral_comp_chart hφ hQm, hQ1,
      Int.cast_one])
  let time : ℝ → ℝ := fun u => Real.arccos ((1 - 2 * u) / 2) / (2 * π)
  have htime : ∀ u ∈ Icc (0 : ℝ) 1, crossingLoop (time u) = underArc u := by
    intro u hu'
    have e : 2 * π * time u = Real.arccos ((1 - 2 * u) / 2) := by
      simp only [time]; field_simp
    have h₁ : (-1 : ℝ) ≤ (1 - 2 * u) / 2 := by linarith [hu'.2]
    have h₂ : (1 - 2 * u) / 2 ≤ (1 : ℝ) := by linarith [hu'.1]
    simp only [crossingLoop, e, Real.cos_arccos h₁ h₂, Real.sin_arccos]
    have hsq : (4 / 5 : ℝ) ≤ √(1 - ((1 - 2 * u) / 2) ^ 2) :=
      (Real.le_sqrt' (by norm_num)).2 (by nlinarith [hu'.1, hu'.2])
    rw [Real.smoothTransition.zero_of_nonpos (by linarith)]
    ext j; fin_cases j <;> simp [underArc]; ring
  have ht0 : time 0 = 1 / 6 := by
    simp only [time, mul_zero, sub_zero]
    rw [← Real.cos_pi_div_three, Real.arccos_cos (by positivity) (by linarith [Real.pi_pos])]
    field_simp; norm_num
  have ht1 : time 1 = 1 / 3 := by
    simp only [time]
    rw [show ((1 : ℝ) - 2 * 1) / 2 = -(1 / 2) by norm_num, Real.arccos_neg,
      ← Real.cos_pi_div_three, Real.arccos_cos (by positivity) (by linarith [Real.pi_pos])]
    field_simp; norm_num
  have hq : φ (crossingLoop (7 / 6)) = α 0 ∧ φ (crossingLoop (1 / 3)) = α 1 := by
    rw [hα, hα, ← htime 0 (by simp), ← htime 1 (by simp), ht0, ht1]
    exact ⟨by rw [show (7 / 6 : ℝ) = 1 / 6 + 1 by norm_num, periodic_crossingLoop], rfl⟩
  have hconst := eqOn_const_of_exp_eq (c := 1) (isPreconnected_Icc (a := (1 / 3 : ℝ)) (b := 7 / 6))
    (hθ.continuousOn.sub (hΛ.comp ((hφ.1.continuous.comp contDiff_crossingLoop.continuous)
      ).continuousOn fun t ht => hout _ (.inr (mem_image_of_mem _ ht))))
    (fun t ht => by
      rw [Pi.sub_apply, Complex.exp_sub, eθ, Function.comp_apply,
        heΛ _ (hout _ (.inr (mem_image_of_mem _ ht))), div_self (gaussPhase_ne_zero _ _)])
    _ (by norm_num : (7 / 6 : ℝ) ∈ Icc (1 / 3 : ℝ) (7 / 6)) _
    (by norm_num : (1 / 3 : ℝ) ∈ Icc (1 / 3 : ℝ) (7 / 6))
  have hlift := pθ (1 / 6)
  rw [show (1 / 6 : ℝ) + 1 = 7 / 6 by norm_num, hlk] at hlift
  simp only [Pi.sub_apply, Function.comp_apply, hq.1, hq.2] at hconst
  have hsubC : L.image \ α '' Ioo 0 1 ⊆ {x | r ≤ ‖x - φ 0‖} := fun x hx =>
    hout x (.inl ⟨hx.1, fun hW' => hx.2 (hLW x hx.1 hW')⟩)
  have hk := hu (h := gaussPhase (φ ∘ meridian η)) (μ := fun u => θ (time u)) (j := 1)
    (hΛ.mono hsubC) (fun x hx => heΛ x (hsubC hx))
    (hθ.comp ((Real.continuous_arccos.comp (by fun_prop)).div_const _)).continuousOn
    (fun u hu' => (eθ (time u)).trans (by
      show gaussPhase _ (φ (crossingLoop (time u))) = _
      rw [htime u hu']
      rfl))
    (by
      simp only [ht0, ht1]
      push_cast at hlift ⊢
      linear_combination hlift - hconst)
    (fun i => linkingNumber (γ := φ ∘ meridian η) (δ := L.curve i)
      ⟨hmc, (contDiff_curve L i).of_le (by simp), hmp, L.periodic_curve i, fun a b e => by
        have hx : φ (meridian η a) ∈ L.image := L.image_eq_iUnion ▸ mem_iUnion.2 ⟨i, b, e.symm⟩
        have hin : φ (meridian η a) ∈ φ '' W := by
          by_contra hn
          linarith [hout _ (.inl ⟨hx, hn⟩), hm a]
        obtain ⟨u, -, eu⟩ := hLW _ hx hin
        have e' := hφ.1.injective eu
        have e0 := congrArg (· 0) e'; have e2 := congrArg (· 2) e'
        simp [underArc, meridian, hη.1.ne'] at e0 e2
        nlinarith [Real.sin_sq_add_cos_sq (2 * π * a)]⟩)
    fun i => hasLogShift_gaussPhase _
  have hi := congrFun hk i
  rw [mul_one] at hi
  rw [← hi, linkingNumber_cast, gaussLinkingIntegral_comm hd]

/-- The loop along the upper strand and back along the square below it. -/
def traceLoop (t : ℝ) : E3 :=
  modelPoint (-(3 / 4) * Real.cos (2 * π * t)) 0
    (if 0 ≤ Real.sin (2 * π * t) then bend ((3 / 4 * Real.cos (2 * π * t)) ^ 2) else 0)

/-- The vertical plane region under the upper strand, without the points just above the lower
strand. -/
def traceRegion (ρ : ℝ) : Set E3 :=
  {q | q 1 = 0 ∧ |q 0| ≤ 3 / 4 ∧ -(1 / 16) ≤ q 2 ∧ q 2 ≤ bend (q 0 ^ 2) ∧
    (q 2 ≤ 0 ∨ ρ ≤ |q 0| ∨ ρ ≤ q 2)}

lemma isCompact_traceRegion (ρ : ℝ) : IsCompact (traceRegion ρ) := by
  have h0 : Continuous fun q : E3 => q 0 := by fun_prop
  have h1 : Continuous fun q : E3 => q 1 := by fun_prop
  have h2 : Continuous fun q : E3 => q 2 := by fun_prop
  refine Metric.isCompact_of_isClosed_isBounded
    ((isClosed_eq h1 continuous_const).inter ((isClosed_le h0.abs continuous_const).inter
      ((isClosed_le continuous_const h2).inter ((isClosed_le h2
        (continuous_bend.comp (h0.pow 2))).inter ((isClosed_le h2 continuous_const).union
          ((isClosed_le continuous_const h0.abs).union (isClosed_le continuous_const h2)))))))
    ((Metric.isBounded_closedBall (x := (0 : E3)) (r := 1)).subset fun q hq => ?_)
  rw [Metric.mem_closedBall, dist_zero_right, EuclideanSpace.norm_eq,
    Real.sqrt_le_left zero_le_one, Fin.sum_univ_three]
  obtain ⟨e1, e0, l2, u2, -⟩ := hq
  simp only [Real.norm_eq_abs, sq_abs, e1]
  nlinarith [sq_abs (q 0), abs_nonneg (q 0), bend_le (q 0 ^ 2)]

lemma mem_traceRegion {η a x z t : ℝ} (hη : 0 < η) (hη' : η ≤ 1 / 16)
    (hbend : ∀ x, |x| ≤ η → η ≤ bend (x ^ 2)) (ha : a ∈ Icc η (3 / 4))
    (hx : x = -a * Real.cos (2 * π * t))
    (hup : 0 ≤ Real.sin (2 * π * t) → z ≤ bend (x ^ 2) ∧
      min η (bend (x ^ 2)) * Real.sin (2 * π * t) ≤ z)
    (hdown : Real.sin (2 * π * t) < 0 → -η ≤ z ∧ z ≤ 0) :
    modelPoint x 0 z ∈ traceRegion (η / 8) := by
  subst hx
  have hc := Real.abs_cos_le_one (2 * π * t)
  have ha0 : 0 < a := hη.trans_le ha.1
  have hx : |-a * Real.cos (2 * π * t)| = a * |Real.cos (2 * π * t)| := by
    rw [abs_mul, abs_neg, abs_of_pos ha0]
  refine ⟨rfl, ?_, ?_⟩
  · simp only [modelPoint_zero, hx]; nlinarith [ha.2, abs_nonneg (Real.cos (2 * π * t))]
  simp only [modelPoint_zero, modelPoint_two]
  rcases lt_or_ge (Real.sin (2 * π * t)) 0 with hs | hs
  · obtain ⟨h₁, h₂⟩ := hdown hs
    exact ⟨by linarith, h₂.trans (bend_nonneg _), .inl h₂⟩
  · obtain ⟨h₁, h₂⟩ := hup hs
    have hz : 0 ≤ z := le_trans (mul_nonneg (le_min hη.le (bend_nonneg _)) hs) h₂
    refine ⟨by linarith, h₁, ?_⟩
    by_contra hno
    push Not at hno
    obtain ⟨-, hsmall, hlow⟩ := hno
    rw [hx] at hsmall
    have hcos : |Real.cos (2 * π * t)| < 1 / 8 := by
      nlinarith [ha.1, abs_nonneg (Real.cos (2 * π * t))]
    have hsin : 1 / 2 ≤ Real.sin (2 * π * t) := by
      nlinarith [Real.sin_sq_add_cos_sq (2 * π * t), sq_abs (Real.cos (2 * π * t)),
        abs_nonneg (Real.cos (2 * π * t))]
    rw [min_eq_left (hbend _ (by rw [hx]; nlinarith [abs_nonneg (Real.cos (2 * π * t))]))] at h₂
    nlinarith

/-- Off the lower strand the meridian and the loop along the upper strand wind equally. -/
theorem hasLogShift_traceLoop (hφ : Continuous φ) {η : ℝ} (hη : 0 < η) (hη' : η ≤ 1 / 16)
    (hbend : ∀ x, |x| ≤ η → η ≤ bend (x ^ 2)) {h : E3 → ℂ}
    (hh : ContinuousOn h (φ '' traceRegion (η / 8))) (h0 : ∀ x ∈ φ '' traceRegion (η / 8), h x ≠ 0)
    {m : ℤ} (hm : HasLogShift (fun t => h (φ (meridian η t))) m) :
    HasLogShift (fun t => h (φ (traceLoop t))) m := by
  let c : ℝ → ℝ := fun s => max 0 (min s 1)
  have hc : Continuous c := by fun_prop
  have hc0 : ∀ s, 0 ≤ c s := fun s => le_max_left _ _
  have hc1 : ∀ s, c s ≤ 1 := fun s => max_le zero_le_one (min_le_right _ _)
  let sn : ℝ → ℝ := fun t => Real.sin (2 * π * t)
  let cs : ℝ → ℝ := fun t => Real.cos (2 * π * t)
  let χ : ℝ → ℝ := fun t => if 0 ≤ sn t then bend ((3 / 4 * cs t) ^ 2) else 0
  have hχ : Continuous χ := Continuous.if_le (by fun_prop) continuous_const continuous_const
    (by fun_prop) fun t ht => bend_eq_zero (by
      have := Real.sin_sq_add_cos_sq (2 * π * t)
      simp only [sn, cs] at ht ⊢
      rw [← ht] at this
      nlinarith)
  have move : ∀ P : ℝ → ℝ → E3, Continuous (Function.uncurry P) →
      (∀ s, Function.Periodic (P s) 1) → (∀ s t, P s t ∈ traceRegion (η / 8)) → ∀ {a : ℝ},
      HasLogShift (fun t => h (φ (P a t))) m → ∀ b, HasLogShift (fun t => h (φ (P b t))) m :=
    fun P hP hper hmem _ ha b =>
      hasLogShift_of_homotopy (F := fun s t => h (φ (P s t)))
        (hh.comp_continuous (hφ.comp hP) fun z => mem_image_of_mem φ (hmem z.1 z.2))
        (fun s t => by simp [hper s t]) (fun s t => h0 _ (mem_image_of_mem φ (hmem s t))) ha b
  have per : ∀ t, sn (t + 1) = sn t ∧ cs (t + 1) = cs t := fun t => by simp [sn, cs, mul_add]
  have hsn : ∀ t, sn t ≤ 1 := fun t => Real.sin_le_one _
  -- flatten the meridian, widen it and follow the strand
  have h₁ := move (fun s t => modelPoint (-η * cs t) 0
      ((1 - c s) * (bend ((-η * cs t) ^ 2) * max (sn t) 0) + c s * (η * sn t)))
    (continuous_modelPoint (by fun_prop) continuous_const (by fun_prop))
    (fun s t => by simp [per t])
    (fun s t => mem_traceRegion hη hη' hbend ⟨le_rfl, by linarith⟩ rfl (fun hs => by
        have hb := hbend (-η * cs t) (by
          rw [abs_mul, abs_neg, abs_of_pos hη]
          exact mul_le_of_le_one_right hη.le (Real.abs_cos_le_one _))
        have := hsn t
        rw [max_eq_left hs, min_eq_left hb]
        constructor <;>
          nlinarith [hc0 s, hc1 s, mul_le_mul_of_nonneg_right hb hs,
            mul_le_of_le_one_right (bend_nonneg ((-η * cs t) ^ 2)) (hsn t)])
      fun hs => by
        have : -1 ≤ sn t := Real.neg_one_le_sin _
        have hs' : sn t < 0 := hs
        rw [max_eq_right hs'.le]
        simp only [mul_zero, zero_add]
        constructor <;> nlinarith [mul_nonneg (mul_nonneg (hc0 s) hη.le) (neg_nonneg.2 hs'.le),
          mul_nonneg (mul_nonneg (hc0 s) hη.le) (neg_le_iff_add_nonneg.1 this),
          mul_le_mul_of_nonneg_right (hc1 s) hη.le])
    (a := 1) (hm.congr fun t => by simp [meridian, c, sn, cs])
  have h₂ := move (fun s t => modelPoint (-(η + c s * (3 / 4 - η)) * cs t) 0
      (bend ((-(η + c s * (3 / 4 - η)) * cs t) ^ 2) * max (sn t) 0))
    (continuous_modelPoint (by fun_prop) continuous_const (by fun_prop))
    (fun s t => by simp [per t])
    (fun s t => mem_traceRegion hη hη' hbend (a := η + c s * (3 / 4 - η))
      ⟨by nlinarith [hc0 s], by nlinarith [hc1 s]⟩ rfl (fun hs => by
        rw [max_eq_left hs]
        exact ⟨mul_le_of_le_one_right (bend_nonneg _) (hsn t),
          mul_le_mul_of_nonneg_right (min_le_right _ _) hs⟩)
      fun hs => by rw [max_eq_right hs.le, mul_zero]; exact ⟨by linarith, le_rfl⟩)
    (a := 0) ((h₁ 0).congr fun t => by simp [c])
  have h₃ := move (fun s t => modelPoint (-(3 / 4) * cs t) 0
      ((1 - c s) * (bend ((-(3 / 4) * cs t) ^ 2) * max (sn t) 0) + c s * χ t))
    (continuous_modelPoint (by fun_prop) continuous_const (by fun_prop))
    (fun s t => by simp [χ, per t])
    (fun s t => mem_traceRegion hη hη' hbend ⟨by linarith, le_rfl⟩ rfl (fun hs => by
        have hb := bend_nonneg ((-(3 / 4) * cs t) ^ 2)
        rw [max_eq_left hs, show χ t = bend ((-(3 / 4) * cs t) ^ 2) by
          simp only [χ, sn] at hs ⊢; rw [if_pos hs]; ring_nf]
        constructor <;>
          nlinarith [hc0 s, hc1 s, mul_le_of_le_one_right hb (hsn t),
            mul_le_mul_of_nonneg_right (min_le_right η (bend ((-(3 / 4) * cs t) ^ 2))) hs])
      fun hs => by
        rw [max_eq_right hs.le, show χ t = 0 from if_neg (not_le.2 hs)]
        simp [hη.le])
    (a := 0) ((h₂ 1).congr fun t => by simp [c])
  exact (h₃ 1).congr fun t => by simp [traceLoop, c, χ, sn, cs]

end Canon.Skein.LinkingForm

end
