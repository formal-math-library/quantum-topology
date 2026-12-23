import Canon.Other.Proofs.Lemmas.Analysis.HalfDiscMap
import Canon.Other.Proofs.Lemmas.Skein.GoodPosition.LevelShift
import Canon.Other.Proofs.Lemmas.Topology.Plane.CollarImage
import Canon.Other.Proofs.Lemmas.Topology.Plane.DiscArcs
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Topology.Order.Compact

/-!
# Pushing a compact set in a disc to an arc of its boundary

A compact set of the plane, meeting the frontier of the image of the disc under a homeomorphism in a
given arc only, has its part in the open image carried by a diffeotopy of compact support there into
any given neighbourhood of the arc: by a conformal map onto the upper half plane, where it is
first squeezed along the line and then lowered.

## Main results

* `Canon.Skein.exists_push_toward_arc`
-/

noncomputable section

open Set Metric Function Complex Filter Topology
open scoped ContDiff ComplexConjugate

namespace Canon.Skein

/-- The inverse of `lineToCircle P`. -/
def circleToLine (P z : ℂ) : ℂ := I * (P + z) / (P - z)

variable {P : ℂ}

lemma im_circleToLine (P z : ℂ) :
    (circleToLine P z).im = (normSq P - normSq z) / normSq (P - z) := by
  simp only [circleToLine, div_im, mul_re, mul_im, I_re, I_im, add_re, add_im, sub_re, sub_im,
    normSq_apply]
  ring

lemma lineToCircle_circleToLine (hP : ‖P‖ = 1) {z : ℂ} (hz : z ≠ P) :
    lineToCircle P (circleToLine P z) = z := by
  have hd : P - z ≠ 0 := sub_ne_zero.2 hz.symm
  have hP0 : P ≠ 0 := fun h => by simp [h] at hP
  have h2 : circleToLine P z + I = 2 * I * P / (P - z) := by
    rw [circleToLine, eq_div_iff hd]
    field_simp
    ring
  have h3 : circleToLine P z - I = 2 * I * z / (P - z) := by
    rw [circleToLine, eq_div_iff hd]
    field_simp
    ring
  rw [lineToCircle, h2, h3]
  field_simp

lemma circleToLine_lineToCircle (hP : ‖P‖ = 1) {u : ℂ} (hu : 0 ≤ u.im) :
    circleToLine P (lineToCircle P u) = u := by
  have hP0 : P ≠ 0 := fun h => by simp [h] at hP
  have h := add_I_ne_zero hu
  rw [circleToLine, lineToCircle]
  field_simp
  ring

lemma continuousAt_circleToLine {z : ℂ} (hz : z ≠ P) : ContinuousAt (circleToLine P) z :=
  (continuousAt_const.mul (continuousAt_const.add continuousAt_id)).div
    (continuousAt_const.sub continuousAt_id) (sub_ne_zero.2 hz.symm)

lemma contDiffAt_circleToLine {z : ℂ} (hz : z ≠ P) : ContDiffAt ℝ ∞ (circleToLine P) z :=
  (contDiffAt_const.mul (contDiffAt_const.add contDiffAt_id)).mul
    ((contDiffAt_const.sub contDiffAt_id).inv (sub_ne_zero.2 hz.symm))

namespace LevelShift

/-- A shift squeezing a given interval about `c` into a given neighbourhood of `c`. -/
lemma exists_squeeze (c R : ℝ) {η : ℝ} (hR : 0 < R) (hη : 0 < η) :
    ∃ σ : LevelShift, ∀ x, |x - c| ≤ R → |σ.toFun x - c| < η := by
  set ε := min (1 / 2) (η / (2 * R)) with hεdef
  have hε : 0 < ε := lt_min (by norm_num) (by positivity)
  have hε1 : ε ≤ 1 / 2 := min_le_left _ _
  set θ := Real.smoothTransition
  have hθ : ContDiff ℝ ∞ θ := Real.smoothTransition.contDiff
  set k : ℝ → ℝ := fun x => ε + (1 - ε) * θ ((x - c) ^ 2 - R ^ 2)
  refine ⟨⟨fun x => c + (x - c) * k x, c - (R + 1), c + (R + 1), ?_, fun x => ?_,
    fun x hx => ?_⟩, fun x hx => ?_⟩
  · exact contDiff_const.add ((contDiff_id.sub contDiff_const).mul (contDiff_const.add
      (contDiff_const.mul (hθ.comp (by fun_prop)))))
  · have hd : HasDerivAt k ((1 - ε) * (deriv θ ((x - c) ^ 2 - R ^ 2) * (2 * (x - c)))) x := by
      refine HasDerivAt.const_add ε (HasDerivAt.const_mul (1 - ε) ?_)
      refine ((hθ.differentiable (by simp)) _).hasDerivAt.comp x ?_
      simpa using (((hasDerivAt_id x).sub_const c).pow 2).sub_const (R ^ 2)
    rw [((((hasDerivAt_id' x).sub_const c).fun_mul hd).const_add c).deriv]
    have hθ' : 0 ≤ deriv θ ((x - c) ^ 2 - R ^ 2) :=
      Real.smoothTransition.monotone.deriv_nonneg
    have hk : ε ≤ k x := le_add_of_nonneg_right
      (mul_nonneg (by linarith) (Real.smoothTransition.nonneg _))
    have : 0 ≤ (x - c) * ((1 - ε) * (deriv θ ((x - c) ^ 2 - R ^ 2) * (2 * (x - c)))) := by
      rw [show (x - c) * ((1 - ε) * (deriv θ ((x - c) ^ 2 - R ^ 2) * (2 * (x - c)))) =
        2 * (1 - ε) * deriv θ ((x - c) ^ 2 - R ^ 2) * (x - c) ^ 2 by ring]
      exact mul_nonneg (mul_nonneg (by linarith) hθ') (sq_nonneg _)
    linarith
  · have h : R + 1 < |x - c| := by
      rw [lt_abs]
      simp only [mem_Icc, not_and_or, not_le] at hx
      rcases hx with h | h
      · exact .inr (by linarith)
      · exact .inl (by linarith)
    have : 1 ≤ (x - c) ^ 2 - R ^ 2 := by nlinarith [sq_abs (x - c)]
    simp [k, θ, Real.smoothTransition.one_of_one_le this]
  · have : (x - c) ^ 2 - R ^ 2 ≤ 0 := by nlinarith [sq_abs (x - c), abs_nonneg (x - c)]
    have hεR : ε * R ≤ η / 2 := by
      calc ε * R ≤ η / (2 * R) * R := mul_le_mul_of_nonneg_right (min_le_right _ _) hR.le
        _ = η / 2 := by field_simp
    simp only [k, θ, Real.smoothTransition.zero_of_nonpos this, mul_zero, add_zero,
      add_sub_cancel_left, abs_mul, abs_of_pos hε]
    nlinarith [mul_le_mul_of_nonneg_right hx hε.le]

end LevelShift

/-- The motion along the first axis by the part `s` of a shift, weighted by the second place. -/
def blendShift (σ : LevelShift) (φ : ℝ → ℝ) (s : ℝ) (p : ℝ × ℝ) : ℝ × ℝ :=
  ((1 - Real.smoothTransition s * φ p.2) * p.1 + Real.smoothTransition s * φ p.2 * σ.toFun p.1, p.2)

section blendShift

variable {σ : LevelShift} {φ : ℝ → ℝ} (hφ : ContDiff ℝ ∞ φ) (hφI : ∀ t, φ t ∈ Icc (0 : ℝ) 1)

include hφ in
lemma contDiff_blendShift (σ : LevelShift) :
    ContDiff ℝ ∞ fun z : ℝ × ℝ × ℝ => blendShift σ φ z.1 z.2 := by
  have hw : ContDiff ℝ ∞ fun z : ℝ × ℝ × ℝ => Real.smoothTransition z.1 * φ z.2.2 :=
    (Real.smoothTransition.contDiff.comp contDiff_fst).mul
        (hφ.comp (contDiff_snd.comp contDiff_snd))
  exact (((contDiff_const.sub hw).mul (contDiff_fst.comp contDiff_snd)).add
    (hw.mul (σ.contDiff.comp (contDiff_fst.comp contDiff_snd)))).prodMk
      (contDiff_snd.comp contDiff_snd)

include hφI in
lemma bijective_blendShift (s : ℝ) : Bijective (blendShift σ φ s) := by
  have hl : ∀ t, Real.smoothTransition s * φ t ∈ Icc (0 : ℝ) 1 := fun t =>
    ⟨mul_nonneg (Real.smoothTransition.nonneg _) (hφI t).1,
      mul_le_one₀ (Real.smoothTransition.le_one _) (hφI t).1 (hφI t).2⟩
  have e : ∀ t x, (LevelShift.refl.interpolate σ _ (hl t)).toFun x =
      (blendShift σ φ s (x, t)).1 := fun t x => rfl
  refine ⟨fun p q h => ?_, fun q => ?_⟩
  · have h2 : (blendShift σ φ s p).2 = (blendShift σ φ s q).2 := congrArg Prod.snd h
    change p.2 = q.2 at h2
    have h1 := congrArg Prod.fst h
    rw [← e p.2 p.1, show q = (q.1, p.2) by rw [h2], ← e p.2 q.1] at h1
    exact Prod.ext ((LevelShift.refl.interpolate σ _ (hl p.2)).strictMono.injective h1) h2
  · obtain ⟨x, hx⟩ := (LevelShift.refl.interpolate σ _ (hl q.2)).surjective q.1
    exact ⟨(x, q.2), Prod.ext ((e q.2 x).symm.trans hx) rfl⟩

include hφ hφI in
lemma bijective_fderiv_blendShift (s : ℝ) (p : ℝ × ℝ) :
    Bijective (fderiv ℝ (blendShift σ φ s) p) := by
  have hl : Real.smoothTransition s * φ p.2 ∈ Icc (0 : ℝ) 1 :=
    ⟨mul_nonneg (Real.smoothTransition.nonneg _) (hφI _).1,
      mul_le_one₀ (Real.smoothTransition.le_one _) (hφI _).1 (hφI _).2⟩
  have hd : DifferentiableAt ℝ (blendShift σ φ s) p :=
    (((contDiff_blendShift hφ σ).comp (contDiff_const.prodMk contDiff_id)).differentiable
      (by simp)) p
  set L := fderiv ℝ (blendShift σ φ s) p with hL
  have h2 : ∀ v, (L v).2 = v.2 := fun v => by
    have := (hasFDerivAt_snd (p := blendShift σ φ s p)).comp p hd.hasFDerivAt
    exact DFunLike.congr_fun (this.unique hasFDerivAt_snd) v
  set σ' := LevelShift.refl.interpolate σ _ hl
  have h1 : (L (1, 0)).1 = deriv σ'.toFun p.1 := by
    have := ((hasFDerivAt_fst (p := blendShift σ φ s p)).comp p hd.hasFDerivAt).comp_hasDerivAt
      (f := fun x => (x, p.2)) p.1 ((hasDerivAt_id' p.1).prodMk (hasDerivAt_const p.1 p.2))
    exact this.deriv.symm
  have hi : Injective L := (injective_iff_map_eq_zero _).2 fun v hv => by
    have hv2 : v.2 = 0 := by rw [← h2 v, hv]; rfl
    have e : v = v.1 • ((1 : ℝ), (0 : ℝ)) := by ext <;> simp [hv2]
    rw [e, map_smul] at hv
    have := congrArg Prod.fst hv
    simp [h1, (σ'.deriv_pos p.1).ne'] at this
    ext <;> simp [this, hv2]
  exact ⟨hi, LinearMap.surjective_of_injective (f := L.toLinearMap) hi⟩

end blendShift

/-- A smooth function with values between zero and one that is one on `[a, b]` and zero outside
`(a - 1, b + 1)`. -/
def intervalStep (a b t : ℝ) : ℝ :=
  Real.smoothTransition (t - a + 1) * Real.smoothTransition (b + 1 - t)

lemma contDiff_intervalStep (a b : ℝ) : ContDiff ℝ ∞ (intervalStep a b) :=
  (Real.smoothTransition.contDiff.comp (by fun_prop)).mul
    (Real.smoothTransition.contDiff.comp (by fun_prop))

lemma intervalStep_mem (a b t : ℝ) : intervalStep a b t ∈ Icc (0 : ℝ) 1 :=
  ⟨mul_nonneg (Real.smoothTransition.nonneg _) (Real.smoothTransition.nonneg _),
    mul_le_one₀ (Real.smoothTransition.le_one _) (Real.smoothTransition.nonneg _)
      (Real.smoothTransition.le_one _)⟩

lemma intervalStep_eq_one {a b t : ℝ} (h : t ∈ Icc a b) : intervalStep a b t = 1 := by
  rw [intervalStep, Real.smoothTransition.one_of_one_le (by linarith [h.1]),
    Real.smoothTransition.one_of_one_le (by linarith [h.2]), one_mul]

lemma intervalStep_eq_zero {a b t : ℝ} (h : t ∉ Icc (a - 1) (b + 1)) : intervalStep a b t = 0 := by
  simp only [mem_Icc, not_and_or, not_le] at h
  rcases h with h | h
  · rw [intervalStep, Real.smoothTransition.zero_of_nonpos (by linarith), zero_mul]
  · rw [intervalStep, Real.smoothTransition.zero_of_nonpos (by linarith : b + 1 - t ≤ 0), mul_zero]

/-- The place `x + i eᵗ` in the upper half plane. -/
def logPoint (p : ℝ × ℝ) : ℂ := ⟨p.1, Real.exp p.2⟩

lemma im_logPoint_pos (p : ℝ × ℝ) : 0 < (logPoint p).im := Real.exp_pos _

lemma contDiff_logPoint : ContDiff ℝ ∞ logPoint := by
  have e : logPoint = fun p => Complex.equivRealProdCLM.symm (p.1, Real.exp p.2) :=
    funext fun p => Complex.ext (by simp [logPoint]) (by simp [logPoint])
  rw [e]
  exact Complex.equivRealProdCLM.symm.contDiff.comp
    (contDiff_fst.prodMk (Real.contDiff_exp.comp contDiff_snd))

/-- The image of the open disc under a homeomorphism of the plane is a Jordan domain. -/
lemma isJordanDomain_image_ball (Φ : ℂ ≃ₜ ℂ) : IsJordanDomain (Φ '' ball 0 1) where
  isOpen := Φ.isOpenMap _ isOpen_ball
  isConnected := (isConnected_ball zero_lt_one).image _ Φ.continuous.continuousOn
  isBounded := ((isCompact_closedBall (0 : ℂ) 1).image Φ.continuous).isBounded.subset
    (image_mono ball_subset_closedBall)
  hasLogOn f hf h0 := by
    obtain ⟨θ, hθ, he⟩ := hasLogOn_of_convex (f := f ∘ Φ) (convex_ball (0 : ℂ) 1)
      (hf.continuousOn.comp Φ.continuous.continuousOn (mapsTo_image _ _))
      fun z hz => h0 _ (mem_image_of_mem _ hz)
    refine ⟨θ ∘ Φ.symm, hθ.comp Φ.symm.continuous.continuousOn fun x hx => ?_, fun x hx => ?_⟩
    all_goals obtain ⟨z, hz, rfl⟩ := hx
    · rwa [Φ.symm_apply_apply]
    · rw [comp_apply, Φ.symm_apply_apply, he z hz, comp_apply]
  exists_curve := ⟨fun z : Circle => Φ z, Φ.continuous.comp continuous_subtype_val,
    Φ.injective.comp Subtype.val_injective, by
      rw [← Φ.image_frontier, frontier_ball _ one_ne_zero, range_comp']
      exact congrArg (Φ '' ·) Subtype.range_coe.symm⟩

/-- A smooth parametrisation by the plane of the image of the open disc under a homeomorphism of
the plane, and a motion of compact support in it that carries the part in it of a compact set, which meets
the frontier only in the image of an arc, into a given neighbourhood of that arc. -/
theorem exists_push_toward_arc (Φ : ℂ ≃ₜ ℂ) {A K N : Set ℂ} (hA : A ⊆ sphere 0 1)
    (hAc : IsClosed A) (hAconn : IsConnected A) (hAne : A ≠ sphere 0 1) (hK : IsCompact K)
    (hKA : K ∩ Φ '' sphere 0 1 ⊆ Φ '' A) (hN : IsOpen N)
    (hAN : Φ '' A ⊆ N) :
    ∃ (ψ : ℝ × ℝ → ℂ) (g : ℝ → ℝ × ℝ → ℝ × ℝ) (C : Set (ℝ × ℝ)),
      IsOpenEmbedding ψ ∧ ContDiff ℝ ∞ ψ ∧ (∀ p, Bijective (fderiv ℝ ψ p)) ∧
      range ψ = Φ '' ball 0 1 ∧ ContDiff ℝ ∞ (fun z : ℝ × ℝ × ℝ => g z.1 z.2) ∧
      (∀ s, Bijective (g s)) ∧ (∀ s p, Bijective (fderiv ℝ (g s) p)) ∧ IsCompact C ∧
      (∀ s, ∀ p ∉ C, g s p = p) ∧ g 0 = id ∧ ∀ p, ψ p ∈ K → ψ (g 1 p) ∈ N := by
  have hball : IsJordanDomain (Φ '' ball (0 : ℂ) 1) := isJordanDomain_image_ball Φ
  obtain ⟨F, hFc, hFi, hFd, ⟨G, hG, hGm, hGF⟩, hFb, hFs, hFcl⟩ :=
    hball.exists_conformal_closedBall
  have hcl : closure (Φ '' ball (0 : ℂ) 1) = Φ '' closedBall 0 1 := by
    rw [← Φ.image_closure, closure_ball _ one_ne_zero]
  have hfr : frontier (Φ '' ball (0 : ℂ) 1) = Φ '' sphere 0 1 := by
    rw [← Φ.image_frontier, frontier_ball _ one_ne_zero]
  rw [hfr] at hFs
  rw [hcl] at hFcl
  -- the arc in the disc and a point of the circle off it
  set A' := sphere (0 : ℂ) 1 ∩ F ⁻¹' (Φ '' A) with hA'def
  have hFA' : F '' A' = Φ '' A := by
    rw [image_inter_preimage, hFs, inter_eq_right]
    exact image_mono hA
  have hA'c : IsCompact A' := (isCompact_sphere _ _).of_isClosed_subset
    ((hFc.mono sphere_subset_closedBall).preimage_isClosed_of_isClosed isClosed_sphere
      (Φ.isClosedMap _ hAc)) inter_subset_left
  have hinv : ContinuousOn (invFunOn F (closedBall 0 1)) (F '' closedBall 0 1) :=
    continuousOn_invFunOn_of_isCompact (isCompact_closedBall _ _) hFc hFi
  have hA'sub : A' ⊆ closedBall 0 1 := fun z hz => sphere_subset_closedBall hz.1
  have hA'inv : A' = invFunOn F (closedBall 0 1) '' (Φ '' A) := by
    rw [← hFA', ((hFi.leftInvOn_invFunOn).mono hA'sub).image_image]
  have hA'conn : IsConnected A' :=
    hA'inv ▸ (hAconn.image _ Φ.continuous.continuousOn).image _ (hinv.mono (by
      rw [← hFA']; exact image_mono hA'sub))
  obtain ⟨P, hPs, hPA⟩ : ∃ P ∈ sphere (0 : ℂ) 1, P ∉ A' := by
    by_contra! h
    refine hAne (hA.antisymm fun z hz => ?_)
    obtain ⟨w, hw, hwz⟩ : Φ z ∈ F '' sphere 0 1 := hFs ▸ mem_image_of_mem Φ hz
    obtain ⟨a, ha, haz⟩ : Φ z ∈ Φ '' A := hwz ▸ (h w hw).2
    exact Φ.injective haz ▸ ha
  have hP : ‖P‖ = 1 := mem_sphere_zero_iff_norm.1 hPs
  -- the half plane
  set H : Set ℂ := {u | 0 ≤ u.im}
  set h : ℂ → ℂ := fun u => F (lineToCircle P u)
  have hLmap : MapsTo (lineToCircle P) H (closedBall 0 1) := fun u (hu : 0 ≤ u.im) => by
    rw [mem_closedBall_zero_iff]
    rcases eq_or_lt_of_le hu with h' | h'
    exacts [((norm_lineToCircle hP hu).2 h'.symm).le, ((norm_lineToCircle hP hu).1 h').le]
  have hhc : ContinuousOn h H :=
    hFc.comp (fun u hu => (contDiffAt_lineToCircle hu).continuousAt.continuousWithinAt) hLmap
  -- the set and the arc in the half plane
  set K₀ := closedBall (0 : ℂ) 1 ∩ F ⁻¹' K with hK₀
  have hK₀c : IsCompact K₀ := (isCompact_closedBall _ _).of_isClosed_subset
    (hFc.preimage_isClosed_of_isClosed isClosed_closedBall hK.isClosed) inter_subset_left
  have hK₀A : ∀ z ∈ K₀, ‖z‖ = 1 → z ∈ A' := fun z hz h1 =>
    ⟨mem_sphere_zero_iff_norm.2 h1, hKA ⟨hz.2, hFs ▸
      mem_image_of_mem F (mem_sphere_zero_iff_norm.2 h1)⟩⟩
  have hPK : P ∉ K₀ := fun hm => hPA (hK₀A P hm hP)
  set K' := circleToLine P '' K₀
  have hK'c : IsCompact K' := hK₀c.image_of_continuousOn fun z hz =>
    (continuousAt_circleToLine fun (e : z = P) => hPK (e ▸ hz)).continuousWithinAt
  have him : ∀ z, z ≠ P → ‖z‖ ≤ 1 → 0 ≤ (circleToLine P z).im ∧
      ((circleToLine P z).im = 0 → ‖z‖ = 1) := fun z hz h1 => by
    have hd : 0 < normSq (P - z) := normSq_pos.2 (sub_ne_zero.2 hz.symm)
    rw [im_circleToLine, normSq_eq_norm_sq, normSq_eq_norm_sq z, hP, div_eq_zero_iff]
    refine ⟨div_nonneg (by nlinarith [norm_nonneg z]) hd.le, fun e => ?_⟩
    rcases e with e | e
    · nlinarith [norm_nonneg z]
    · exact absurd e hd.ne'
  have hK'mem : ∀ u, u ∈ K' → 0 ≤ u.im ∧ (u.im = 0 → u ∈ circleToLine P '' A') := by
    rintro u ⟨z, hz, rfl⟩
    obtain ⟨h1, h2⟩ := him z (fun e => hPK (e ▸ hz)) (mem_closedBall_zero_iff.1 hz.1)
    exact ⟨h1, fun e => mem_image_of_mem _ (hK₀A z hz (h2 e))⟩
  have hmemK' : ∀ u, 0 ≤ u.im → h u ∈ K → u ∈ K' := fun u hu huK =>
    ⟨lineToCircle P u, ⟨hLmap hu, huK⟩, circleToLine_lineToCircle hP hu⟩
  set J := (fun z => (circleToLine P z).re) '' A'
  have hJc : ContinuousOn (fun z => (circleToLine P z).re) A' := fun z hz =>
    (Complex.continuous_re.continuousAt.comp
      (continuousAt_circleToLine fun (e : z = P) => hPA (e ▸ hz))).continuousWithinAt
  have hJcpt : IsCompact J := hA'c.image_of_continuousOn hJc
  set α := sInf J
  set β := sSup J
  have hJeq : J = Icc α β := eq_Icc_of_connected_compact (hA'conn.image _ hJc) hJcpt
  have hαβ : α ≤ β := nonempty_Icc.1 (hJeq ▸ hA'conn.nonempty.image _)
  have hline : ∀ x ∈ Icc α β, (x : ℂ) ∈ H ∩ h ⁻¹' N := fun x hx => by
    obtain ⟨z, hz, hzx⟩ : x ∈ J := hJeq ▸ hx
    have hz1 : ‖z‖ = 1 := mem_sphere_zero_iff_norm.1 hz.1
    have hzP : z ≠ P := fun e => hPA (e ▸ hz)
    have e : (x : ℂ) = circleToLine P z := Complex.ext (by simpa using hzx.symm)
      (by rw [im_circleToLine, normSq_eq_norm_sq, normSq_eq_norm_sq z, hP, hz1]; simp)
    refine ⟨by simp [H], ?_⟩
    show F (lineToCircle P x) ∈ N
    rw [e, lineToCircle_circleToLine hP hzP]
    exact hAN hz.2
  obtain ⟨O, hO, hON⟩ := continuousOn_iff'.1 hhc N hN
  have hseg : (fun x : ℝ => (x : ℂ)) '' Icc α β ⊆ O := by
    rintro _ ⟨x, hx, rfl⟩
    exact (hON.subset ⟨(hline x hx).2, (hline x hx).1⟩).1
  obtain ⟨η, hη, hηO⟩ :=
      (isCompact_Icc.image Complex.continuous_ofReal).exists_cthickening_subset_open
    hO hseg
  have hbox : ∀ u : ℂ, u.re ∈ Icc (α - η / 2) (β + η / 2) → u.im ∈ Icc 0 (η / 2) → h u ∈ N := by
    intro u hr hi
    refine (hON.symm.subset ⟨hηO ?_, hi.1⟩).1
    set x := max α (min β u.re)
    have hx : x ∈ Icc α β := ⟨le_max_left _ _, max_le hαβ (min_le_left _ _)⟩
    refine mem_cthickening_of_dist_le u (x : ℂ) η _ (mem_image_of_mem _ hx) ?_
    rw [dist_eq_norm]
    refine (Complex.norm_le_abs_re_add_abs_im _).trans ?_
    have h1 : |u.re - x| ≤ η / 2 := by
      simp only [x, abs_le]
      constructor <;> rcases max_cases α (min β u.re) with ⟨e, _⟩ | ⟨e, _⟩ <;>
        rcases min_cases β u.re with ⟨e', _⟩ | ⟨e', _⟩ <;> linarith [hr.1, hr.2]
    have h2 : |u.im| ≤ η / 2 := by rw [abs_of_nonneg hi.1]; exact hi.2
    simp only [sub_re, ofReal_re, sub_im, ofReal_im, sub_zero]
    linarith
  -- off the box the set is away from the line
  set K₁ := K' ∩ {u : ℂ | u.re ≤ α - η / 4 ∨ β + η / 4 ≤ u.re}
  have hK₁c : IsCompact K₁ := hK'c.inter_right
    ((isClosed_le Complex.continuous_re continuous_const).union
      (isClosed_le continuous_const Complex.continuous_re))
  obtain ⟨y₀, hy₀, hy₀'⟩ : ∃ y₀ > 0, ∀ u ∈ K₁, y₀ ≤ u.im := by
    rcases K₁.eq_empty_or_nonempty with e | ne
    · exact ⟨1, one_pos, by simp [e]⟩
    obtain ⟨u₀, hu₀, hmin⟩ := hK₁c.exists_isMinOn ne Complex.continuous_im.continuousOn
    refine ⟨u₀.im, (hK'mem u₀ hu₀.1).1.lt_of_ne fun e => ?_, fun u hu => hmin hu⟩
    obtain ⟨z, hz, hzu⟩ := (hK'mem u₀ hu₀.1).2 e.symm
    have hmem : u₀.re ∈ Icc α β := hJeq ▸ ⟨z, hz, by simp [hzu]⟩
    rcases hu₀.2 with h' | h' <;> linarith [hmem.1, hmem.2]
  obtain ⟨R, hR⟩ := hK'c.isBounded.exists_norm_le
  set R' := max (max R η) 1 + |α| + |β| + y₀
  have hR'1 : 1 ≤ max (max R η) 1 := le_max_right _ _
  have hR'R : R ≤ max (max R η) 1 := (le_max_left _ _).trans (le_max_left _ _)
  have hR' : ∀ u ∈ K', |u.re - α| ≤ R' ∧ u.im ≤ R' := fun u hu => by
    have h1 := (Complex.abs_re_le_norm u).trans (hR u hu)
    have h2 := (Complex.abs_im_le_norm u).trans (hR u hu)
    refine ⟨(abs_sub _ _).trans ?_, (le_abs_self _).trans (h2.trans ?_)⟩ <;>
      linarith [abs_nonneg β, abs_nonneg α]
  obtain ⟨σ, hσ⟩ := LevelShift.exists_squeeze α R' (by positivity) (by positivity : (0 : ℝ) < η / 2)
  set η₀ := min y₀ (η / 2)
  have hη₀ : 0 < η₀ := lt_min hy₀ (by positivity)
  obtain ⟨τ, hτ⟩ := LevelShift.exists_shift (Real.log R') (Real.log η₀ - 1)
  set φ₁ := intervalStep (Real.log η₀) (Real.log R')
  set φ₂ := intervalStep (α - η / 2) (β + η / 2)
  set g : ℝ → ℝ × ℝ → ℝ × ℝ := fun s p =>
    (blendShift τ φ₂ s (blendShift σ φ₁ s p).swap).swap
  have hb₁ := contDiff_blendShift (contDiff_intervalStep (Real.log η₀) (Real.log R')) σ
  have hb₂ := contDiff_blendShift (contDiff_intervalStep (α - η / 2) (β + η / 2)) τ
  have hswap : ContDiff ℝ ∞ (Prod.swap : ℝ × ℝ → ℝ × ℝ) := contDiff_snd.prodMk contDiff_fst
  have hdswap : ∀ p, Bijective (fderiv ℝ (Prod.swap : ℝ × ℝ → ℝ × ℝ) p) := fun p => by
    rw [show (Prod.swap : ℝ × ℝ → ℝ × ℝ) = ContinuousLinearEquiv.prodComm ℝ ℝ ℝ from rfl,
      ContinuousLinearEquiv.fderiv]
    exact (ContinuousLinearEquiv.prodComm ℝ ℝ ℝ).bijective
  set L : ℝ × ℝ → ℂ := fun p => lineToCircle P (logPoint p)
  have hLb : ∀ p, L p ∈ ball (0 : ℂ) 1 := fun p => mem_ball_zero_iff.2
    ((norm_lineToCircle hP (im_logPoint_pos p).le).1 (im_logPoint_pos p))
  set ψ : ℝ × ℝ → ℂ := fun p => h (logPoint p)
  have hψs : ContDiff ℝ ∞ ψ := contDiff_iff_contDiffAt.2 fun p => by
    refine ContDiffAt.comp (f := L) p ?_ ((contDiffAt_lineToCircle (im_logPoint_pos p).le).comp p
      contDiff_logPoint.contDiffAt)
    exact (((hFd.contDiffOn isOpen_ball).contDiffAt (isOpen_ball.mem_nhds (hLb p))).restrict_scalars
      ℝ)
  set χ : ℂ → ℝ × ℝ := fun w => ((circleToLine P (G w)).re, Real.log (circleToLine P (G w)).im)
  have hGP : ∀ w ∈ Φ '' ball (0 : ℂ) 1, G w ≠ P := fun w hw e => by
    have := mem_ball_zero_iff.1 (hGm hw)
    rw [e, hP] at this
    exact lt_irrefl _ this
  have hχψ : ∀ p, χ (ψ p) = p := fun p => by
    show ((circleToLine P (G (F (L p)))).re, _) = p
    simp [ψ, h, hGF.1 (hLb p), L, circleToLine_lineToCircle hP (im_logPoint_pos p).le]
    simp [logPoint]
  have hψU : ∀ p, ψ p ∈ Φ '' ball (0 : ℂ) 1 := fun p => hFb ▸ mem_image_of_mem F (hLb p)
  have hpos : ∀ w ∈ Φ '' ball (0 : ℂ) 1, 0 < (circleToLine P (G w)).im := fun w hw => by
    obtain ⟨h1, h2⟩ := him _ (hGP w hw) (mem_ball_zero_iff.1 (hGm hw)).le
    exact h1.lt_of_ne fun e => (mem_ball_zero_iff.1 (hGm hw)).ne (h2 e.symm)
  have hrange : range ψ = Φ '' ball (0 : ℂ) 1 := by
    refine (range_subset_iff.2 hψU).antisymm fun w hw => ⟨χ w, ?_⟩
    show F (lineToCircle P (logPoint (χ w))) = w
    rw [show logPoint (χ w) = circleToLine P (G w) from Complex.ext (by simp [logPoint, χ])
      (by simp [logPoint, χ, Real.exp_log (hpos w hw)]), lineToCircle_circleToLine hP (hGP w hw),
      hGF.2 hw]
  have hU : IsOpen (Φ '' ball (0 : ℂ) 1) := hball.isOpen
  have hχd : ∀ w ∈ Φ '' ball (0 : ℂ) 1, DifferentiableAt ℝ χ w := fun w hw => by
    have h1 : DifferentiableAt ℝ (fun w => circleToLine P (G w)) w :=
      ((contDiffAt_circleToLine (hGP w hw)).differentiableAt (by simp)).comp w
        ((hG.differentiableAt (hU.mem_nhds hw)).restrictScalars ℝ)
    exact (Complex.reCLM.differentiableAt.comp w h1).prodMk
      ((Complex.imCLM.differentiableAt.comp w h1).log (hpos w hw).ne')
  have hψd : ∀ p, Bijective (fderiv ℝ ψ p) := fun p => by
    have h1 : fderiv ℝ (χ ∘ ψ) p = ContinuousLinearMap.id ℝ (ℝ × ℝ) := by
      rw [show χ ∘ ψ = id from funext hχψ, fderiv_id]
    rw [fderiv_comp p (hχd _ (hψU p)) (hψs.differentiable (by simp) p)] at h1
    have hi : Injective (fderiv ℝ ψ p) :=
      LeftInverse.injective (g := fderiv ℝ χ (ψ p)) fun v => DFunLike.congr_fun h1 v
    exact ⟨hi, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
      (f := (fderiv ℝ ψ p).toLinearMap) (by simp [Complex.finrank_real_complex])).1 hi⟩
  refine ⟨ψ, g, Icc (min σ.lower (α - η / 2 - 1)) (max σ.upper (β + η / 2 + 1)) ×ˢ
    Icc (min τ.lower (Real.log η₀ - 1)) (max τ.upper (Real.log R' + 1)), ?_, hψs, hψd, hrange, ?_,
    fun s => ?_, fun s p => ?_, isCompact_Icc.prod isCompact_Icc, fun s p hp => ?_, ?_,
    fun p hp => ?_⟩
  · refine .of_continuous_injective_isOpenMap hψs.continuous
      (LeftInverse.injective hχψ) fun O hO => ?_
    rw [show ψ '' O = range ψ ∩ χ ⁻¹' O from Subset.antisymm
      (by rintro _ ⟨p, hp, rfl⟩; exact ⟨mem_range_self p, by rwa [mem_preimage, hχψ]⟩)
      (by rintro _ ⟨⟨p, rfl⟩, hp⟩; exact ⟨p, by rwa [mem_preimage, hχψ] at hp, rfl⟩), hrange]
    exact ContinuousOn.isOpen_inter_preimage
      (fun w hw => (hχd w hw).continuousAt.continuousWithinAt) hU hO
  · exact hswap.comp (hb₂.comp (contDiff_fst.prodMk (hswap.comp hb₁)))
  · exact Prod.swap_bijective.comp ((bijective_blendShift (intervalStep_mem _ _) s).comp
      (Prod.swap_bijective.comp (bijective_blendShift (intervalStep_mem _ _) s)))
  · have d₁ : Differentiable ℝ (blendShift σ φ₁ s) :=
      (hb₁.comp (contDiff_const (c := s) |>.prodMk contDiff_id)).differentiable (by simp)
    have d₂ : Differentiable ℝ (blendShift τ φ₂ s) :=
      (hb₂.comp (contDiff_const (c := s) |>.prodMk contDiff_id)).differentiable (by simp)
    have ds : Differentiable ℝ (Prod.swap : ℝ × ℝ → ℝ × ℝ) := hswap.differentiable (by simp)
    show Bijective (fderiv ℝ (Prod.swap ∘ (blendShift τ φ₂ s ∘ (Prod.swap ∘ blendShift σ φ₁ s))) p)
    rw [fderiv_comp _ (ds _) ((d₂ _).comp _ ((ds _).comp _ (d₁ _))),
      fderiv_comp _ (d₂ _) ((ds _).comp _ (d₁ _)), fderiv_comp _ (ds _) (d₁ _)]
    exact (hdswap _).comp ((bijective_fderiv_blendShift (contDiff_intervalStep _ _)
      (intervalStep_mem _ _) s _).comp ((hdswap _).comp (bijective_fderiv_blendShift
        (contDiff_intervalStep _ _) (intervalStep_mem _ _) s _)))
  · obtain ⟨x, t⟩ := p
    simp only [mem_prod, mem_Icc, not_and_or, not_le] at hp
    have e₁ : blendShift σ φ₁ s (x, t) = (x, t) := by
      by_cases hx : x ∈ Icc σ.lower σ.upper
      · rw [blendShift, show φ₁ t = 0 from ?_]
        · simp
        refine intervalStep_eq_zero fun ht => ?_
        rcases hp with (h | h) | h | h
        · linarith [min_le_left σ.lower (α - η / 2 - 1), hx.1]
        · linarith [le_max_left σ.upper (β + η / 2 + 1), hx.2]
        · linarith [min_le_right τ.lower (Real.log η₀ - 1), ht.1]
        · linarith [le_max_right τ.upper (Real.log R' + 1), ht.2]
      · rw [blendShift]; simp only [σ.eq_self x hx]; ext <;> simp; ring
    show (blendShift τ φ₂ s (blendShift σ φ₁ s (x, t)).swap).swap = (x, t)
    simp only [e₁, Prod.swap_prod_mk]
    by_cases ht : t ∈ Icc τ.lower τ.upper
    · rw [blendShift, show φ₂ x = 0 from ?_]
      · simp
      refine intervalStep_eq_zero fun hx => ?_
      rcases hp with (h | h) | h | h
      · linarith [min_le_right σ.lower (α - η / 2 - 1), hx.1]
      · linarith [le_max_right σ.upper (β + η / 2 + 1), hx.2]
      · linarith [min_le_left τ.lower (Real.log η₀ - 1), ht.1]
      · linarith [le_max_left τ.upper (Real.log R' + 1), ht.2]
    · rw [blendShift]; simp only [τ.eq_self t ht]; ext <;> simp; ring
  · funext p
    simp [g, blendShift, Real.smoothTransition.zero_of_nonpos le_rfl]
  · obtain ⟨x, t⟩ := p
    have hu : logPoint (x, t) ∈ K' := hmemK' _ (im_logPoint_pos _).le hp
    obtain ⟨hx, hy⟩ := hR' _ hu
    have hx' : |x - α| ≤ R' := hx
    have hy' : Real.exp t ≤ R' := hy
    have hσx : σ.toFun x ∈ Icc (α - η / 2) (β + η / 2) := by
      obtain ⟨h1, h2⟩ := abs_lt.1 (hσ x hx')
      constructor <;> linarith
    set l := Real.smoothTransition 1 * φ₁ t
    set x' := (1 - l) * x + l * σ.toFun x with hx'def
    have hl : l ∈ Icc (0 : ℝ) 1 := ⟨mul_nonneg (Real.smoothTransition.nonneg _)
      (intervalStep_mem _ _ _).1, mul_le_one₀ (Real.smoothTransition.le_one _)
      (intervalStep_mem _ _ _).1 (intervalStep_mem _ _ _).2⟩
    have hx'm : x' ∈ Icc (α - η / 2) (β + η / 2) := by
      by_cases ht : Real.log η₀ ≤ t
      · have : l = 1 := by
          rw [show l = Real.smoothTransition 1 * φ₁ t from rfl, show φ₁ t = 1 from
            intervalStep_eq_one ⟨ht, (Real.le_log_iff_exp_le (by positivity)).2 hy'⟩]
          simp [Real.smoothTransition.one_of_one_le le_rfl]
        simpa [x', this] using hσx
      · have hlt : (logPoint (x, t)).im < y₀ := by
          have := Real.exp_lt_exp.2 (not_le.1 ht)
          rw [Real.exp_log hη₀] at this
          exact this.trans_le (min_le_left _ _)
        have hxI : x ∈ Icc (α - η / 2) (β + η / 2) := by
          by_contra hc
          refine (hy₀' _ ⟨hu, ?_⟩).not_gt hlt
          simp only [mem_Icc, not_and_or, not_le] at hc
          rcases hc with hc | hc
          · exact .inl (show x ≤ α - η / 4 by linarith)
          · exact .inr (show β + η / 4 ≤ x by linarith)
        exact (convex_Icc _ _) hxI hσx (by linarith [hl.2]) hl.1 (by ring)
    have hτt : τ.toFun t ≤ Real.log η₀ := by
      have h1 := τ.strictMono.monotone
        ((Real.le_log_iff_exp_le (by positivity)).2 hy' : t ≤ Real.log R')
      rw [hτ] at h1
      linarith
    have e : g 1 (x, t) = (x', τ.toFun t) := by
      simp only [g, blendShift, Prod.swap_prod_mk]
      rw [show φ₂ x' = 1 from intervalStep_eq_one hx'm]
      simp [x', l, Real.smoothTransition.one_of_one_le le_rfl]
    rw [e]
    refine hbox (logPoint (x', τ.toFun t)) hx'm ⟨(im_logPoint_pos _).le, ?_⟩
    show Real.exp (τ.toFun t) ≤ η / 2
    exact (Real.exp_le_exp.2 hτt).trans (by rw [Real.exp_log hη₀]; exact min_le_right _ _)

end Canon.Skein

end
