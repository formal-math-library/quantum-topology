/-
The sphere with two ends and one round hole in the strip between them is a standard sphere.
-/
import Canon.Lemmas.BordismPresentation.Generation.Handle.DiscSquash
import Canon.Lemmas.BordismPresentation.Presentation.Proofs.Rules.Exchange.Discs
import Canon.Lemmas.Manifold.Orientation.UniformSign
import Canon.Lemmas.Manifold.PolarLocalDiffeomorph
import Canon.Lemmas.Skein.PlaneDiscs
import Canon.TensorCat.ExtendedModularFunctor.Proofs.HoledTorus.Surfaces

/-!
# The annulus with one hole is standard

The three discs of the sphere `annulus (roundHole y u)` are holomorphic.  So are the three discs of
the standard sphere.  The disc theorem for finitely many discs gives a diffeomorphism of the sphere
that carries the ones to the others with their parameters.

## Main results

* `StatementNotions.HoledTorus.exists_plane`: a holomorphic disc extends to an embedding of the plane.
* `StatementNotions.HoledTorus.exists_standardSphere`: the sphere is standard.
-/

open Set Function Metric Topology
open scoped Manifold ContDiff
open BordismB BordismB.ParametrizedSurface BordismB.StereoSphere
open Surface.CircleDomain (planeEquiv)

noncomputable section

namespace StatementNotions.HoledTorus

/-- The stereographic coordinates are a local diffeomorphism. -/
theorem isLocalDiffeomorph_proj : IsLocalDiffeomorph (𝓡 2) (𝓡 2) ∞ StereoSphere.proj := fun v => by
  obtain ⟨A, hA, -⟩ := preservesAt_proj v
  refine Manifold.isLocalDiffeomorphAt_of_bijective_mfderiv (by simp)
    BoundarylessManifold.isInteriorPoint (.of_forall fun w => contMDiff_proj w) ?_
  exact (funext hA : ⇑A = _) ▸ A.bijective

/-- The half turn that exchanges the origin and infinity is a diffeomorphism. -/
theorem isLocalDiffeomorph_invert : IsLocalDiffeomorph (𝓡 2) (𝓡 2) ∞ StereoSphere.invert := by
  have : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) = 2 + 1) := ⟨by simp⟩
  have h : ∀ θ, ContMDiff (𝓡 2) (𝓡 2) ∞ (rotate 1 2 (by decide) θ) := fun θ => by
    have hv : ContDiff ℝ ∞ (rotateVec 1 2 θ) := by
      unfold rotateVec
      exact contDiff_euclidean.2 fun i => by fin_cases i <;> simp <;> fun_prop
    exact (hv.contMDiff.comp contMDiff_coe_sphere).codRestrict_sphere _
  exact (⟨invert.toEquiv, h _, h _⟩ : S2 ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ S2).isLocalDiffeomorph

/-- A parametrised disc of the sphere that is holomorphic somewhere preserves orientation. -/
theorem preserves_of_analyticAt {d : EuclideanSpace ℝ (Fin 2) → S2}
    (hd : IsLocalDiffeomorph (𝓡 2) (𝓡 2) ∞ d) {f : ℂ → ℂ} {z : ℂ} (hf : AnalyticAt ℂ f z)
    (hf' : deriv f z ≠ 0) (h : ∀ᶠ w in 𝓝 z, d (planeEquiv w) = finite (f w)) :
    (Manifold.Orientation.euclidean 2).Preserves (Manifold.sphereOrientation 2) d := by
  rcases (Manifold.Orientation.euclidean 2).forall_preservesAt_or_forall_neg
    (Manifold.sphereOrientation 2) (n := ∞) (by simp) isPreconnected_univ (fun x _ => hd x)
    with h' | h'
  · exact fun x => h' x trivial
  · refine absurd (h' (planeEquiv z) trivial) (Manifold.Orientation.PreservesAt.not_neg ?_)
    let F : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) := fun v =>
      planeEquiv (f (planeEquiv.symm v))
    let L : ℂ →L[ℝ] ℂ := (ContinuousLinearMap.toSpanSingleton ℂ (deriv f z)).restrictScalars ℝ
    have hF : HasFDerivAt F (planeEquiv.toContinuousLinearMap ∘L L ∘L
        planeEquiv.symm.toContinuousLinearMap) (planeEquiv z) := by
      have h1 : HasFDerivAt f L (planeEquiv.symm (planeEquiv z)) := by
        rw [planeEquiv.symm_apply_apply]
        exact hf.differentiableAt.hasDerivAt.hasFDerivAt.restrictScalars ℝ
      exact planeEquiv.hasFDerivAt.comp _ (h1.comp _ planeEquiv.symm.hasFDerivAt)
    have hFd : (Manifold.Orientation.euclidean 2).PreservesAt (Manifold.Orientation.euclidean 2) F
        (planeEquiv z) := by
      rw [PlaneDiscs.euclidean_preservesAt_iff, hF.fderiv]
      have h1 : LinearMap.det (L : ℂ →ₗ[ℝ] ℂ) = Complex.normSq (deriv f z) := by
        rw [← Algebra.norm_complex_apply, Algebra.norm_apply]
        exact congrArg LinearMap.det (LinearMap.ext fun w => by simp [L, mul_comm])
      refine (Complex.normSq_pos.2 hf').trans_eq (h1.symm.trans ?_)
      exact (LinearMap.det_conj (L : ℂ →ₗ[ℝ] ℂ) planeEquiv.toLinearEquiv).symm
    refine ((preservesAt_proj (F (planeEquiv z))).comp hFd
      (contMDiff_proj.mdifferentiableAt (by simp))
        hF.differentiableAt.mdifferentiableAt).congr_of_eventuallyEq ?_
    have h2 := planeEquiv.symm.continuous.tendsto' (planeEquiv z) z (planeEquiv.symm_apply_apply z)
    filter_upwards [h2.eventually h] with v hv
    rw [planeEquiv.apply_symm_apply] at hv
    exact hv.symm

/-- A holomorphic disc `T ∘ f` of the sphere extends to an embedding of the plane, by way of a
slightly larger disc.  Here `T` is a diffeomorphism of the sphere; `T ∘ f` is read as a holomorphic
function `g` near one point to see the orientation. -/
theorem exists_plane {T : S2 → S2} (hT : IsLocalDiffeomorph (𝓡 2) (𝓡 2) ∞ T) (hTi : Injective T)
    {f g : ℂ → ℂ} {ρ : ℝ} (hρ : 1 < ρ) (hf : ∀ z, ‖z‖ ^ 2 < ρ → AnalyticAt ℂ f z ∧ deriv f z ≠ 0)
    (hi : InjOn f {z | ‖z‖ ^ 2 < ρ}) {z₀ : ℂ} (hz₀ : ‖z₀‖ < 1) (hg : AnalyticAt ℂ g z₀)
    (hg' : deriv g z₀ ≠ 0) (hTg : ∀ᶠ w in 𝓝 z₀, T (finite (f w)) = finite (g w)) :
    ∃ d : EuclideanSpace ℝ (Fin 2) → S2, IsLocalDiffeomorph (𝓡 2) (𝓡 2) ∞ d ∧ Injective d ∧
      (Manifold.Orientation.euclidean 2).Preserves (Manifold.sphereOrientation 2) d ∧
      (∀ v, ∃ z, ‖z‖ ^ 2 < ρ ∧ d v = T (finite (f z))) ∧
      ∀ z : ℂ, ‖z‖ ≤ 1 → d (planeEquiv z) = T (finite (f z)) := by
  obtain ⟨r, hr, hri, hrρ, hr1⟩ := BordismPresentation.Handle.exists_squash ℂ hρ
  let d : EuclideanSpace ℝ (Fin 2) → S2 := fun v => T (finite (f (r (planeEquiv.symm v))))
  have hd1 : ∀ z : ℂ, ‖z‖ ≤ 1 → d (planeEquiv z) = T (finite (f z)) := fun z hz => by
    simp only [d, planeEquiv.symm_apply_apply, hr1 z hz]
  have hd : IsLocalDiffeomorph (𝓡 2) (𝓡 2) ∞ d := fun v => by
    have h1 := (planeEquiv.symm.toDiffeomorph.isLocalDiffeomorph v).comp _ _
      (hr (planeEquiv.symm v))
    have h2 := h1.comp _ _ (Manifold.isLocalDiffeomorphAt_of_analyticAt (hf _ (hrρ _)).1
      (hf _ (hrρ _)).2)
    have h3 := h2.comp _ _ (planeEquiv.toDiffeomorph.isLocalDiffeomorph _)
    have h4 := h3.comp _ _ (isLocalDiffeomorph_proj _)
    exact h4.comp _ _ (hT _)
  refine ⟨d, hd, fun v w h => ?_, ?_, fun v => ⟨_, hrρ _, rfl⟩, hd1⟩
  · exact planeEquiv.symm.injective (hri (hi (hrρ _) (hrρ _)
      (isEmbedding_finite.injective (hTi h))))
  · refine preserves_of_analyticAt hd hg hg' ?_
    filter_upwards [hTg, isOpen_ball.mem_nhds (mem_ball_zero_iff.2 hz₀)] with w hw hw1
    rw [hd1 w (mem_ball_zero_iff.1 hw1).le, hw]

/-- The discs of radius `1 / 2` about `0, 2, 4`, continued to disjoint planes. -/
theorem exists_standardPlanes : ∃ d : Fin 3 → EuclideanSpace ℝ (Fin 2) → S2,
    (∀ k, IsLocalDiffeomorph (𝓡 2) (𝓡 2) ∞ (d k)) ∧ (∀ k, Injective (d k)) ∧
      (∀ k, (Manifold.Orientation.euclidean 2).Preserves (Manifold.sphereOrientation 2) (d k)) ∧
      Pairwise (Disjoint on fun k => range (d k)) ∧
      ∀ (k : Fin 3) (z : ℂ), ‖z‖ ≤ 1 → d k (planeEquiv z) = finite (2 * (k : ℕ) + z / 2) := by
  have key : ∀ k : Fin 3, _ := fun k => exists_plane (T := id)
    (fun v => (Diffeomorph.refl (𝓡 2) S2 ∞).isLocalDiffeomorph v) injective_id
    (f := fun z => 2 * (k : ℕ) + z / 2) (g := fun z => 2 * (k : ℕ) + z / 2) one_lt_two
    (fun z _ => ⟨by fun_prop, by simp⟩) (fun z _ w _ h => by simpa using h) (z₀ := 0) (by simp)
    (by fun_prop) (by simp) (.of_forall fun _ => rfl)
  choose d hd hi ho hr h1 using key
  refine ⟨d, hd, hi, ho, fun k l hkl => disjoint_left.2 ?_, h1⟩
  rintro _ ⟨v, rfl⟩ ⟨w, hw⟩
  obtain ⟨a, ha, hav⟩ := hr k v
  obtain ⟨b, hb, hbw⟩ := hr l w
  rw [hav, hbw] at hw
  have h2 : 2 * (l : ℕ) + b / 2 = 2 * (k : ℕ) + a / 2 := isEmbedding_finite.injective hw
  have h3 : a - b = ((4 * ((l : ℤ) - k) : ℤ) : ℂ) := by
    push_cast
    linear_combination -2 * h2
  have h4 : |((4 * ((l : ℤ) - k) : ℤ) : ℝ)| < 4 := by
    rw [← Complex.norm_intCast, ← h3]
    have ha' : ‖a‖ < 2 := by nlinarith [norm_nonneg a]
    have hb' : ‖b‖ < 2 := by nlinarith [norm_nonneg b]
    linarith [norm_sub_le a b]
  have h5 : |4 * ((l : ℤ) - k)| < 4 := by exact_mod_cast h4
  have h6 := abs_lt.1 h5
  exact hkl (Fin.ext (by omega))

/-- The discs of the sphere with two ends and one round hole, continued to disjoint planes. -/
theorem exists_annulusPlanes (y : ℝ) (u : Circle) : ∃ d : Fin 3 → EuclideanSpace ℝ (Fin 2) → S2,
    (∀ k, IsLocalDiffeomorph (𝓡 2) (𝓡 2) ∞ (d k)) ∧ (∀ k, Injective (d k)) ∧
      (∀ k, (Manifold.Orientation.euclidean 2).Preserves (Manifold.sphereOrientation 2) (d k)) ∧
      Pairwise (Disjoint on fun k => range (d k)) ∧
      ∀ (k : Fin 3) (z : ℂ), ‖z‖ ≤ 1 → d k (planeEquiv z) =
        annulusDisc (roundHole y u) (![.inl false, .inr (), .inl true] k) z := by
  have hid : IsLocalDiffeomorph (𝓡 2) (𝓡 2) ∞ (id : S2 → S2) := fun v =>
    (Diffeomorph.refl (𝓡 2) S2 ∞).isLocalDiffeomorph v
  have hρ : (1 : ℝ) < 5 / 4 := by norm_num
  -- the disc at the left end
  obtain ⟨d₀, hd₀, hi₀, ho₀, hr₀, h₀⟩ := exists_plane hid injective_id (f := id) (g := id) hρ
    (fun z _ => ⟨analyticAt_id, by simp⟩) injective_id.injOn (z₀ := 0) (by simp) analyticAt_id
    (by simp) (.of_forall fun _ => rfl)
  -- the round hole
  let f₁ : ℂ → ℂ := fun z => expPoint (1 / 4 + y * Complex.I + u * z / 10)
  have hf₁ : ∀ z, AnalyticAt ℂ f₁ z ∧ deriv f₁ z ≠ 0 := fun z => by
    have h : HasDerivAt f₁ _ z := (((((hasDerivAt_id z).const_mul (u : ℂ)).div_const 10).const_add
      (1 / 4 + y * Complex.I : ℂ)).const_mul (2 * Real.pi : ℂ)).cexp
    refine ⟨by unfold f₁ expPoint; fun_prop, h.deriv ▸ ?_⟩
    simp [Real.pi_ne_zero]
  have hinj₁ : InjOn f₁ {z | ‖z‖ ^ 2 < 5 / 4} := fun z (hz : ‖z‖ ^ 2 < 5 / 4) w
      (hw : ‖w‖ ^ 2 < 5 / 4) h => by
    obtain ⟨n, hn⟩ := expPoint_eq_iff.1 h
    have e : (u * (z - w) / 10 : ℂ) = n * Complex.I := by linear_combination hn
    have h' := congrArg norm e
    rw [norm_div, norm_mul, norm_mul, Circle.norm_coe, Complex.norm_I, Complex.norm_intCast,
      one_mul, mul_one, Complex.norm_ofNat] at h'
    have hlt : |(n : ℝ)| < 1 := by
      have hz' : ‖z‖ < 2 := by nlinarith [norm_nonneg z]
      have hw' : ‖w‖ < 2 := by nlinarith [norm_nonneg w]
      linarith [norm_sub_le z w]
    obtain rfl : n = 0 := by
      rw [← Int.abs_lt_one_iff]
      exact_mod_cast hlt
    simpa [sub_eq_zero] using e
  obtain ⟨d₁, hd₁, hi₁, ho₁, hr₁, h₁⟩ := exists_plane hid injective_id (f := f₁) (g := f₁) hρ
    (fun z _ => hf₁ z) hinj₁ (z₀ := 0) (by simp) (hf₁ 0).1 (hf₁ 0).2 (.of_forall fun _ => rfl)
  -- the disc at the right end
  let a : ℂ := -Real.exp (-(2 * Real.pi * (1 / 2)))
  have ha : a ≠ 0 := neg_ne_zero.2 (Complex.ofReal_ne_zero.2 (Real.exp_ne_zero _))
  have hh : (1 / 2 : ℂ) ≠ 0 := by norm_num
  obtain ⟨d₂, hd₂, hi₂, ho₂, hr₂, h₂⟩ := exists_plane isLocalDiffeomorph_invert invert.injective
    (f := fun z => a * z) (g := fun z => (a * z)⁻¹) hρ (fun z _ => ⟨by fun_prop, by simpa⟩)
    (mul_right_injective₀ ha).injOn (z₀ := 1 / 2) (by norm_num)
    (AnalyticAt.inv (by fun_prop) (mul_ne_zero ha hh))
    (by
      have h : HasDerivAt (fun z => (a * z)⁻¹) _ (1 / 2) :=
        ((hasDerivAt_id (1 / 2 : ℂ)).const_mul a).inv (mul_ne_zero ha hh)
      rw [h.deriv]
      simp [ha])
    (Filter.Eventually.mono (isOpen_ne.mem_nhds hh) fun w hw => invert_model (mul_ne_zero ha hw))
  refine ⟨![d₀, d₁, d₂], fun k => ?_, fun k => ?_, fun k => ?_, ?_, ?_⟩
  · fin_cases k
    exacts [hd₀, hd₁, hd₂]
  · fin_cases k
    exacts [hi₀, hi₁, hi₂]
  · fin_cases k
    exacts [ho₀, ho₁, ho₂]
  · -- the three planes lie in three zones of the sphere
    have r₀ : ∀ v, ∃ p : ℂ, d₀ v = finite p ∧ ‖p‖ ^ 2 < 5 / 4 := fun v => by
      obtain ⟨z, hz, hv⟩ := hr₀ v
      exact ⟨z, hv, hz⟩
    have r₁ : ∀ v, ∃ p : ℂ, d₁ v = finite p ∧ 5 / 4 < ‖p‖ ^ 2 ∧
        ‖p‖ ^ 2 * (5 / 4) < Real.exp (2 * Real.pi) := fun v => by
      obtain ⟨z, hz, hv⟩ := hr₁ v
      refine ⟨f₁ z, hv, ?_⟩
      have h1 : ‖z‖ < 5 / 4 := by nlinarith [norm_nonneg z]
      have h2 := abs_lt.1 ((Complex.abs_re_le_norm (u * z)).trans_lt
        (by rwa [norm_mul, Circle.norm_coe, one_mul]))
      set t : ℝ := (1 / 4 + y * Complex.I + u * z / 10 : ℂ).re with ht
      have h3 : t = 1 / 4 + (u * z : ℂ).re / 10 := by
        rw [ht, show (u * z / 10 : ℂ) = ((1 / 10 : ℝ) : ℂ) * (u * z) by push_cast; ring]
        simp only [Complex.add_re, Complex.re_ofReal_mul, Complex.I_re]
        norm_num
        ring
      have h4 : ‖f₁ z‖ ^ 2 = Real.exp (4 * Real.pi * t) := by
        rw [norm_expPoint, ← ht, sq, ← Real.exp_add]
        ring_nf
      have h5 : Real.exp (4 * Real.pi * t) * Real.exp (2 * Real.pi - 4 * Real.pi * t) =
          Real.exp (2 * Real.pi) := by
        rw [← Real.exp_add, add_sub_cancel]
      have hπ := Real.pi_gt_three
      have h6 : 5 / 4 < Real.exp (2 * Real.pi - 4 * Real.pi * t) := by
        nlinarith [Real.add_one_le_exp (2 * Real.pi - 4 * Real.pi * t)]
      rw [h4, ← h5]
      refine ⟨?_, mul_lt_mul_of_pos_left h6 (Real.exp_pos _)⟩
      nlinarith [Real.add_one_le_exp (4 * Real.pi * t)]
    have r₂ : ∀ v (p : ℂ), d₂ v = finite p → Real.exp (2 * Real.pi) < ‖p‖ ^ 2 * (5 / 4) :=
      fun v p hp => by
        obtain ⟨z, hz, hv⟩ := hr₂ v
        have h := congrArg (‖·‖ ^ 2) (invert_model_eq_iff.1 (hv.symm.trans hp))
        have h1 : ‖a‖ ^ 2 * Real.exp (2 * Real.pi) = 1 := by
          rw [norm_neg, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le, sq,
            ← Real.exp_add, ← Real.exp_add, Real.exp_eq_one_iff]
          ring
        have h2 : ‖a‖ ^ 2 * (‖z‖ ^ 2 * ‖p‖ ^ 2) = 1 := by simpa [mul_pow, mul_assoc] using h
        have h3 := mul_left_cancel₀ (pow_ne_zero 2 (norm_ne_zero_iff.2 ha)) (h1.trans h2.symm)
        have h4 : 0 < ‖p‖ ^ 2 := by
          by_contra h0
          rw [le_antisymm (not_lt.1 h0) (sq_nonneg _), mul_zero] at h3
          exact (Real.exp_pos _).ne' h3
        nlinarith
    have h₀₁ : Disjoint (range d₀) (range d₁) := disjoint_left.2 fun _ ⟨v, hv⟩ ⟨w, hw⟩ => by
      obtain ⟨p, hp, h⟩ := r₀ v
      obtain ⟨q, hq, h', -⟩ := r₁ w
      rw [isEmbedding_finite.injective (hp.symm.trans (hv.trans (hw.symm.trans hq)))] at h
      linarith
    have h₀₂ : Disjoint (range d₀) (range d₂) := disjoint_left.2 fun _ ⟨v, hv⟩ ⟨w, hw⟩ => by
      obtain ⟨p, hp, h⟩ := r₀ v
      have h' := r₂ w p (hw.trans (hv.symm.trans hp))
      nlinarith [Real.add_one_le_exp (2 * Real.pi), Real.pi_gt_three]
    have h₁₂ : Disjoint (range d₁) (range d₂) := disjoint_left.2 fun _ ⟨v, hv⟩ ⟨w, hw⟩ => by
      obtain ⟨p, hp, -, h⟩ := r₁ v
      exact (h.trans (r₂ w p (hw.trans (hv.symm.trans hp)))).false
    intro k l hkl
    fin_cases k <;> fin_cases l <;>
      first | exact absurd rfl hkl | exact h₀₁ | exact h₀₁.symm | exact h₀₂ | exact h₀₂.symm |
        exact h₁₂ | exact h₁₂.symm
  · intro k z hz
    fin_cases k
    · exact h₀ z hz
    · exact h₁ z hz
    · exact h₂ z hz

/-- **The sphere with two ends and one round hole is standard.** -/
theorem exists_standardSphere (y : ℝ) (u : Circle) :
    ∃ P : StandardSphere (annulus (roundHole y u)) 3,
      P.order 0 = .inl false ∧ P.order 1 = .inr () ∧ P.order 2 = .inl true := by
  obtain ⟨i, hi, hinj, hio, hid, hi1⟩ := exists_standardPlanes
  obtain ⟨j, hj, hjnj, hjo, hjd, hj1⟩ := exists_annulusPlanes y u
  have : PreconnectedSpace S2 := isPreconnected_iff_preconnectedSpace.1 (isPreconnected_sphere
    (by rw [← Module.finrank_eq_rank, finrank_euclideanSpace_fin]; norm_num) _ _)
  obtain ⟨g, hg, -, hgij⟩ := BordismPresentation.Generation.exists_diffeomorph_eqOn_finset_discs
    (Manifold.sphereOrientation 2) Finset.univ hi hinj hid hio hj hjnj hjd hjo
    fun k => by simp [PreconnectedSpace.connectedComponent_eq_univ]
  let e : Fin 3 ≃ Bool ⊕ Unit := Equiv.ofBijective ![.inl false, .inr (), .inl true] (by decide)
  refine ⟨⟨e, StereoSphere.model.trans g.toHomeomorph, fun z => ?_, fun k w hw => ?_⟩,
    rfl, rfl, rfl⟩
  · exact Surface.preservesOrientationAt_of_preservesAt (f := g ∘ StereoSphere.proj)
      (g.continuous.comp continuous_proj)
      ((g.contMDiff.comp contMDiff_proj).mdifferentiableAt (by simp))
      ((hg _ _).comp (preservesAt_proj _) (g.contMDiff.mdifferentiableAt (by simp))
        (contMDiff_proj.mdifferentiableAt (by simp)))
  · have hw' := mem_closedBall_zero_iff.1 hw
    refine (hj1 k w hw').symm.trans
      ((hgij k (Finset.mem_univ k) _ ?_).symm.trans (congrArg g (hi1 k w hw')))
    exact mem_closedBall_zero_iff.2 ((Complex.orthonormalBasisOneI.repr.norm_map w).trans_le hw')

end StatementNotions.HoledTorus

end
