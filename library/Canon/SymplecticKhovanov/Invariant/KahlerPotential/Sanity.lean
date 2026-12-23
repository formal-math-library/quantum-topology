import Canon.Geometry.Manifold.Symplectic.EmbeddedKahler.Sanity
import Canon.Lemmas.SymplecticKhovanov.KahlerPotential.Pullback
import Canon.Lemmas.SymplecticKhovanov.Potential.CompactIsotopy
import Canon.Lemmas.SymplecticKhovanov.Potential.Existence
import Canon.SymplecticKhovanov.Invariant.KahlerPotential
import Mathlib.Analysis.SpecialFunctions.Arsinh

/-!
# Tests of submanifolds with a Kähler potential
-/

namespace KahlerPotential.Sanity

open EmbeddedKahler Filter Set Topology
open scoped ComplexConjugate ContDiff InnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

section Flat

variable {Y L L' : Set E} {f f' : E → E} {H : ℝ → E → ℝ} {Θ : ℝ → E → E}

/-- For the flat potential the symplectic submanifolds are the flat ones. -/
theorem isSymplecticSubmanifold_flat_iff :
    KahlerPotential.IsSymplecticSubmanifold (fun y => ‖y‖ ^ 2 / 4) Y ↔
      EmbeddedKahler.IsSymplecticSubmanifold Y :=
  KahlerPotential.isSymplecticSubmanifold_flat

/-- For the flat potential the compact exact Lagrangians are the flat ones. -/
theorem isCompactExactLagrangian_flat_iff :
    KahlerPotential.IsCompactExactLagrangian (fun y => ‖y‖ ^ 2 / 4) Y L ↔
      EmbeddedKahler.IsCompactExactLagrangian Y L :=
  KahlerPotential.isCompactExactLagrangian_flat

/-- For the flat potential the flows of time dependent functions are the flat ones. -/
theorem isExactHamiltonianIsotopy_flat_iff :
    KahlerPotential.IsExactHamiltonianIsotopy (fun y => ‖y‖ ^ 2 / 4) Y H Θ ↔
      EmbeddedKahler.IsExactHamiltonianIsotopy Y H Θ :=
  KahlerPotential.isExactHamiltonianIsotopy_flat

/-- For the flat potential the Hamiltonian isotopies are the flat ones. -/
theorem isHamiltonianFlow_flat_iff :
    KahlerPotential.IsHamiltonianFlow (fun y => ‖y‖ ^ 2 / 4) Y H Θ ↔
      EmbeddedKahler.IsHamiltonianFlow Y H Θ :=
  KahlerPotential.isHamiltonianFlow_flat

/-- For the flat potential Hamiltonian isotopic subsets are those of the flat notion. -/
theorem areHamiltonianIsotopic_flat_iff :
    KahlerPotential.AreHamiltonianIsotopic (fun y => ‖y‖ ^ 2 / 4) Y L L' ↔
      EmbeddedKahler.AreHamiltonianIsotopic Y L L' :=
  KahlerPotential.areHamiltonianIsotopic_flat

/-- For the flat potential the exact symplectomorphisms are the flat ones. -/
theorem isExactSymplectomorphism_flat_iff :
    KahlerPotential.IsExactSymplectomorphism (fun y => ‖y‖ ^ 2 / 4) Y f ↔
      EmbeddedKahler.IsExactSymplectomorphism Y f :=
  KahlerPotential.isExactSymplectomorphism_flat

/-- For the flat potential Hamiltonian isotopic maps are exact symplectomorphisms that differ by a
flat isotopy of the whole submanifold. -/
theorem areHamiltonianIsotopicMaps_flat_iff :
    KahlerPotential.AreHamiltonianIsotopicMaps (fun y => ‖y‖ ^ 2 / 4) Y f f' ↔
      EmbeddedKahler.IsExactSymplectomorphism Y f ∧ ∃ (H : ℝ → E → ℝ) (Θ : ℝ → E → E),
        EmbeddedKahler.IsExactHamiltonianIsotopy Y H Θ ∧ ∀ y ∈ Y, Θ 1 (f y) = f' y :=
  KahlerPotential.areHamiltonianIsotopicMaps_flat

end Flat

section Forms

variable {Φ : E → ℝ} {y v w : E}

/-- For the flat potential the form is the flat one. -/
theorem kahlerForm_flat : kahlerForm (fun z : E => ‖z‖ ^ 2 / 4) y v w = symplecticForm v w :=
  KahlerPotential.kahlerForm_flat

/-- The form of `|z| ^ 2` is four times the area form. -/
theorem kahlerForm_norm_sq_one_I (z : ℂ) : kahlerForm (fun z : ℂ => ‖z‖ ^ 2) z 1 Complex.I = 4 := by
  have h := kahlerForm_self_smul_I (Φ := fun z : ℂ => ‖z‖ ^ 2) (contDiff_norm_sq ℂ) (y := z)
    (v := 1)
  rwa [SeidelSmith.levi_norm_sq, norm_one, smul_eq_mul, mul_one, one_pow, mul_one] at h

/-- The form is the polarisation of the Levi form. -/
theorem kahlerForm_polarisation (hΦ : ContDiff ℝ 2 Φ) : 2 * kahlerForm Φ y v (Complex.I • w) =
    SeidelSmith.levi Φ y (v + w) - SeidelSmith.levi Φ y v - SeidelSmith.levi Φ y w :=
  KahlerPotential.kahlerForm_polarisation hΦ y v w

/-- **The form is natural** for holomorphic maps. -/
theorem kahlerForm_comp {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F]
    (hΦ : ContDiff ℝ 2 Φ) {f : F → E} (hf : ContDiff ℝ 2 f) (hd : Differentiable ℂ f) (x a b : F) :
    kahlerForm (fun x => Φ (f x)) x a b =
      kahlerForm Φ (f x) (fderiv ℂ f x a) (fderiv ℂ f x b) :=
  KahlerPotential.kahlerForm_comp hΦ hf hd x a b

/-- The real part of a holomorphic function has the form zero. -/
theorem kahlerForm_re {f : E → ℂ} (hf : ContDiff ℝ 2 f) (hd : Differentiable ℂ f) :
    kahlerForm (fun y => (f y).re) y v w = 0 := by
  have h : fderiv ℝ (fderiv ℝ Complex.re) (f y) = 0 := by
    have e : fderiv ℝ Complex.re = fun _ => Complex.reCLM := funext fun z => Complex.reCLM.fderiv
    rw [e]
    simp
  have h1 := kahlerForm_comp (Φ := Complex.re) Complex.reCLM.contDiff hf hd y v w
  rwa [kahlerForm_eq (Φ := Complex.re) Complex.reCLM.contDiff, h, zero_apply, zero_apply,
    zero_apply, zero_apply, sub_zero] at h1

end Forms

section KahlerPotentials

variable {Φ : E → ℝ} {Y : Set E} {d : ℕ}

/-- **Complex submanifolds are symplectic** for every Kähler potential. -/
theorem isSymplecticSubmanifold_of_complex [FiniteDimensional ℂ E] (hΦ : IsKahlerPotential Φ)
    (hY : HigherBord.IsSubmanifold d Y)
    (h : ∀ y ∈ Y, ∀ v ∈ tangent Y y, Complex.I • v ∈ tangent Y y) :
    KahlerPotential.IsSymplecticSubmanifold Φ Y :=
  ⟨inferInstance, hΦ.contDiff, ⟨d, hY⟩, fun y hy v hv h0 => by
    by_contra hv0
    exact (hΦ.pos y v hv0).ne' (h0 _ (h y hy v hv))⟩

/-- The tangent spaces of a closed disc are those of the plane, but it is no submanifold. -/
theorem not_isSymplecticSubmanifold_closedBall : ¬KahlerPotential.IsSymplecticSubmanifold
    (fun z : ℂ => ‖z‖ ^ 2 / 4) (Metric.closedBall 0 1) := fun h =>
  EmbeddedKahler.Sanity.not_isSymplecticSubmanifold_closedBall
    (isSymplecticSubmanifold_flat_iff.1 h)

end KahlerPotentials

section Lagrangians

/-- The complex conjugation of `ℂ²`. -/
noncomputable def conjugation : EuclideanSpace ℂ (Fin 2) →L[ℝ] EuclideanSpace ℂ (Fin 2) :=
  (PiLp.continuousLinearEquiv 2 ℝ fun _ : Fin 2 => ℂ).symm.toContinuousLinearMap.comp
    (ContinuousLinearMap.pi fun i => Complex.conjCLE.toContinuousLinearMap.comp
      ((EuclideanSpace.proj i).restrictScalars ℝ))

theorem conjugation_apply (p : EuclideanSpace ℂ (Fin 2)) (i : Fin 2) :
    conjugation p i = conj (p i) := rfl

/-- **Real points form Lagrangians**: for every Kähler potential on `ℂ²` that does not change under
complex conjugation, the real points of the conic `z² + w² = 1` are a compact exact Lagrangian. -/
theorem isCompactExactLagrangian_realCircle {Φ : EuclideanSpace ℂ (Fin 2) → ℝ}
    (hΦ : IsKahlerPotential Φ) (hc : ∀ p, Φ (conjugation p) = Φ p) :
    KahlerPotential.IsCompactExactLagrangian Φ
      {p : EuclideanSpace ℂ (Fin 2) | p 0 ^ 2 + p 1 ^ 2 = 1}
      {p : EuclideanSpace ℂ (Fin 2) |
        p 0 ^ 2 + p 1 ^ 2 = 1 ∧ (p 0).im = 0 ∧ (p 1).im = 0} := by
  have h := EmbeddedKahler.Sanity.isCompactExactLagrangian_realCircle
  obtain ⟨d, hY⟩ := h.isSymplecticSubmanifold.exists_isSubmanifold
  -- real vectors at real points
  have hr : ∀ {p}, p ∈ EmbeddedKahler.Sanity.realCircle → conjugation p = p := fun hp => by
    ext i
    rw [conjugation_apply]
    fin_cases i
    exacts [Complex.conj_eq_iff_im.2 hp.2.1, Complex.conj_eq_iff_im.2 hp.2.2]
  have hv : ∀ {p}, p ∈ EmbeddedKahler.Sanity.realCircle →
      ∀ v ∈ tangent EmbeddedKahler.Sanity.realCircle p, conjugation v = v := fun hp v hv => by
    obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.1
      (EmbeddedKahler.Sanity.tangent_realCircle_le hp hv)
    rw [map_smul]
    congr 1
    ext i
    rw [conjugation_apply]
    fin_cases i <;> simp [EmbeddedKahler.Sanity.circleVelocity, Complex.conj_eq_iff_im, hp.2.1,
      hp.2.2]
  have hI : ∀ v, conjugation v = v → conjugation (Complex.I • v) = -(Complex.I • v) :=
    fun v hv => by
      ext i
      have := congrArg (fun q => q i) hv
      simp only [conjugation_apply] at this ⊢
      simp [this]
  have h1 : ∀ q u, fderiv ℝ Φ (conjugation q) (conjugation u) = fderiv ℝ Φ q u := fun q u => by
    have h2 : HasFDerivAt (fun q => Φ (conjugation q)) _ q :=
      (hΦ.contDiff.differentiable (by simp) _).hasFDerivAt.comp q conjugation.hasFDerivAt
    rw [← funext hc, h2.fderiv]
    simp [hc]
  have hd : Differentiable ℝ (fderiv ℝ Φ) :=
    ((contDiff_infty.1 hΦ.contDiff 2).fderiv_right (m := 1) (by norm_num)).differentiable (by simp)
  have h2 : ∀ q a u, fderiv ℝ (fderiv ℝ Φ) (conjugation q) (conjugation a) (conjugation u) =
      fderiv ℝ (fderiv ℝ Φ) q a u := fun q a u => by
    have h3 : HasFDerivAt (fun q => fderiv ℝ Φ (conjugation q) (conjugation u)) _ q :=
      ((hd _).hasFDerivAt.comp q conjugation.hasFDerivAt).clm_apply
        (hasFDerivAt_const (conjugation u) q)
    have h4 : HasFDerivAt (fun q => fderiv ℝ Φ q u) _ q :=
      (hd q).hasFDerivAt.clm_apply (hasFDerivAt_const u q)
    simp only [h1] at h3
    simpa using DFunLike.congr_fun (h3.unique h4) a
  refine ⟨isSymplecticSubmanifold_of_complex hΦ hY fun p hp v hv => ?_, h.subset, h.isCompact,
    h.exists_isSubmanifold, fun p hp v hv' w hw => ?_, fun _ => 0, contDiff_const,
    fun p hp v hv' => ?_⟩
  · have h3 := EmbeddedKahler.Sanity.conic_tangent_eq hp
    change v ∈ tangent EmbeddedKahler.Sanity.conic p at hv
    change Complex.I • v ∈ tangent EmbeddedKahler.Sanity.conic p
    rw [h3] at hv ⊢
    exact Submodule.smul_mem _ Complex.I hv
  · have h3 : ∀ v w, conjugation v = v → conjugation w = w →
        fderiv ℝ (fderiv ℝ Φ) p v (Complex.I • w) = 0 := fun v w hv hw => by
      have h4 := h2 p v (Complex.I • w)
      rw [hr hp, hv, hI w hw, map_neg] at h4
      linarith
    rw [kahlerForm_eq (contDiff_infty.1 hΦ.contDiff 2), h3 w v (hv hp w hw) (hv hp v hv'),
      h3 v w (hv hp v hv') (hv hp w hw), sub_zero]
  · have h4 := h1 p (Complex.I • v)
    rw [hr hp, hI v (hv hp v hv'), map_neg] at h4
    rw [liouvilleForm]
    simp
    linarith

/-- For the flat potential, the unit circle of the real plane of `ℂ²`, on which the form vanishes,
is no Lagrangian of this plane. -/
theorem not_isCompactExactLagrangian_realPlane :
    ¬KahlerPotential.IsCompactExactLagrangian (fun p => ‖p‖ ^ 2 / 4)
      {p : EuclideanSpace ℂ (Fin 2) | (p 0).im = 0 ∧ (p 1).im = 0}
      {p : EuclideanSpace ℂ (Fin 2) |
        p 0 ^ 2 + p 1 ^ 2 = 1 ∧ (p 0).im = 0 ∧ (p 1).im = 0} := fun h =>
  EmbeddedKahler.Sanity.not_isCompactExactLagrangian_realPlane
    (isCompactExactLagrangian_flat_iff.1 h)

end Lagrangians

section Isotopies

variable {Φ : E → ℝ} {Y L L' : Set E} {f f' g : E → E}

/-- Hamiltonian isotopy is an equivalence relation of subsets. -/
theorem areHamiltonianIsotopic_equivalence (hY : KahlerPotential.IsSymplecticSubmanifold Φ Y) :
    Equivalence fun L L' : {L : Set E // L ⊆ Y} =>
      KahlerPotential.AreHamiltonianIsotopic Φ Y L L' :=
  ⟨fun L => .refl hY L.2, fun h => h.symm, fun h h' => h.trans h'⟩

/-- Hamiltonian isotopic subsets lie in the submanifold. -/
theorem subset_of_areHamiltonianIsotopic (h : KahlerPotential.AreHamiltonianIsotopic Φ Y L L') :
    L ⊆ Y ∧ L' ⊆ Y :=
  ⟨h.1, h.subset⟩

/-- **Compact support:** Hamiltonian isotopic subsets agree outside a compact subset. -/
theorem exists_diff_eq_of_areHamiltonianIsotopic
    (h : KahlerPotential.AreHamiltonianIsotopic Φ Y L L') :
    ∃ K ⊆ Y, IsCompact K ∧ L \ K = L' \ K := by
  obtain ⟨hL, H, Θ, ⟨hΘ, K, hKY, hK, h0⟩, rfl⟩ := h
  have h1 : ∀ y ∈ Y, y ∉ K → Θ 1 y = y := fun y hy hyK => by
    have hc : ContinuousOn (fun s => Θ s y) (Icc 0 1) := fun s hs => by
      obtain ⟨V, -, hV, -⟩ := hΘ.exists_velocity y hy s hs
      exact hV.continuousWithinAt
    -- a point off the support has the velocity zero
    have hd : ∀ s ∈ Icc (0 : ℝ) 1, Θ s y ∉ K →
        HasDerivWithinAt (fun s => Θ s y) 0 (Icc 0 1) s := fun s hs hsK => by
      obtain ⟨V, hV, hVd, hw⟩ := hΘ.exists_velocity y hy s hs
      have h2 : H s =ᶠ[𝓝[Y] (Θ s y)] fun _ => 0 := by
        filter_upwards [self_mem_nhdsWithin,
          mem_nhdsWithin_of_mem_nhds (hK.isClosed.isOpen_compl.mem_nhds hsK)] with z hz hzK
        exact h0 s hs z hz hzK
      rwa [hΘ.isSymplecticSubmanifold.nondegenerate _ ((hΘ.bijOn s hs).mapsTo hy) V hV
        fun w hw' => by
          rw [hw w hw', h2.fderivWithin_eq (h2.eq_of_nhdsWithin ((hΘ.bijOn s hs).mapsTo hy))]
          simp] at hVd
    refine IsClosed.Icc_subset_of_forall_mem_nhdsWithin (a := (0 : ℝ)) (s := {s | Θ s y = y}) ?_
      (hΘ.map_zero y hy) (fun s hs => ?_) (right_mem_Icc.2 zero_le_one)
    · rw [inter_comm]
      exact hc.preimage_isClosed_of_isClosed isClosed_Icc isClosed_singleton
    · have h2 : Icc (0 : ℝ) 1 ∈ 𝓝[≥] s := Icc_mem_nhdsGE_of_mem hs.2
      have h3 : Θ s y ∈ Kᶜ := by rwa [show Θ s y = y from hs.1]
      obtain ⟨u, hu, hsu⟩ := mem_nhdsGE_iff_exists_Icc_subset.1 (inter_mem h2
        (nhdsWithin_le_of_mem h2 (hc s (Ico_subset_Icc_self hs.2)
          (hK.isClosed.isOpen_compl.mem_nhds h3))))
      have h4 : ∀ r ∈ Icc s u, HasDerivWithinAt (fun s => Θ s y) 0 (Icc s u) r := fun r hr =>
        (hd r (hsu hr).1 (hsu hr).2).mono fun r hr => (hsu hr).1
      filter_upwards [Ioo_mem_nhdsGT hu] with r hr
      exact (constant_of_derivWithin_zero (fun r hr => (h4 r hr).differentiableWithinAt)
        (fun r hr => (h4 r (Ico_subset_Icc_self hr)).derivWithin
          (uniqueDiffOn_Icc hu r (Ico_subset_Icc_self hr))) r (Ioo_subset_Icc_self hr)).trans hs.1
  have hb := hΘ.bijOn 1 (right_mem_Icc.2 zero_le_one)
  refine ⟨K, hKY, hK, Subset.antisymm (fun y hy => ⟨⟨y, hy.1, h1 y (hL hy.1) hy.2⟩, hy.2⟩) ?_⟩
  rintro _ ⟨⟨y, hy, rfl⟩, hyK⟩
  have h2 := hb.injOn (hb.mapsTo (hL hy)) (hL hy) (h1 _ (hb.mapsTo (hL hy)) hyK)
  exact ⟨h2.symm ▸ hy, hyK⟩

theorem isExactSymplectomorphism_id (hY : KahlerPotential.IsSymplecticSubmanifold Φ Y) :
    KahlerPotential.IsExactSymplectomorphism Φ Y id :=
  .id hY

/-- Exact symplectomorphisms are closed under composition. -/
theorem isExactSymplectomorphism_comp (hg : KahlerPotential.IsExactSymplectomorphism Φ Y g)
    (hf : KahlerPotential.IsExactSymplectomorphism Φ Y f) :
    KahlerPotential.IsExactSymplectomorphism Φ Y (g ∘ f) :=
  hg.comp hf

/-- The inverse of an exact symplectomorphism is one. -/
theorem exists_inverse_isExactSymplectomorphism
    (hf : KahlerPotential.IsExactSymplectomorphism Φ Y f) :
    ∃ g, InvOn g f Y Y ∧ KahlerPotential.IsExactSymplectomorphism Φ Y g :=
  hf.exists_symm.imp fun _ h => h.symm

/-- Exact symplectomorphisms carry compact exact Lagrangians to compact exact Lagrangians. -/
theorem isCompactExactLagrangian_image (hf : KahlerPotential.IsExactSymplectomorphism Φ Y f)
    (h : KahlerPotential.IsCompactExactLagrangian Φ Y L) :
    KahlerPotential.IsCompactExactLagrangian Φ Y (f '' L) := by
  have := h.isSymplecticSubmanifold.finiteDimensional
  have hΦ : ContDiff ℝ 2 Φ := contDiff_infty.1 h.isSymplecticSubmanifold.contDiff 2
  obtain ⟨D, hD⟩ := h.isSymplecticSubmanifold.exists_isSubmanifold
  obtain ⟨d, hL, hd⟩ := h.exists_isSubmanifold
  obtain ⟨g, hgm, hg, hgs⟩ := hf.exists_mapsTo_inverse
  obtain ⟨k, hk, hkf⟩ := hf.exists_primitive
  obtain ⟨l, hl, hlL⟩ := h.exists_primitive
  have hm := hf.bijOn.mapsTo
  obtain ⟨F, hF, hFf⟩ :=
    EmbeddedKahler.Sanity.exists_contDiff_eqOn hD h.isCompact h.subset hf.contDiffOn
  have hT : ∀ y, tangent L y ≤ tangent Y y := fun y =>
    Submodule.span_mono (tangentConeAt_mono h.subset)
  have hFd : ∀ y ∈ L, ∀ v ∈ tangent L y, fderiv ℝ F y v = fderivWithin ℝ f Y y v :=
    fun y hy v hv => EmbeddedKahler.Sanity.eq_of_mem_tangent
      (hF.differentiable (by simp) y).hasFDerivAt.hasFDerivWithinAt
      ((hf.contDiffOn.differentiableOn (by simp) y (h.subset hy)).hasFDerivWithinAt.mono h.subset)
      hFf.eventuallyEq_nhdsWithin hy hv
  obtain ⟨hFL, hFT⟩ := FurtherTheory.SymplecticKhovanov.isSubmanifold_image h.isCompact hL hF
    (fun y hy y' hy' he => hf.bijOn.injOn (h.subset hy) (h.subset hy')
      ((hFf hy).symm.trans (he.trans (hFf hy')))) fun y hy v hv h0 =>
    h.isSymplecticSubmanifold.nondegenerate y (h.subset hy) v (hT y hv) fun w hw => by
      rw [← hf.kahlerForm_map y (h.subset hy) v (hT y hv) w hw, ← hFd y hy v hv, h0,
        ← zero_smul ℝ (0 : E), kahlerForm_smul_left hΦ, zero_mul]
  obtain ⟨p, hp, hpf⟩ := EmbeddedKahler.Sanity.exists_contDiff_eqOn hD
    (h.isCompact.image_of_continuousOn (hf.contDiffOn.continuousOn.mono h.subset))
    ((image_mono h.subset).trans hm.image_subset) ((hl.contDiffOn.add hk).comp hgs hgm)
  rw [← hFf.image_eq]
  refine ⟨h.isSymplecticSubmanifold, ?_, h.isCompact.image hF.continuous, ⟨d, hFL, ?_⟩, ?_, p, hp,
    ?_⟩
  · rw [hFf.image_eq]
    exact (image_mono h.subset).trans hm.image_subset
  · rintro _ ⟨y, hy, rfl⟩
    rw [hFf hy, EmbeddedKahler.Sanity.finrank_tangent hD (hm (h.subset hy)),
      ← EmbeddedKahler.Sanity.finrank_tangent hD (h.subset hy), hd y hy]
  · rintro _ ⟨y, hy, rfl⟩ v hv w hw
    rw [hFT y hy] at hv hw
    obtain ⟨v, hv, rfl⟩ := hv
    obtain ⟨w, hw, rfl⟩ := hw
    simp only [ContinuousLinearMap.coe_coe]
    rw [hFf hy, hFd y hy v hv, hFd y hy w hw,
      hf.kahlerForm_map y (h.subset hy) v (hT y hv) w (hT y hw)]
    exact h.kahlerForm_eq_zero y hy v hv w hw
  · rintro _ ⟨y, hy, rfl⟩ v hv
    rw [hFT y hy] at hv
    obtain ⟨v, hv, rfl⟩ := hv
    have h1 : EqOn (p ∘ F) (l + k) L := fun z hz => by
      have h2 := hpf (mem_image_of_mem f hz)
      simpa [hFf hz, hg.1 (h.subset hz)] using h2
    have h2 := EmbeddedKahler.Sanity.eq_of_mem_tangent
      ((hp.differentiable (by simp) (F y)).hasFDerivAt.comp y
        (hF.differentiable (by simp) y).hasFDerivAt).hasFDerivWithinAt
      ((hl.differentiable (by simp) y).hasFDerivAt.hasFDerivWithinAt.add
        ((hk.differentiableOn (by simp) y (h.subset hy)).hasFDerivWithinAt.mono h.subset))
      h1.eventuallyEq_nhdsWithin hy hv
    have h3 := hkf y (h.subset hy) v (hT y hv)
    simp only [ContinuousLinearMap.coe_coe]
    simp only [ContinuousLinearMap.comp_apply, add_apply, hlL y hy v hv, ← h3] at h2
    rw [h2, hFf hy, hFd y hy v hv]
    ring

/-- Hamiltonian isotopy is an equivalence relation of exact symplectomorphisms. -/
theorem areHamiltonianIsotopicMaps_equivalence :
    Equivalence fun f f' : {f : E → E // KahlerPotential.IsExactSymplectomorphism Φ Y f} =>
      KahlerPotential.AreHamiltonianIsotopicMaps Φ Y f f' :=
  ⟨fun f => .refl f.2, fun {_ f'} h => h.symm f'.2, fun h h' => h.trans h'⟩

/-- Nothing moves on a discrete submanifold. -/
theorem eq_of_areHamiltonianIsotopic_finite (hY : Y.Finite)
    (h : KahlerPotential.AreHamiltonianIsotopic Φ Y L L') : L = L' := by
  obtain ⟨hL, H, Θ, hΘ, rfl⟩ := h
  have h1 : EqOn (Θ 1) id L := fun y hy => by
    have h2 := isPreconnected_Icc.constant_of_mapsTo (f := fun s => Θ s y) hY.isDiscrete
      (fun s hs => by
        obtain ⟨V, -, hV, -⟩ := hΘ.1.exists_velocity y (hL hy) s hs
        exact hV.continuousWithinAt) (fun s hs => (hΘ.1.bijOn s hs).mapsTo (hL hy))
      (right_mem_Icc.2 zero_le_one) (left_mem_Icc.2 zero_le_one)
    exact h2.trans (hΘ.1.map_zero y (hL hy))
  rw [h1.image_eq, image_id]

/-- Let a one-parameter group of complex linear maps with the generator `A` preserve the potential
and the submanifold.  It is the flow of the function `dΦ(i A y)`.  The flow of `f(dΦ(i A y))` runs
along the same curves with the speed `f'(dΦ(i A y))`. -/
theorem isExactHamiltonianIsotopy_linear (hY : KahlerPotential.IsSymplecticSubmanifold Φ Y)
    {A : E →L[ℂ] E} {g : ℝ → E → E} (h0 : ∀ y, g 0 y = y)
    (hadd : ∀ s t y, g s (g t y) = g (s + t) y)
    (hg : ∀ y s, HasDerivAt (fun r => g r y) (A (g s y)) s) (hgΦ : ∀ s y, Φ (g s y) = Φ y)
    (hgY : ∀ s, MapsTo (g s) Y Y) {f : ℝ → ℝ} (hf : ContDiff ℝ ∞ f) :
    KahlerPotential.IsExactHamiltonianIsotopy Φ Y (fun _ y => f (fderiv ℝ Φ y (Complex.I • A y)))
      fun s y => g (s * deriv f (fderiv ℝ Φ y (Complex.I • A y))) y := by
  have hΦ : ContDiff ℝ 2 Φ := contDiff_infty.1 hY.contDiff 2
  have hd : Differentiable ℝ (fderiv ℝ Φ) :=
    (hΦ.fderiv_right (m := 1) (by norm_num)).differentiable (by simp)
  let R : E →L[ℝ] E := A.restrictScalars ℝ
  -- the potential is constant along the group
  have h1 : ∀ y, fderiv ℝ Φ y (A y) = 0 := fun y => by
    have h2 := (hΦ.differentiable (by simp) (g 0 y)).hasFDerivAt.comp_hasDerivAt 0 (hg y 0)
    rw [h0] at h2
    exact h2.unique ((hasDerivAt_const (0 : ℝ) (Φ y)).congr_of_eventuallyEq
      (.of_forall fun s => hgΦ s y))
  have h2 : ∀ y w, fderiv ℝ (fderiv ℝ Φ) y w (A y) = -fderiv ℝ Φ y (A w) := fun y w => by
    have h3 := ((hd y).hasFDerivAt.clm_apply (R.hasFDerivAt (x := y))).unique
      ((hasFDerivAt_const (0 : ℝ) y).congr_of_eventuallyEq (.of_forall h1))
    have h4 := DFunLike.congr_fun h3 w
    simp [R] at h4
    linarith
  let B : E →L[ℝ] E := (Complex.I • A).restrictScalars ℝ
  let H : E → ℝ := fun y => fderiv ℝ Φ y (B y)
  have h3 : ∀ y, HasFDerivAt H ((fderiv ℝ Φ y).comp B + (fderiv ℝ (fderiv ℝ Φ) y).flip (B y)) y :=
    fun y => (hd y).hasFDerivAt.clm_apply B.hasFDerivAt
  have h4 : ContDiff ℝ ∞ H :=
    (hY.contDiff.fderiv_right (m := ∞) (by simp)).clm_apply B.contDiff
  -- the generator is the field of the function
  have h5 : ∀ y w, kahlerForm Φ y (A y) w = fderiv ℝ H y w := fun y w => by
    have hs : IsSymmSndFDerivAt ℝ Φ y := hΦ.contDiffAt.isSymmSndFDerivAt (by simp)
    rw [kahlerForm_eq hΦ, hs.eq (A y), h2, A.map_smul, (h3 y).fderiv]
    simp [B]
    ring
  have h6 : ∀ t y, H (g t y) = H y := fun t y => by
    have h7 : ∀ s, HasDerivAt (fun r => H (g r y)) 0 s := fun s => by
      have h8 := (h3 (g s y)).differentiableAt.hasFDerivAt.comp_hasDerivAt s (hg y s)
      rwa [← h5, self_eq_neg.1 kahlerForm_swap] at h8
    rw [← is_const_of_deriv_eq_zero (fun s => (h7 s).differentiableAt) (fun s => (h7 s).deriv) 0 t,
      h0]
  have h7 : ContDiff ℝ ∞ (f ∘ H) := hf.comp h4
  have hb : ∀ s, MapsTo (fun y => g (s * deriv f (H y)) y) Y Y := fun s y hy => hgY _ hy
  have hi : ∀ s, LeftInvOn (fun y => g (-s * deriv f (H y)) y)
      (fun y => g (s * deriv f (H y)) y) Y := fun s y _ => by
    simp only [h6, hadd]
    rw [← add_mul, neg_add_cancel, zero_mul, h0]
  change KahlerPotential.IsExactHamiltonianIsotopy Φ Y (fun _ => f ∘ H) fun s y =>
    g (s * deriv f (H y)) y
  refine ⟨hY, (h7.comp contDiff_snd).contDiffOn, fun y _ => ?_, fun s _ =>
    InvOn.bijOn ⟨hi s, by simpa only [neg_neg] using hi (-s)⟩ (hb s) (hb (-s)),
    fun y hy s _ => ?_⟩
  · rw [zero_mul, h0]
  · have h8 : ∀ c, c • A (g (s * c) y) ∈ tangent Y (g (s * c) y) ∧
        HasDerivAt (fun r => g (r * c) y) (c • A (g (s * c) y)) s := fun c => by
      have h9 : HasDerivAt (fun r => g (r * c) y) (c • A (g (s * c) y)) s :=
        HasDerivAt.scomp (h := fun r => r * c) s (hg y (s * c)) (hasDerivAt_mul_const c)
      have h10 := EmbeddedKahler.Sanity.velocity_mem_tangent h9 fun r => hgY (r * c) hy
      exact ⟨h10, h9⟩
    refine ⟨_, (h8 _).1, (h8 _).2.hasDerivWithinAt, fun w hw => ?_⟩
    rw [kahlerForm_smul_left hΦ, h5, fderivWithin_eq_of_mem_tangent
      (h7.differentiable (by simp) _).hasFDerivAt.hasFDerivWithinAt hw,
      fderiv_comp _ (hf.differentiable (by simp) _) (h4.differentiable (by simp) _),
      ContinuousLinearMap.comp_apply, fderiv_eq_smul_deriv, h6, smul_eq_mul, mul_comm]

end Isotopies

section Plane

/-! The potential `cosh x` of the plane has the form `cosh x dx ∧ dy` with the primitive
`sinh x dy`. -/

theorem hasFDerivAt_cosh (z : ℂ) :
    HasFDerivAt (fun z : ℂ => Real.cosh z.re) (Real.sinh z.re • Complex.reCLM) z :=
  (Real.hasDerivAt_cosh z.re).comp_hasFDerivAt z Complex.reCLM.hasFDerivAt

theorem liouvilleForm_cosh (z v : ℂ) :
    KahlerPotential.liouvilleForm (fun z : ℂ => Real.cosh z.re) z v = Real.sinh z.re * v.im := by
  rw [KahlerPotential.liouvilleForm, (hasFDerivAt_cosh z).fderiv]
  simp

theorem kahlerForm_cosh (z v w : ℂ) : kahlerForm (fun z : ℂ => Real.cosh z.re) z v w =
    Real.cosh z.re * (v.re * w.im - v.im * w.re) := by
  have h : ∀ v w : ℂ, fderiv ℝ (fun z => KahlerPotential.liouvilleForm
      (fun z : ℂ => Real.cosh z.re) z w) z v = Real.cosh z.re * v.re * w.im := fun v w => by
    simp only [liouvilleForm_cosh]
    have h1 := ((Real.hasDerivAt_sinh z.re).comp_hasFDerivAt z Complex.reCLM.hasFDerivAt).mul_const
      w.im
    refine (DFunLike.congr_fun h1.fderiv v).trans ?_
    simp
    ring
  rw [kahlerForm, h, h]
  ring

theorem isKahlerPotential_cosh : IsKahlerPotential fun z : ℂ => Real.cosh z.re :=
  ⟨Real.contDiff_cosh.comp Complex.reCLM.contDiff, fun z v hv => by
    have h : 0 < v.re * v.re + v.im * v.im := by
      rw [← Complex.normSq_apply]
      exact Complex.normSq_pos.2 hv
    rw [kahlerForm_cosh]
    refine mul_pos (Real.cosh_pos _) ?_
    simpa using h⟩

/-- The plane is symplectic for this form. -/
theorem isSymplecticSubmanifold_cosh :
    KahlerPotential.IsSymplecticSubmanifold (fun z : ℂ => Real.cosh z.re) univ :=
  have ⟨_, h⟩ := (EmbeddedKahler.Sanity.isSymplecticSubmanifold_of_isOpen
    (isOpen_univ (X := ℂ))).exists_isSubmanifold
  isSymplecticSubmanifold_of_complex isKahlerPotential_cosh h fun y _ v _ => by
    rw [EmbeddedKahler.Sanity.tangent_univ]
    trivial

/-- The flow of the height `y`: points move to the right, more slowly where `cosh x` is large. -/
noncomputable def slide (s : ℝ) (z : ℂ) : ℂ := Real.arsinh (Real.sinh z.re + s) + z.im * Complex.I

theorem slide_re (s : ℝ) (z : ℂ) : (slide s z).re = Real.arsinh (Real.sinh z.re + s) := by
  simp [slide]

theorem hasDerivAt_slide (s : ℝ) (z : ℂ) :
    HasDerivAt (fun r => slide r z) ((Real.cosh (slide s z).re)⁻¹ : ℝ) s := by
  refine ((Real.hasDerivAt_arsinh (Real.sinh z.re + s)).comp s
    ((hasDerivAt_id s).const_add (Real.sinh z.re))).ofReal_comp.add_const (z.im * Complex.I)
    |>.congr_deriv ?_
  rw [slide_re, Real.cosh_arsinh, mul_one]

theorem slide_slide (s t : ℝ) (z : ℂ) : slide s (slide t z) = slide (s + t) z := by
  simp [slide, add_assoc, add_comm s t]

theorem slide_zero (z : ℂ) : slide 0 z = z := by
  simp [slide]

theorem isExactHamiltonianIsotopy_slide :
    KahlerPotential.IsExactHamiltonianIsotopy (fun z : ℂ => Real.cosh z.re) univ (fun _ z => z.im)
      slide := by
  refine ⟨isSymplecticSubmanifold_cosh, (Complex.imCLM.contDiff.comp contDiff_snd).contDiffOn,
    fun z _ => slide_zero z, fun s _ => InvOn.bijOn (f' := slide (-s))
      ⟨fun z _ => by rw [slide_slide, neg_add_cancel, slide_zero],
        fun z _ => by rw [slide_slide, add_neg_cancel, slide_zero]⟩
      (mapsTo_univ _ _) (mapsTo_univ _ _), fun z _ s _ => ⟨_, ?_,
        (hasDerivAt_slide s z).hasDerivWithinAt, fun w hw => ?_⟩⟩
  · rw [EmbeddedKahler.Sanity.tangent_univ]
    trivial
  · have h1 : fderiv ℝ (fun z : ℂ => z.im) (slide s z) w = w.im :=
      DFunLike.congr_fun Complex.imCLM.fderiv w
    rw [kahlerForm_cosh, fderivWithin_univ, h1, Complex.ofReal_re, Complex.ofReal_im, zero_mul,
      sub_zero, mul_inv_cancel_left₀ (Real.cosh_pos _).ne']

/-- The translation by `i s` is the flow of `-sinh x`. -/
theorem isExactHamiltonianIsotopy_lift :
    KahlerPotential.IsExactHamiltonianIsotopy (fun z : ℂ => Real.cosh z.re) univ
      (fun _ z => -Real.sinh z.re) fun s z => z + s * Complex.I := by
  have h1 : ContDiff ℝ ∞ fun z : ℂ => -Real.sinh z.re :=
    (Real.contDiff_sinh.comp Complex.reCLM.contDiff).neg
  refine ⟨isSymplecticSubmanifold_cosh, (h1.comp contDiff_snd).contDiffOn, fun z _ => by simp,
    fun s _ => InvOn.bijOn (f' := fun z => z - s * Complex.I)
      ⟨fun z _ => by simp, fun z _ => by simp⟩ (mapsTo_univ _ _) (mapsTo_univ _ _),
    fun z _ s _ => ⟨Complex.I, ?_, ?_, fun w hw => ?_⟩⟩
  · rw [EmbeddedKahler.Sanity.tangent_univ]
    trivial
  · simpa using ((hasDerivAt_id s).ofReal_comp.mul_const Complex.I).const_add z |>.hasDerivWithinAt
  · have h2 := ((Real.hasDerivAt_sinh (z + s * Complex.I).re).comp_hasFDerivAt (z + s * Complex.I)
      Complex.reCLM.hasFDerivAt).neg
    rw [kahlerForm_cosh, fderivWithin_univ]
    refine Eq.trans ?_ (DFunLike.congr_fun h2.fderiv w).symm
    simp

/-- The flow of the height consists of exact symplectomorphisms. -/
theorem isExactSymplectomorphism_slide (s : ℝ) :
    KahlerPotential.IsExactSymplectomorphism (fun z : ℂ => Real.cosh z.re) univ (slide s) := by
  have hs : ∀ s, ContDiff ℝ ∞ (slide s) := fun s =>
    (Complex.ofRealCLM.contDiff.comp (Real.contDiff_arsinh.comp
      ((Real.contDiff_sinh.comp Complex.reCLM.contDiff).add contDiff_const))).add
      ((Complex.ofRealCLM.contDiff.comp Complex.imCLM.contDiff).mul contDiff_const)
  have hinv : InvOn (slide (-s)) (slide s) univ univ :=
    ⟨fun z _ => by rw [slide_slide, neg_add_cancel, slide_zero],
      fun z _ => by rw [slide_slide, add_neg_cancel, slide_zero]⟩
  have hd : ∀ z v, fderivWithin ℝ (slide s) univ z v =
      ⟨(Real.cosh (slide s z).re)⁻¹ * (Real.cosh z.re * v.re), v.im⟩ := fun z v => by
    have h1 := (Complex.ofRealCLM.hasFDerivAt.comp z ((Real.hasDerivAt_arsinh
      (Real.sinh z.re + s)).comp_hasFDerivAt z (((Real.hasDerivAt_sinh z.re).comp_hasFDerivAt z
        Complex.reCLM.hasFDerivAt).add_const s))).add
      ((Complex.ofRealCLM.hasFDerivAt.comp z Complex.imCLM.hasFDerivAt).mul_const Complex.I)
    rw [fderivWithin_univ, slide_re, Real.cosh_arsinh]
    refine (DFunLike.congr_fun h1.fderiv v).trans (Complex.ext ?_ ?_) <;> simp
  refine ⟨isSymplecticSubmanifold_cosh, (hs s).contDiffOn, ⟨_, hinv, (hs _).contDiffOn⟩,
    fun z _ v _ w _ => ?_, ⟨fun z => s * z.im, (contDiff_const.mul
      Complex.imCLM.contDiff).contDiffOn, fun z _ v _ => ?_⟩,
    hinv.bijOn (mapsTo_univ _ _) (mapsTo_univ _ _)⟩
  · have h1 := (Real.cosh_pos (slide s z).re).ne'
    rw [hd, hd, kahlerForm_cosh, kahlerForm_cosh]
    field_simp
  · have h1 : fderiv ℝ (fun z : ℂ => s * z.im) z v = s * v.im :=
      DFunLike.congr_fun (Complex.imCLM.hasFDerivAt.const_mul s).fderiv v
    rw [hd, liouvilleForm_cosh, liouvilleForm_cosh, slide_re, Real.sinh_arsinh, fderivWithin_univ,
      h1]
    simp
    ring

/-- They are isotopic to the identity, though they move every point. -/
theorem areHamiltonianIsotopicMaps_slide :
    KahlerPotential.AreHamiltonianIsotopicMaps (fun z : ℂ => Real.cosh z.re) univ id (slide 1) :=
  ⟨.id isSymplecticSubmanifold_cosh, _, _, isExactHamiltonianIsotopy_slide, fun _ _ => rfl⟩

/-- A translation of the plane to the right is a symplectomorphism for the flat form, but not for
this one. -/
theorem not_isExactSymplectomorphism_cosh :
    ¬ KahlerPotential.IsExactSymplectomorphism (fun z : ℂ => Real.cosh z.re) univ
      fun z => z + 1 := fun h => by
  have h1 := h.kahlerForm_map 0 trivial 1 (by rw [EmbeddedKahler.Sanity.tangent_univ]; trivial)
    Complex.I (by rw [EmbeddedKahler.Sanity.tangent_univ]; trivial)
  simp [kahlerForm_cosh, fderivWithin_univ] at h1
  exact (Real.one_lt_cosh.2 one_ne_zero).ne' h1

/-- For the constant function the form is zero, and every motion would be a flow. -/
theorem not_isExactHamiltonianIsotopy_zero :
    ¬KahlerPotential.IsExactHamiltonianIsotopy (fun _ : ℂ => 0) univ (fun _ _ => 0)
      fun s y => y + s := fun h => by
  refine one_ne_zero (α := ℂ) (h.isSymplecticSubmanifold.nondegenerate 0 trivial 1 ?_ ?_)
  · rw [EmbeddedKahler.Sanity.tangent_univ]
    trivial
  · simp [kahlerForm, KahlerPotential.liouvilleForm]

/-- It would be preserved by every diffeomorphism. -/
theorem not_isExactSymplectomorphism_zero :
    ¬KahlerPotential.IsExactSymplectomorphism (fun _ : ℂ => 0) univ fun y => 2 * y := fun h => by
  refine one_ne_zero (α := ℂ) (h.isSymplecticSubmanifold.nondegenerate 0 trivial 1 ?_ ?_)
  · rw [EmbeddedKahler.Sanity.tangent_univ]
    trivial
  · simp [kahlerForm, KahlerPotential.liouvilleForm]

end Plane

section Sphere

/-! The potential `log (1 + |z|²)` gives the plane the area form of a round sphere. -/

theorem liouvilleForm_sphere (z v : ℂ) :
    KahlerPotential.liouvilleForm (fun z : ℂ => Real.log (1 + ‖z‖ ^ 2)) z v =
      2 * (z.re * v.im - z.im * v.re) * (1 + ‖z‖ ^ 2)⁻¹ := by
  have h : HasFDerivAt (fun z : ℂ => Real.log (1 + ‖z‖ ^ 2)) _ z :=
    ((hasStrictFDerivAt_norm_sq z).hasFDerivAt.const_add 1).log (by positivity)
  rw [KahlerPotential.liouvilleForm, h.fderiv]
  simp [Complex.inner]
  ring

theorem kahlerForm_sphere (z v w : ℂ) :
    kahlerForm (fun z : ℂ => Real.log (1 + ‖z‖ ^ 2)) z v w =
      4 * (v.re * w.im - v.im * w.re) / (1 + ‖z‖ ^ 2) ^ 2 := by
  have h : ∀ v w : ℂ, fderiv ℝ (fun z => KahlerPotential.liouvilleForm
      (fun z : ℂ => Real.log (1 + ‖z‖ ^ 2)) z w) z v =
        2 * (v.re * w.im - v.im * w.re) * (1 + ‖z‖ ^ 2)⁻¹ -
          4 * (z.re * w.im - z.im * w.re) * (z.re * v.re + z.im * v.im) / (1 + ‖z‖ ^ 2) ^ 2 :=
    fun v w => by
      simp only [liouvilleForm_sphere]
      have h1 := (((Complex.reCLM.hasFDerivAt (x := z)).mul_const w.im).sub
        (Complex.imCLM.hasFDerivAt.mul_const w.re)).const_mul 2
      have h2 := (hasDerivAt_inv (by positivity : 1 + ‖z‖ ^ 2 ≠ 0)).comp_hasFDerivAt z
        ((hasStrictFDerivAt_norm_sq z).hasFDerivAt.const_add 1)
      refine (DFunLike.congr_fun (h1.mul h2).fderiv v).trans ?_
      simp [Complex.inner]
      ring
  rw [kahlerForm, h, h]
  have h1 : (1 + ‖z‖ ^ 2) ≠ 0 := by positivity
  have h2 : ‖z‖ ^ 2 = z.re * z.re + z.im * z.im := by
    rw [← Complex.normSq_apply, Complex.normSq_eq_norm_sq]
  field_simp
  rw [h2]
  ring

theorem hasFDerivAt_inv {z : ℂ} (hz : z ≠ 0) (v : ℂ) :
    fderivWithin ℝ (fun z : ℂ => z⁻¹) {0}ᶜ z v = -(v / z ^ 2) := by
  rw [fderivWithin_of_isOpen isOpen_compl_singleton hz]
  refine (DFunLike.congr_fun ((hasDerivAt_inv hz).hasFDerivAt.restrictScalars ℝ).fderiv v).trans ?_
  simp
  ring

/-- **Exactness is a condition of its own:** the half turn of the sphere that exchanges the poles,
`z ↦ 1 / z`, preserves the area form of the sphere without its poles, but it is not exact. -/
theorem not_isExactSymplectomorphism_inv :
    KahlerPotential.IsSymplecticSubmanifold (fun z : ℂ => Real.log (1 + ‖z‖ ^ 2)) {0}ᶜ ∧
      (∀ z : ℂ, z ≠ 0 → ∀ v w : ℂ,
        kahlerForm (fun z : ℂ => Real.log (1 + ‖z‖ ^ 2)) z⁻¹ (-(v / z ^ 2)) (-(w / z ^ 2)) =
          kahlerForm (fun z : ℂ => Real.log (1 + ‖z‖ ^ 2)) z v w) ∧
      ¬KahlerPotential.IsExactSymplectomorphism (fun z : ℂ => Real.log (1 + ‖z‖ ^ 2)) {0}ᶜ
        fun z => z⁻¹ := by
  have hΦ : IsKahlerPotential fun z : ℂ => Real.log (1 + ‖z‖ ^ 2) :=
    ⟨(contDiff_const.add (contDiff_norm_sq ℝ)).log fun z => by positivity, fun z v hv => by
      have h : 0 < v.re * v.re + v.im * v.im := by
        rw [← Complex.normSq_apply]
        exact Complex.normSq_pos.2 hv
      rw [kahlerForm_sphere]
      refine div_pos (mul_pos (by norm_num) ?_) (by positivity)
      simpa using h⟩
  refine ⟨?_, fun z hz v w => ?_, fun h => ?_⟩
  · obtain ⟨_, h⟩ := (EmbeddedKahler.Sanity.isSymplecticSubmanifold_of_isOpen
      (isOpen_compl_singleton (x := (0 : ℂ)))).exists_isSubmanifold
    refine isSymplecticSubmanifold_of_complex hΦ h fun y hy v _ => ?_
    rw [EmbeddedKahler.Sanity.tangent_of_isOpen isOpen_compl_singleton hy]
    trivial
  · have h1 : ∀ a b : ℂ, a.re * b.im - a.im * b.re = (starRingEnd ℂ a * b).im := fun a b => by
      simp
      ring
    have h2 : starRingEnd ℂ (-(v / z ^ 2)) * -(w / z ^ 2) =
        ((‖z‖ ^ 4)⁻¹ : ℝ) * (starRingEnd ℂ v * w) := by
      have h3 : ((‖z‖ ^ 4 : ℝ) : ℂ) = starRingEnd ℂ z ^ 2 * z ^ 2 := by
        rw [← mul_pow, Complex.conj_mul', ← pow_mul]
        push_cast
        rfl
      rw [Complex.ofReal_inv, h3, map_neg, map_div₀, map_pow]
      field_simp
    have h3 : ‖z‖ ≠ 0 := norm_ne_zero_iff.2 hz
    rw [kahlerForm_sphere, kahlerForm_sphere, h1, h1, h2, Complex.im_ofReal_mul, norm_inv]
    field_simp
    ring
  · obtain ⟨k, hk, hd⟩ := h.exists_primitive
    have h1 : ∀ t : ℝ, HasDerivAt (fun t : ℝ => k (Complex.exp (t * Complex.I))) (-2) t :=
      fun t => by
        have hz := Complex.exp_ne_zero (t * Complex.I)
        have h2 : HasDerivAt (fun t : ℝ => Complex.exp (t * Complex.I))
            (Complex.exp (t * Complex.I) * Complex.I) t := by
          simpa using ((hasDerivAt_id t).ofReal_comp.mul_const Complex.I).cexp
        have h3 := ((hk.contDiffAt (isOpen_compl_singleton.mem_nhds hz)).differentiableAt
          (by simp)).hasFDerivAt.comp_hasDerivAt t h2
        refine h3.congr_deriv ?_
        rw [← fderivWithin_of_isOpen isOpen_compl_singleton hz, ← hd _ hz _ (by
          rw [EmbeddedKahler.Sanity.tangent_of_isOpen isOpen_compl_singleton hz]
          trivial), hasFDerivAt_inv hz, liouvilleForm_sphere, liouvilleForm_sphere]
        have h4 : ∀ w : ℂ, ‖w‖ = 1 → w.re * (w * Complex.I).im - w.im * (w * Complex.I).re = 1 :=
          fun w hw => by
            have h5 := Complex.normSq_eq_norm_sq w
            rw [Complex.normSq_apply, hw] at h5
            simp
            linarith
        have h5 := Complex.norm_exp_ofReal_mul_I t
        have h6 := h4 _ h5
        have h7 := h4 (Complex.exp (t * Complex.I))⁻¹ (by rw [norm_inv, h5, inv_one])
        rw [show Complex.exp (t * Complex.I) * Complex.I / Complex.exp (t * Complex.I) ^ 2 =
          (Complex.exp (t * Complex.I))⁻¹ * Complex.I by field_simp, norm_inv, h5, Complex.neg_re,
          Complex.neg_im]
        linarith
    have h2 := is_const_of_deriv_eq_zero (f := fun t : ℝ => k (Complex.exp (t * Complex.I)) + 2 * t)
      (fun t => ((h1 t).add ((hasDerivAt_id t).const_mul 2)).differentiableAt)
      (fun t => ((h1 t).add ((hasDerivAt_id t).const_mul 2)).deriv.trans (by norm_num)) 0
      (2 * Real.pi)
    have h3 : Complex.exp ((2 * Real.pi : ℝ) * Complex.I) = 1 := by simp
    simp only [h3] at h2
    simp [Real.pi_ne_zero] at h2

end Sphere

section Slice

open SymplecticKhovanov

variable {n : ℕ} {α : ℝ} {φ : ℕ → ℂ → ℝ}

/-- The fibres over distinct points are symplectic for the potentials of the slice. -/
theorem isSymplecticSubmanifold_fibre (h : IsSlicePotential n α φ) (hn : 1 ≤ n)
    {μ : Fin (2 * n) → ℂ} (hμ : Function.Injective μ) :
    KahlerPotential.IsSymplecticSubmanifold (slicePotential n φ) (fibre n μ) := by
  have hG := (SeidelSmith.Transport.isTameFamily_fibreEquation hn).isRegularFibre hμ
  rw [SeidelSmith.Transport.level_fibreEquation hn μ] at hG
  obtain ⟨d, hd⟩ := hG.isSymplecticSubmanifold.exists_isSubmanifold
  have hΦ : IsKahlerPotential (slicePotential n φ) := ⟨h.contDiff_slicePotential, fun y v hv => by
    rw [kahlerForm_self_smul_I (contDiff_infty.1 h.contDiff_slicePotential 2)]
    exact h.levi_pos y hv⟩
  refine isSymplecticSubmanifold_of_complex hΦ hd fun y hy v hv => ?_
  rw [hG.mem_tangent_iff hy] at hv ⊢
  rw [map_smul, hv, smul_zero]

section Fibres

variable (h : IsSlicePotential n α φ) (hn : 1 ≤ n) {μ : Fin (2 * n) → ℂ}
  (hμ : Function.Injective μ) {f f' : Slice n → Slice n}
include h hn hμ

/-- **Any support:** on the fibres two exact symplectomorphisms are isotopic exactly if on every
compact subset they differ by an isotopy of compact support, which may depend on the subset. -/
theorem areHamiltonianIsotopicMaps_fibre_iff
    (hf : KahlerPotential.IsExactSymplectomorphism (slicePotential n φ) (fibre n μ) f)
    (hf' : KahlerPotential.IsExactSymplectomorphism (slicePotential n φ) (fibre n μ) f') :
    KahlerPotential.AreHamiltonianIsotopicMaps (slicePotential n φ) (fibre n μ) f f' ↔
      ∀ K ⊆ fibre n μ, IsCompact K → ∃ (H : ℝ → Slice n → ℝ) (Θ : ℝ → Slice n → Slice n),
        KahlerPotential.IsHamiltonianFlow (slicePotential n φ) (fibre n μ) H Θ ∧
          ∀ y ∈ K, Θ 1 (f y) = f' y :=
  areHamiltonianIsotopicMaps_iff_forall_isCompact h hn hμ hf hf'

/-- A map of a fibre that is isotopic to an exact symplectomorphism is one. -/
theorem isExactSymplectomorphism_of_areHamiltonianIsotopicMaps
    (hf : KahlerPotential.AreHamiltonianIsotopicMaps (slicePotential n φ) (fibre n μ) f f') :
    KahlerPotential.IsExactSymplectomorphism (slicePotential n φ) (fibre n μ) f' := by
  obtain ⟨g, g', hg⟩ := exists_isFlatModel_fibre h hn hμ
  exact (hg.isExactSymplectomorphism_iff h.contDiff_slicePotential).2
    ((hg.areHamiltonianIsotopicMaps_fibre_iff h hn hμ).1 hf).2.1

/-- Isotopic maps of a fibre carry a compact subset to isotopic ones. -/
theorem areHamiltonianIsotopic_image
    (hf : KahlerPotential.AreHamiltonianIsotopicMaps (slicePotential n φ) (fibre n μ) f f')
    {L : Set (Slice n)} (hL : IsCompact L) (hLY : L ⊆ fibre n μ) :
    KahlerPotential.AreHamiltonianIsotopic (slicePotential n φ) (fibre n μ) (f '' L) (f' '' L) := by
  obtain ⟨g, g', hg⟩ := exists_isFlatModel_fibre h hn hμ
  rw [hg.areHamiltonianIsotopicMaps_fibre_iff h hn hμ] at hf
  rw [hg.areHamiltonianIsotopic_iff h.contDiff_slicePotential]
  simpa only [image_image, hg.right_inverse] using
    EmbeddedKahler.Sanity.areHamiltonianIsotopic_image hf
      (hL.image hg.contDiff_inverse.continuous) (image_subset_iff.2 fun y hy =>
        hg.mapsTo_inverse (hLY hy))

end Fibres

/-- Conjugation by diagonal unitary matrices is a Hamiltonian isotopy of the fibres for the
potentials of the slice that depend only on the moduli of the entries. -/
theorem areHamiltonianIsotopicMaps_turn (h : IsSlicePotential n α φ)
    (hφ : ∀ i z, φ i z = φ i ‖z‖) (hn : 1 ≤ n) {μ : Fin (2 * n) → ℂ} (hμ : Function.Injective μ)
    (θ : ℝ) : KahlerPotential.AreHamiltonianIsotopicMaps (slicePotential n φ) (fibre n μ) id
      (EmbeddedKahler.Sanity.turn θ) := by
  let A : Slice n →L[ℂ] Slice n := LinearMap.toContinuousLinearMap
    { toFun := fun y => ⟨WithLp.toLp 2 fun p =>
        ((p.2.2 : ℕ) - (p.2.1 : ℕ) : ℂ) * θ * Complex.I * y.1 p, fun i hi => by simp⟩
      map_add' := fun y z => by ext p; simp [mul_add]
      map_smul' := fun c y => by ext p; simp; ring }
  have hY := isSymplecticSubmanifold_fibre h hn hμ
  refine ⟨.id hY, _, _, isExactHamiltonianIsotopy_linear hY (A := A)
    (g := fun s => EmbeddedKahler.Sanity.turn (s * θ)) (fun y => ?_) (fun s t y => ?_)
    (fun y s => ?_) (fun s y => ?_) (fun s => (EmbeddedKahler.Sanity.bijOn_turn _ μ).mapsTo)
    contDiff_id, fun y _ => by simp⟩
  · ext p
    simp [EmbeddedKahler.Sanity.turn_apply]
  · ext p
    simp only [EmbeddedKahler.Sanity.turn_apply]
    rw [← mul_assoc, ← Complex.exp_add]
    congr 2
    push_cast
    ring
  · have h1 : HasDerivAt (fun r : ℝ => (EmbeddedKahler.Sanity.turn (r * θ) y).1)
        (A (EmbeddedKahler.Sanity.turn (s * θ) y)).1 s := by
      rw [hasDerivAt_iff_hasFDerivAt, ← hasFDerivWithinAt_univ, hasFDerivWithinAt_piLp]
      intro p
      have h2 : HasDerivAt (fun r : ℝ => Complex.exp (((p.2.2 : ℕ) - (p.2.1 : ℕ) : ℂ) *
          (r * θ : ℝ) * Complex.I) * y.1 p) ((A (EmbeddedKahler.Sanity.turn (s * θ) y)).1 p) s := by
        refine ((((((hasDerivAt_id s).mul_const θ).ofReal_comp.const_mul
          ((p.2.2 : ℕ) - (p.2.1 : ℕ) : ℂ)).mul_const Complex.I).cexp).mul_const
            (y.1 p)).congr_deriv ?_
        change _ = ((p.2.2 : ℕ) - (p.2.1 : ℕ) : ℂ) * θ * Complex.I *
          (EmbeddedKahler.Sanity.turn (s * θ) y).1 p
        rw [EmbeddedKahler.Sanity.turn_apply]
        simp
        ring
      rw [hasFDerivWithinAt_univ]
      exact h2.hasFDerivAt.congr_fderiv (by ext; simp)
    have h2 := ((sliceDirection n).orthogonalProjectionOnto.restrictScalars ℝ).hasFDerivAt
      |>.comp_hasDerivAt s h1
    simpa [Function.comp_def] using h2
  · refine Finset.sum_congr rfl fun p _ => ?_
    have h1 : ‖Complex.exp (((p.2.2 : ℕ) - (p.2.1 : ℕ) : ℂ) * (s * θ : ℝ) * Complex.I)‖ = 1 := by
      simpa using Complex.norm_exp_ofReal_mul_I (((p.2.2 : ℕ) - (p.2.1 : ℕ)) * (s * θ))
    rw [EmbeddedKahler.Sanity.turn_apply, hφ, norm_mul, h1, one_mul, ← hφ]

/-- There are such potentials. -/
theorem exists_areHamiltonianIsotopicMaps_turn (hn : 1 ≤ n) (hα : n < α) :
    ∃ φ, IsSlicePotential n α φ ∧ ∀ μ : Fin (2 * n) → ℂ, Function.Injective μ → ∀ θ,
      KahlerPotential.AreHamiltonianIsotopicMaps (slicePotential n φ) (fibre n μ) id
        (EmbeddedKahler.Sanity.turn θ) :=
  (exists_isSlicePotential_norm hα).imp fun _ h =>
    ⟨h.1, fun _ hμ => areHamiltonianIsotopicMaps_turn h.1 h.2 hn hμ⟩

end Slice

end KahlerPotential.Sanity
