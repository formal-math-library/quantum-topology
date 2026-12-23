import Canon.CobordismGeneral.Generation.Proofs.Forms.AxisNear
import Canon.Lemmas.TangleGeneral.SmoothGraph
import Canon.TangleGeneral.Higher.Proofs.Morse.FoldCurve

/-!
# Axis functions near a compact part of one member of a smooth family

A family of functions, smooth in coordinates and parameters together, which at one parameter is a
function on all coordinates with a fold along an axis, agrees near a compact set of coordinates at
the parameters nearby, in coordinates moved along the axis, with a family of such functions which
is smooth on all coordinates and parameters together.  Smooth maps of the parameters into small
neighbourhoods, fixed near the given parameter, extend what holds nearby to all parameters.

## Main results

* `TangleGeneral.Higher.exists_parameterSquash`: the maps of the parameters.
* `TangleGeneral.Higher.contDiffAt_of_zero`: continuous solutions are smooth.
* `TangleGeneral.Higher.exists_smooth_movedAxis`: the moved axis is smooth.
* `TangleGeneral.Higher.exists_axisWindow`: the family of axis functions.
-/

open Set Filter Metric Function
open Canon Canon.Bordism
open CobordismGeneral (axisRestriction IsAxisFunction contDiff_axisRestriction)
open CobordismGeneral.Generation (isOpen_setOf_isAxisSigned exists_moved_axis
  injective_fderiv_axisMap eventually_third_pos movedFold isAxisFunction_movedFold)
open CobordismGeneral.Sites (IsAxisSigned)
open scoped ContDiff Topology

noncomputable section

-- The second derivative is valued in a space of linear maps, as in Mathlib's default.
set_option maxSynthPendingDepth 3

namespace TangleGeneral.Higher

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

/-- **Parameters squashed near one of them**: a smooth map into a neighbourhood of a point which
is the identity near the point. -/
theorem exists_parameterSquash {s₀ : E} {O : Set E} (hO : O ∈ 𝓝 s₀) :
    ∃ σ : E → E, ContDiff ℝ ∞ σ ∧ (∀ s, σ s ∈ O) ∧ σ =ᶠ[𝓝 s₀] id := by
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.1 hO
  let θ : ContDiffBump s₀ := ⟨ε / 2, ε, half_pos hε, half_lt_self hε⟩
  refine ⟨fun s ↦ s₀ + θ s • (s - s₀),
    contDiff_const.add (θ.contDiff.smul (contDiff_id.sub contDiff_const)), fun s ↦ hball ?_,
    θ.eventuallyEq_one.mono fun s hs ↦ ?_⟩
  · rw [mem_ball, dist_self_add_left]
    rcases lt_or_ge (dist s s₀) ε with h | h
    · rw [norm_smul, Real.norm_of_nonneg θ.nonneg, ← dist_eq_norm]
      exact lt_of_le_of_lt (mul_le_of_le_one_left dist_nonneg θ.le_one) h
    · simpa [θ.zero_of_le_dist h] using hε
  · simp only [Pi.one_apply] at hs
    simp [hs]

/-- **Continuous solutions are smooth**: a continuous solution of an equation with bijective
partial derivative is smooth. -/
theorem contDiffAt_of_zero {A B : Type*} [NormedAddCommGroup A] [NormedSpace ℝ A]
    [FiniteDimensional ℝ A] [NormedAddCommGroup B] [NormedSpace ℝ B] {f : A × E → B}
    {U : Set (A × E)} (hU : IsOpen U) (hf : ContDiffOn ℝ ∞ f U) {c : E → A} {z : E}
    (hc : ContinuousAt c z) (hmem : (c z, z) ∈ U) (hzero : ∀ᶠ w in 𝓝 z, f (c w, w) = 0)
    (hd : Bijective fun a ↦ fderiv ℝ f (c z, z) (a, 0)) : ContDiffAt ℝ ∞ c z := by
  obtain ⟨θ, η, c', hθ, hη, hc', -, -, huniq⟩ :=
    exists_smoothZeroSection hU hf hmem hzero.self_of_nhds hd
  refine (hc'.contDiffAt (ball_mem_nhds z hη)).congr_of_eventuallyEq ?_
  filter_upwards [hzero, ball_mem_nhds z hη, hc.preimage_mem_nhds (ball_mem_nhds (c z) hθ)]
    with w hw hwη hwθ
  exact (huniq w hwη _ hwθ).2.1 hw

variable {N : ℕ} {p : Fin N}

omit [FiniteDimensional ℝ E] in
/-- The function in moved coordinates is smooth in all coordinates and parameters. -/
theorem contDiff_movedFold {G : (Fin N → ℝ) × E → ℝ} (hG : ContDiff ℝ ∞ G)
    {c : ℝ × E → Fin N → ℝ} (hc : ContDiff ℝ ∞ c) {g : ℝ × E → ℝ} (hg : ContDiff ℝ ∞ g) :
    ContDiff ℝ ∞ (movedFold p G c g) := by
  have hpr : ContDiff ℝ ∞ fun q : (Fin N → ℝ) × E ↦ (q.1 p, q.2) :=
    ((contDiff_apply ℝ ℝ p).comp contDiff_fst).prodMk contDiff_snd
  have hsingle : ContDiff ℝ ∞ fun q : (Fin N → ℝ) × E ↦ (Pi.single p (q.1 p) : Fin N → ℝ) :=
    (contDiff_single (𝕜 := ℝ) (F' := fun _ : Fin N ↦ ℝ) ∞ p).comp hpr.fst
  have hfd : fibreDeriv G = fun q ↦
      (fderiv ℝ G q).comp (ContinuousLinearMap.inl ℝ (Fin N → ℝ) E) := funext fun q ↦
    ((hG.differentiable (by simp) q).hasFDerivAt.comp q.1
      (hasFDerivAt_prodMk_left q.1 q.2)).fderiv
  have hat : ContDiff ℝ ∞ fun q : (Fin N → ℝ) × E ↦
      ((Pi.single p (q.1 p) : Fin N → ℝ) + c (q.1 p, q.2), q.2) :=
    (hsingle.add (hc.comp hpr)).prodMk contDiff_snd
  unfold movedFold
  rw [hfd]
  exact (((hG.comp ((contDiff_fst.add (hc.comp hpr)).prodMk contDiff_snd)).sub
    (hG.comp hat)).sub ((((hG.fderiv_right (m := ∞) le_rfl).comp hat).clm_comp
      (contDiff_const (c := ContinuousLinearMap.inl ℝ (Fin N → ℝ) E))).clm_apply
        (contDiff_fst.sub hsingle))).add (hg.comp hpr)

/-- A smooth family which at one parameter is a function with the signs across the axis agrees
near a compact set of that fibre with a family on everything which keeps the signs. -/
theorem exists_signedWindow {f₀ : (Fin N → ℝ) → ℝ} (hf₀ : ContDiff ℝ ∞ f₀)
    (h₀ : ∀ u, IsAxisSigned p (fderiv ℝ (fderiv ℝ f₀) u)) {U : Set ((Fin N → ℝ) × E)}
    (hU : IsOpen U) {G : (Fin N → ℝ) × E → ℝ} (hG : ContDiffOn ℝ ∞ G U) {s₀ : E}
    (hGx : ∀ u, (u, s₀) ∈ U → G (u, s₀) = f₀ u) {C : Set (Fin N → ℝ)} (hC : IsCompact C)
    (hCU : ∀ u ∈ C, (u, s₀) ∈ U) :
    ∃ (G₁ : (Fin N → ℝ) × E → ℝ) (B : Set ((Fin N → ℝ) × E)), ContDiff ℝ ∞ G₁ ∧
      (∀ q, IsAxisSigned p (fibreDeriv (fibreDeriv G₁) q)) ∧ IsOpen B ∧ B ⊆ U ∧
      (∀ u ∈ C, (u, s₀) ∈ B) ∧ EqOn G₁ G B ∧ ∀ u, G₁ (u, s₀) = f₀ u := by
  obtain ⟨χ, hχ, hχ1, hχc, hχU⟩ := exists_contDiff_bump hC
    (hU.preimage (Continuous.prodMk_left s₀)) hCU
  obtain ⟨A, O, -, hO, hCA, hxO, hAO⟩ := generalized_tube_lemma hχc
    (isCompact_singleton (x := s₀)) hU fun q hq ↦ by
      rw [show q = (q.1, s₀) from Prod.ext rfl hq.2]; exact hχU hq.1
  let D : (Fin N → ℝ) × E → ℝ := fun q ↦ χ q.1 * (G q - f₀ q.1)
  have hDout : ∀ q : (Fin N → ℝ) × E, q.1 ∉ tsupport χ → D q = 0 := fun q hq ↦ by
    simp [D, image_eq_zero_of_notMem_tsupport hq]
  have hUO : IsOpen ((univ : Set (Fin N → ℝ)) ×ˢ O) := isOpen_univ.prod hO
  have hD : ContDiffOn ℝ ∞ D (univ ×ˢ O) := fun q hq ↦ by
    by_cases hu : q.1 ∈ tsupport χ
    · exact (((hχ.comp contDiff_fst).contDiffAt).mul
        ((hG.contDiffAt (hU.mem_nhds (hAO ⟨hCA hu, hq.2⟩))).sub
          (hf₀.comp contDiff_fst).contDiffAt)).contDiffWithinAt
    · refine ((contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq ?_).contDiffWithinAt
      filter_upwards [((isClosed_tsupport χ).isOpen_compl.preimage continuous_fst).mem_nhds hu]
        with z hz using hDout z hz
  let G' : (Fin N → ℝ) × E → ℝ := fun q ↦ f₀ q.1 + D q
  have hG' : ContDiffOn ℝ ∞ G' (univ ×ˢ O) := (hf₀.comp contDiff_fst).contDiffOn.add hD
  have hs₀ : s₀ ∈ O := hxO (mem_singleton _)
  have hG'x : (fun u ↦ G' (u, s₀)) = f₀ := funext fun u ↦ by
    by_cases hu : u ∈ tsupport χ
    · simp [G', D, hGx u (hχU hu)]
    · simp [G', hDout (u, s₀) hu]
  have hcont : ContinuousOn (fun q ↦ fibreDeriv (fibreDeriv G') q) (univ ×ˢ O) :=
    (((IsSmoothAlongFibres.of_contDiffOn_prod hUO hG').fibreDeriv hUO).fibreDeriv
      hUO).continuousOn
  have hev : ∀ᶠ s in 𝓝 s₀, ∀ u, IsAxisSigned p (fibreDeriv (fibreDeriv G') (u, s)) := by
    have hev' : ∀ᶠ s in 𝓝 s₀, ∀ u ∈ tsupport χ,
        IsAxisSigned p (fibreDeriv (fibreDeriv G') (u, s)) := by
      refine hχc.eventually_forall_of_forall_eventually fun u _ ↦ ?_
      have h₁ : ContinuousAt (fun z : E × (Fin N → ℝ) ↦ fibreDeriv (fibreDeriv G') (z.2, z.1))
          (s₀, u) :=
        ContinuousAt.comp (f := fun z : E × (Fin N → ℝ) ↦ (z.2, z.1))
          (hcont.continuousAt (hUO.mem_nhds ⟨trivial, hs₀⟩)) (by fun_prop)
      refine h₁.preimage_mem_nhds (isOpen_setOf_isAxisSigned.mem_nhds ?_)
      change IsAxisSigned p (fderiv ℝ (fderiv ℝ fun e ↦ G' (e, s₀)) u)
      rw [hG'x]
      exact h₀ u
    filter_upwards [hev'] with s hs u
    by_cases hu : u ∈ tsupport χ
    · exact hs u hu
    · have e : (fun e ↦ G' (e, s)) =ᶠ[𝓝 u] f₀ :=
        eventually_of_mem ((isClosed_tsupport χ).isOpen_compl.mem_nhds hu)
          fun z hz ↦ by simp [G', hDout (z, s) hz]
      change IsAxisSigned p (fderiv ℝ (fderiv ℝ fun e ↦ G' (e, s)) u)
      rw [e.fderiv.fderiv_eq]
      exact h₀ u
  obtain ⟨σ, hσ, hσO, hσid⟩ := exists_parameterSquash (inter_mem hev (hO.mem_nhds hs₀))
  obtain ⟨W, hWσ, hW, hs₀W⟩ := _root_.eventually_nhds_iff.1 hσid
  obtain ⟨C', hC'o, hCC', hχC'⟩ := eventually_nhdsSet_iff_exists.1 hχ1
  refine ⟨fun q ↦ G' (q.1, σ q.2), U ∩ C' ×ˢ W,
    hG'.comp_contDiff (contDiff_fst.prodMk (hσ.comp contDiff_snd))
      fun q ↦ ⟨trivial, (hσO q.2).2⟩,
    fun q ↦ (hσO q.2).1 q.1, hU.inter (hC'o.prod hW), inter_subset_left,
    fun u hu ↦ ⟨hCU u hu, hCC' hu, hs₀W⟩, fun q hq ↦ ?_, fun u ↦ ?_⟩
  · show G' (q.1, σ q.2) = G q
    rw [show σ q.2 = q.2 from hWσ _ hq.2.2]
    simp [G', D, hχC' q.1 hq.2.1]
  · show G' (u, σ s₀) = f₀ u
    rw [show σ s₀ = s₀ from hWσ _ hs₀W]
    exact congrFun hG'x u

/-- **The moved axis is smooth**: for a smooth family which at one parameter is an axis function
the moved axis over a compact set of axis coordinates is smooth in coordinates and parameters. -/
theorem exists_smooth_movedAxis {f₀ : (Fin N → ℝ) → ℝ} (hf₀ : ContDiff ℝ ∞ f₀)
    (h₀ : IsAxisFunction f₀ p) {G₁ : (Fin N → ℝ) × E → ℝ} (hG₁ : ContDiff ℝ ∞ G₁) {s₀ : E}
    (hG₁x : ∀ u, G₁ (u, s₀) = f₀ u) {J : Set ℝ} (hJ : IsCompact J) :
    ∃ (A : Set ℝ) (O : Set E) (c : ℝ × E → Fin N → ℝ), IsOpen A ∧ J ⊆ A ∧ IsOpen O ∧ s₀ ∈ O ∧
      ContDiffOn ℝ ∞ c (A ×ˢ O) ∧ ∀ X ∈ A, ∀ s ∈ O,
        c (X, s) p = 0 ∧ (s = s₀ → c (X, s) = 0) ∧
          ∀ v, v p = 0 → fibreDeriv G₁ (Pi.single p X + c (X, s), s) v = 0 := by
  classical
  have hsG₁ : IsSmoothAlongFibres G₁ univ :=
    IsSmoothAlongFibres.of_contDiffOn_prod isOpen_univ hG₁.contDiffOn
  obtain ⟨A, O, c₀, hA, hJA, hO, hxO, hc₀, hc₀A⟩ :=
    exists_moved_axis hf₀ h₀ hsG₁ hG₁x hJ
  -- the moved axis is smooth
  let r : ℝ →L[ℝ] Fin N → ℝ := ContinuousLinearMap.single ℝ (fun _ : Fin N ↦ ℝ) p
  let γ : ℝ × E → Fin N → ℝ := fun z ↦ r z.1 + c₀ z
  have hγ : ContinuousOn γ (A ×ˢ O) :=
    (r.continuous.comp continuous_fst).continuousOn.add hc₀.continuousOn
  have hΦ : ContDiffOn ℝ ∞ (foldMap p G₁) univ := by
    simpa using contDiffOn_foldMap (p := p) (f := G₁) isOpen_univ hG₁.contDiffOn
  let Γ : (Fin N → ℝ) × ℝ × E → (Fin N → ℝ) →L[ℝ] Fin N → ℝ := fun q ↦
    (fderiv ℝ (foldMap p G₁) q).comp (ContinuousLinearMap.inl ℝ (Fin N → ℝ) (ℝ × E))
  have hΓ : Continuous Γ := ((contDiffOn_univ.1 hΦ).continuous_fderiv (by simp)).clm_comp
    continuous_const
  have hgood : IsOpen (A ×ˢ O ∩ (fun z ↦ Γ (γ z, z)) ⁻¹' {L | Injective L}) :=
    (hΓ.comp_continuousOn (hγ.prodMk continuousOn_id)).isOpen_inter_preimage (hA.prod hO)
      ContinuousLinearMap.isOpen_injective
  have hgood₀ : ∀ X ∈ J,
      (X, s₀) ∈ A ×ˢ O ∩ (fun z ↦ Γ (γ z, z)) ⁻¹' {L | Injective L} := fun X hX ↦ by
    refine ⟨⟨hJA hX, hxO⟩, ?_⟩
    have hγ₀ : γ (X, s₀) = Pi.single p X := by simp [γ, r, (hc₀A X (hJA hX) s₀ hxO).2.1 rfl]
    show Injective (Γ (γ (X, s₀), X, s₀))
    rw [hγ₀]
    have hd : HasFDerivAt (fun u ↦ foldMap p G₁ (u, X, s₀)) (Γ (Pi.single p X, X, s₀))
        (Pi.single p X) :=
      ((contDiffOn_univ.1 hΦ).differentiable (by simp) _).hasFDerivAt.comp _
        (hasFDerivAt_prodMk_left _ _)
    have e : (fun u ↦ foldMap p G₁ (u, X, s₀)) = fun u ↦
        (fun i ↦ if i = p then u p else fderiv ℝ f₀ u (Pi.single i 1)) - Pi.single p X :=
      funext fun u ↦ funext fun i ↦ by
        by_cases hi : i = p
        · simp [foldMap, hi]
        · simp [foldMap, hi, ← fderiv_slice (hG₁.differentiable (by simp) (u, s₀)), hG₁x]
    rw [← hd.fderiv, e, fderiv_sub_const]
    exact injective_fderiv_axisMap hf₀ h₀ X
  obtain ⟨A₃, O₃, hA₃, hO₃, hJA₃, hxO₃, hAO₃⟩ := generalized_tube_lemma
    hJ (isCompact_singleton (x := s₀)) hgood fun z hz ↦ by
      rw [show z = (z.1, s₀) from Prod.ext rfl hz.2]; exact hgood₀ _ hz.1
  have hs₀ : s₀ ∈ O₃ := hxO₃ (mem_singleton _)
  have hzero : ∀ z ∈ A ×ˢ O, foldMap p G₁ (γ z, z) = 0 := fun z hz ↦ by
    obtain ⟨hp, -, hv⟩ := hc₀A z.1 hz.1 z.2 hz.2
    exact (foldMap_eq_zero_iff (q := (γ z, z)) (hG₁.differentiable (by simp) _)).2
      ⟨by simp [γ, r, show c₀ z p = 0 from hp], fun v hv' ↦ hv v hv'⟩
  have hc₀' : ContDiffOn ℝ ∞ c₀ (A₃ ×ˢ O₃) := fun z hz ↦ by
    obtain ⟨hzA, hzi⟩ := hAO₃ hz
    have hn := (hA.prod hO).mem_nhds hzA
    have h := contDiffAt_of_zero isOpen_univ hΦ (hγ.continuousAt hn) (mem_univ _)
      (eventually_of_mem hn hzero)
      ⟨hzi, LinearMap.injective_iff_surjective.1 (hzi : Injective (Γ (γ z, z)).toLinearMap)⟩
    refine ((h.sub (r.contDiff.comp contDiff_fst).contDiffAt).congr_of_eventuallyEq
      (Eventually.of_forall fun w ↦ ?_)).contDiffWithinAt
    simp [γ]
  exact ⟨A₃, O₃, c₀, hA₃, hJA₃, hO₃, hs₀, hc₀', fun X hX s hs ↦
    hc₀A X (hAO₃ (show (X, s) ∈ A₃ ×ˢ O₃ from ⟨hX, hs⟩)).1.1 s
      (hAO₃ (show (X, s) ∈ A₃ ×ˢ O₃ from ⟨hX, hs⟩)).1.2⟩

/-- **Axis functions near a compact part of one member.** Near a compact set of coordinates, in
coordinates moved along the axis, a smooth family which at one parameter is an axis function
agrees with a smooth family of axis functions on all coordinates and parameters. -/
theorem exists_axisWindow {f₀ : (Fin N → ℝ) → ℝ} (hf₀ : ContDiff ℝ ∞ f₀)
    (h₀ : IsAxisFunction f₀ p) {U : Set ((Fin N → ℝ) × E)} (hU : IsOpen U)
    {G : (Fin N → ℝ) × E → ℝ} (hG : ContDiffOn ℝ ∞ G U) {s₀ : E}
    (hGx : ∀ u, (u, s₀) ∈ U → G (u, s₀) = f₀ u) {C : Set (Fin N → ℝ)} (hC : IsCompact C)
    (hCU : ∀ u ∈ C, (u, s₀) ∈ U) :
    ∃ (F : (Fin N → ℝ) × E → ℝ) (c : ℝ × E → Fin N → ℝ) (B : Set ((Fin N → ℝ) × E)),
      ContDiff ℝ ∞ F ∧ ContDiff ℝ ∞ c ∧ (∀ z, c z p = 0) ∧ (∀ X, c (X, s₀) = 0) ∧
      (∀ u, F (u, s₀) = f₀ u) ∧ (∀ s, IsAxisFunction (fun y ↦ F (y, s)) p) ∧
      IsOpen B ∧ (∀ u ∈ C, (u, s₀) ∈ B) ∧
      ∀ q ∈ B, (q.1 + c (q.1 p, q.2), q.2) ∈ U ∧ F q = G (q.1 + c (q.1 p, q.2), q.2) := by
  classical
  obtain ⟨G₁, B₁, hG₁, hG₁R, hB₁, hB₁U, hCB₁, hG₁G, hG₁x⟩ := exists_signedWindow hf₀
    (fun u ↦ ⟨fun v hv h ↦ h₀.neg u v hv h, fun v hv h ↦ h₀.pos u v hv h⟩) hU hG hGx hC hCU
  obtain ⟨ρ, hρ⟩ := (hC.image (continuous_apply p)).isBounded.subset_closedBall 0
  obtain ⟨A₃, O₃, c₀, hA₃, hJA₃, hO₃, hs₀, hc₀', hc₀A⟩ :=
    exists_smooth_movedAxis hf₀ h₀ hG₁ hG₁x (isCompact_closedBall (0 : ℝ) ρ)
  let r : ℝ →L[ℝ] Fin N → ℝ := ContinuousLinearMap.single ℝ (fun _ : Fin N ↦ ℝ) p
  -- cut off along the axis
  obtain ⟨χ, hχ, hχ1, hχc, hχA⟩ := exists_contDiff_bump (isCompact_closedBall (0 : ℝ) ρ) hA₃ hJA₃
  obtain ⟨Jo, hJo, hJJo, hJoχ⟩ := eventually_nhdsSet_iff_exists.1 hχ1
  let c₁ : ℝ × E → Fin N → ℝ := fun z ↦ χ z.1 • c₀ z
  have hc₁ : ContDiffOn ℝ ∞ c₁ (univ ×ˢ O₃) := fun z hz ↦ by
    by_cases hu : z.1 ∈ tsupport χ
    · exact ((hχ.comp contDiff_fst).contDiffAt.smul
        (hc₀'.contDiffAt ((hA₃.prod hO₃).mem_nhds ⟨hχA hu, hz.2⟩))).contDiffWithinAt
    · refine ((contDiffAt_const (c := (0 : Fin N → ℝ))).congr_of_eventuallyEq ?_).contDiffWithinAt
      filter_upwards [((isClosed_tsupport χ).isOpen_compl.preimage continuous_fst).mem_nhds hu]
        with w hw
      simp [c₁, image_eq_zero_of_notMem_tsupport hw]
  have hc₁p : ∀ X, ∀ s ∈ O₃, c₁ (X, s) p = 0 ∧ (s = s₀ → c₁ (X, s) = 0) := fun X s hs ↦ by
    by_cases hu : X ∈ tsupport χ
    · exact ⟨by simp [c₁, (hc₀A X (hχA hu) s hs).1],
        fun h ↦ by simp [c₁, (hc₀A X (hχA hu) s hs).2.1 h]⟩
    · simp [c₁, image_eq_zero_of_notMem_tsupport hu]
  let g₀ : ℝ → ℝ := axisRestriction f₀ p
  have hg₀ : ContDiff ℝ ∞ g₀ := contDiff_axisRestriction hf₀
  let Δ : ℝ × E → ℝ := fun z ↦ χ z.1 * (G₁ (r z.1 + c₁ z, z.2) - g₀ z.1)
  have hΔ : ContDiffOn ℝ ∞ Δ (univ ×ˢ O₃) := (hχ.comp contDiff_fst).contDiffOn.mul
    ((hG₁.comp_contDiffOn (((r.contDiff.comp contDiff_fst).contDiffOn.add hc₁).prodMk
      contDiff_snd.contDiffOn)).sub (hg₀.comp contDiff_fst).contDiffOn)
  have hΔx : ∀ X, Δ (X, s₀) = 0 := fun X ↦ by
    simp [Δ, (hc₁p X s₀ hs₀).2 rfl, hG₁x, g₀, axisRestriction, r]
  have hev : ∀ᶠ s in 𝓝 s₀, ∀ X, 0 < iteratedDeriv 3 (fun X ↦ g₀ X + Δ (X, s)) X :=
    eventually_third_pos hg₀ h₀.third hO₃ hs₀
      (IsSmoothAlongFibres.of_contDiffOn_prod (isOpen_univ.prod hO₃) hΔ) hχc
      (fun X hX s ↦ by simp [Δ, image_eq_zero_of_notMem_tsupport hX]) hΔx
  obtain ⟨σ, hσ, hσO, hσid⟩ := exists_parameterSquash (inter_mem hev (hO₃.mem_nhds hs₀))
  obtain ⟨W, hWσ, hW, hs₀W⟩ := _root_.eventually_nhds_iff.1 hσid
  have hpr : ∀ {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V],
      ContDiff ℝ ∞ fun q : V × E ↦ (q.1, σ q.2) := contDiff_fst.prodMk (hσ.comp contDiff_snd)
  let G₂ : (Fin N → ℝ) × E → ℝ := fun q ↦ G₁ (q.1, σ q.2)
  let c : ℝ × E → Fin N → ℝ := fun z ↦ c₁ (z.1, σ z.2)
  let g : ℝ × E → ℝ := fun z ↦ g₀ z.1 + Δ (z.1, σ z.2)
  have hG₂ : ContDiff ℝ ∞ G₂ := hG₁.comp hpr
  have hc : ContDiff ℝ ∞ c := hc₁.comp_contDiff hpr fun z ↦ ⟨trivial, (hσO z.2).2⟩
  have hg : ContDiff ℝ ∞ g := (hg₀.comp contDiff_fst).add
    (hΔ.comp_contDiff hpr fun z ↦ ⟨trivial, (hσO z.2).2⟩)
  have hσx : σ s₀ = s₀ := hWσ _ hs₀W
  have hcx : ∀ X, c (X, s₀) = 0 := fun X ↦ by simp [c, hσx, (hc₁p X s₀ hs₀).2 rfl]
  refine ⟨movedFold p G₂ c g, c, (fun q ↦ (q.2, q.1 p)) ⁻¹' (W ×ˢ Jo) ∩
    (fun q ↦ (q.1 + c (q.1 p, q.2), q.2)) ⁻¹' B₁,
    contDiff_movedFold hG₂ hc hg, hc, fun z ↦ (hc₁p z.1 _ (hσO z.2).2).1, hcx, fun u ↦ ?_,
    isAxisFunction_movedFold (IsSmoothAlongFibres.of_contDiffOn_prod isOpen_univ hG₂.contDiffOn)
      (fun q ↦ hG₁R (q.1, σ q.2))
      (IsSmoothAlongFibres.of_contDiffOn_prod isOpen_univ hc.contDiffOn)
      (IsSmoothAlongFibres.of_contDiffOn_prod isOpen_univ hg.contDiffOn)
      (fun s X ↦ (hσO s).1 X), ?_, fun u hu ↦ ?_, fun q hq ↦ ?_⟩
  · have ex : fibreDeriv G₂ (Pi.single p (u p), s₀) (u - Pi.single p (u p)) = 0 := by
      change fderiv ℝ (fun w ↦ G₁ (w, σ s₀)) _ _ = 0
      simp only [hσx, hG₁x]
      exact h₀.axis _ _ (by simp)
    simp [movedFold, G₂, g, hΔx, hcx, hσx, hG₁x, ex, g₀, axisRestriction]
  · exact ((hW.prod hJo).preimage (continuous_snd.prodMk
      ((continuous_apply p).comp continuous_fst))).inter
        (hB₁.preimage ((continuous_fst.add (hc.continuous.comp
          (((continuous_apply p).comp continuous_fst).prodMk continuous_snd))).prodMk
            continuous_snd))
  · exact ⟨⟨hs₀W, hJJo (hρ ⟨u, hu, rfl⟩)⟩, by simpa [hcx] using hCB₁ u hu⟩
  · obtain ⟨⟨hs, hX⟩, hqB⟩ := hq
    have hσs : σ q.2 = q.2 := hWσ _ hs
    have hs' : q.2 ∈ O₃ := hσs ▸ (hσO q.2).2
    have hχ1' : χ (q.1 p) = 1 := hJoχ _ hX
    have hXt : q.1 p ∈ tsupport χ := subset_tsupport χ (by simp [hχ1'])
    have hc' : c (q.1 p, q.2) = c₀ (q.1 p, q.2) := by simp [c, c₁, hσs, hχ1']
    have hz : fibreDeriv G₂ (Pi.single p (q.1 p) + c₀ (q.1 p, q.2), q.2)
        (q.1 - Pi.single p (q.1 p)) = 0 := by
      change fderiv ℝ (fun w ↦ G₁ (w, σ q.2)) _ _ = 0
      rw [hσs]
      exact (hc₀A _ (hχA hXt) _ hs').2.2 _ (by simp)
    refine ⟨hB₁U hqB, ?_⟩
    rw [← hG₁G hqB]
    simp [movedFold, G₂, hσs, hz, hc', g, Δ, c₁, hχ1', r, g₀]

end TangleGeneral.Higher
