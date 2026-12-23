import Canon.CobordismGeneral.Generation.Proofs.Forms.GlobalExtension
import Canon.CobordismGeneral.Generation.Proofs.Forms.MorseForms
import Canon.Lemmas.CobordismGeneral.Sites.FormChart

/-!
# Morse forms near a point of a family of graphs

On a smooth family of graphs let the height be critical along a fibre at a point with its second
differential negative on `j` directions and positive where the differentials of `j` given
functions, the rows, vanish.  Then near the point, also at the parameters nearby, smooth
coordinates which begin with the rows make the height a smooth function of all coordinates and
parameters whose second differentials along the fibres are negative on the first `j` axes and
positive on the others.  So small pieces around an aligned Morse point have a global form.

## Main results

* `TangleGeneral.Higher.fderiv_fderiv_slice`: second differentials along the fibres.
* `TangleGeneral.Higher.exists_formCoordinates`: the form near the point.
-/

open Set Filter Metric Function
open CobordismGeneral.Generation (morseForms isOpen_morseForms convex_morseForms
  exists_contDiff_forall_fderiv_mem)
open scoped ContDiff Topology

noncomputable section

-- The second derivative is valued in a space of linear maps, as in Mathlib's default.
set_option maxSynthPendingDepth 3

namespace TangleGeneral.Higher

/-- The second differential of a slice is the second differential on the vectors along it. -/
theorem fderiv_fderiv_slice {V W : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup W] [NormedSpace ℝ W] {f : V × W → ℝ} {q : V × W}
    (hf : ∀ᶠ z in 𝓝 q, ContDiffAt ℝ ∞ f z) (u v : V) :
    fderiv ℝ (fderiv ℝ fun p ↦ f (p, q.2)) q.1 u v =
      fderiv ℝ (fderiv ℝ f) q (u, 0) (v, 0) := by
  have hp : ∀ z : V, HasFDerivAt (fun p ↦ (p, q.2)) (ContinuousLinearMap.inl ℝ V W) z :=
    fun z ↦ hasFDerivAt_prodMk_left z q.2
  have h₁ : fderiv ℝ (fun p ↦ f (p, q.2)) =ᶠ[𝓝 q.1]
      fun p ↦ (fderiv ℝ f (p, q.2)).comp (ContinuousLinearMap.inl ℝ V W) :=
    ((Continuous.prodMk_left q.2).tendsto q.1 |>.eventually hf).mono fun z hz ↦
      ((hz.differentiableAt (by simp)).hasFDerivAt.comp z (hp z)).fderiv
  have hd := ((hf.self_of_nhds.fderiv_right (m := ∞) (by simp)).differentiableAt
    (by simp)).hasFDerivAt
  have h₂ : HasFDerivAt
      (fun p ↦ (fderiv ℝ f (p, q.2)).comp (ContinuousLinearMap.inl ℝ V W)) _ q.1 :=
    (hd.comp q.1 (hp q.1)).clm_comp (hasFDerivAt_const _ _)
  rw [h₁.fderiv_eq, h₂.fderiv]
  simp

variable {d j : ℕ} {W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]

omit [FiniteDimensional ℝ W] in
/-- A chart over the parameters with injective differential has injective differentials along the
fibres. -/
theorem injective_fderiv_fst_slice {U : Set ((Fin d → ℝ) × W)} (hU : IsOpen U)
    {φ : (Fin d → ℝ) × W → (Fin d → ℝ) × W} (hφ : ContDiffOn ℝ ∞ φ U)
    (hsnd : ∀ q ∈ U, (φ q).2 = q.2) {q : (Fin d → ℝ) × W} (hq : q ∈ U)
    (hinj : Injective (fderiv ℝ φ q)) :
    Injective (fderiv ℝ (fun p ↦ (φ (p, q.2)).1) q.1) := fun u v huv ↦ by
  let il := ContinuousLinearMap.inl ℝ (Fin d → ℝ) W
  have hd : HasFDerivAt (fun p ↦ φ (p, q.2)) ((fderiv ℝ φ q).comp il) q.1 :=
    ((hφ.contDiffAt (hU.mem_nhds hq)).differentiableAt
      (by simp)).hasFDerivAt.comp q.1 (hasFDerivAt_prodMk_left q.1 q.2)
  have h₂ : (ContinuousLinearMap.snd ℝ _ _).comp ((fderiv ℝ φ q).comp il) = 0 := by
    rw [← (hasFDerivAt_snd.comp q.1 hd).fderiv, ← fderiv_const_apply (x := q.1) q.2]
    exact EventuallyEq.fderiv_eq (eventually_of_mem
      ((hU.preimage (Continuous.prodMk_left q.2)).mem_nhds (x := q.1) hq) fun p hp ↦
        hsnd (p, q.2) hp)
  have h₁ : fderiv ℝ (fun p ↦ (φ (p, q.2)).1) q.1 =
      (ContinuousLinearMap.fst ℝ _ _).comp ((fderiv ℝ φ q).comp il) :=
    (hasFDerivAt_fst.comp q.1 hd).fderiv
  rw [h₁] at huv
  exact congrArg Prod.fst (hinj (a₁ := il u) (a₂ := il v) (Prod.ext huv
    ((DFunLike.congr_fun h₂ u).trans (DFunLike.congr_fun h₂ v).symm)))

omit [FiniteDimensional ℝ W] in
/-- A linear term does not change the second differentials along the fibres. -/
theorem fderiv_fderiv_slice_add_linear {F : (Fin d → ℝ) × W → ℝ} (hF : ContDiff ℝ ∞ F)
    (L : (Fin d → ℝ) × W →L[ℝ] ℝ) (q : (Fin d → ℝ) × W) (u v : Fin d → ℝ) :
    fderiv ℝ (fderiv ℝ fun p ↦ F (p, q.2) + L (p, q.2)) q.1 u v =
      fderiv ℝ (fderiv ℝ F) q (u, 0) (v, 0) := by
  rw [fderiv_fderiv_slice (f := fun q ↦ F q + L q)
      (Eventually.of_forall fun z ↦ (hF.add L.contDiff).contDiffAt),
    show fderiv ℝ (fun q ↦ F q + L q) = fun q ↦ fderiv ℝ F q + L from funext fun z ↦
      ((hF.differentiable (by simp) z).hasFDerivAt.fun_add L.hasFDerivAt).fderiv,
    fderiv_add_const]

/-- The rows completed by linear coordinates, with the parameters, are coordinates at the point. -/
theorem exists_rowsCoordinates (hj : j ≤ d) {O : Set ((Fin d → ℝ) × W)} (hO : IsOpen O)
    {h : (Fin d → ℝ) × W → Fin j → ℝ} (hh : ContDiffOn ℝ ∞ h O) {a : Fin d → ℝ} {x : W}
    (ha : (a, x) ∈ O) (e : (Fin d → ℝ) ≃L[ℝ] Fin d → ℝ)
    (he : ∀ u i, e u (Fin.castLE hj i) = fderiv ℝ (fun e ↦ h (e, x)) a u i) :
    ∃ (χ : (Fin d → ℝ) × W → Fin d → ℝ) (E : ((Fin d → ℝ) × W) ≃L[ℝ] ((Fin d → ℝ) × W)),
      ContDiffOn ℝ ∞ χ O ∧
      HasFDerivAt (fun q ↦ (χ q, q.2))
        (E : (Fin d → ℝ) × W →L[ℝ] (Fin d → ℝ) × W) (a, x) ∧
      (∀ u, E.symm (u, 0) = ((e.symm u, 0) : (Fin d → ℝ) × W)) ∧
      ∀ q i, χ q (Fin.castLE hj i) = h q i := by
  classical
  have hhd := ((hh.contDiffAt (hO.mem_nhds ha)).differentiableAt (by simp)).hasFDerivAt
  -- the coordinates with the parameters
  let χ : (Fin d → ℝ) × W → Fin d → ℝ :=
    fun q i ↦ if hi : (i : ℕ) < j then h q ⟨i, hi⟩ else e q.1 i
  let χ' : (Fin d → ℝ) × W →L[ℝ] Fin d → ℝ := ContinuousLinearMap.pi fun i ↦
    if hi : (i : ℕ) < j then (ContinuousLinearMap.proj ⟨i, hi⟩).comp (fderiv ℝ h (a, x))
    else (ContinuousLinearMap.proj i).comp
      ((e : (Fin d → ℝ) →L[ℝ] Fin d → ℝ).comp (ContinuousLinearMap.fst ℝ _ _))
  have hχ : ContDiffOn ℝ ∞ χ O := contDiffOn_pi.2 fun i ↦ by
    by_cases hi : (i : ℕ) < j
    · simp only [χ, dif_pos hi]
      exact (contDiff_apply ℝ ℝ (⟨i, hi⟩ : Fin j)).comp_contDiffOn hh
    · simp only [χ, dif_neg hi]
      exact (((contDiff_apply ℝ ℝ i).comp e.contDiff).comp contDiff_fst).contDiffOn
  have hχd : HasFDerivAt χ χ' (a, x) := hasFDerivAt_pi'.2 fun i ↦ by
    by_cases hi : (i : ℕ) < j
    · simp only [χ, χ', ContinuousLinearMap.proj_pi, dif_pos hi]
      exact hasFDerivAt_pi'.1 hhd ⟨i, hi⟩
    · simp only [χ, χ', ContinuousLinearMap.proj_pi, dif_neg hi]
      exact ((ContinuousLinearMap.proj i).comp
        ((e : (Fin d → ℝ) →L[ℝ] Fin d → ℝ).comp
          (ContinuousLinearMap.fst ℝ (Fin d → ℝ) W))).hasFDerivAt
  have hχe : ∀ u, χ' (u, 0) = e u := fun u ↦ funext fun i ↦ by
    by_cases hi : (i : ℕ) < j
    · have h' : fderiv ℝ (fun e ↦ h (e, x)) a u = fderiv ℝ h (a, x) (u, 0) :=
        DFunLike.congr_fun (hhd.comp a (hasFDerivAt_prodMk_left (𝕜 := ℝ) a x)).fderiv u
      simpa [χ', dif_pos hi, h'] using (he u ⟨i, hi⟩).symm
    · simp [χ', dif_neg hi]
  let Θ' : (Fin d → ℝ) × W →L[ℝ] (Fin d → ℝ) × W := χ'.prod (ContinuousLinearMap.snd ℝ _ _)
  have hinj : Injective Θ' := (injective_iff_map_eq_zero _).2 fun z hz ↦ by
    obtain ⟨h1, h2⟩ := Prod.mk_eq_zero.1 hz
    obtain ⟨z₁, z₂⟩ := z
    obtain rfl : z₂ = 0 := h2
    replace h1 : e z₁ = 0 := (hχe z₁).symm.trans h1
    rw [e.map_eq_zero_iff.1 h1]
    rfl
  let E := (LinearEquiv.ofInjectiveEndo Θ'.toLinearMap hinj).toContinuousLinearEquiv
  have hEΘ : ∀ z, E z = Θ' z := fun _ ↦ rfl
  have hEu : ∀ u, E.symm (u, 0) = ((e.symm u, 0) : (Fin d → ℝ) × W) := fun u ↦ by
    rw [ContinuousLinearEquiv.symm_apply_eq, hEΘ]
    show (u, 0) = (χ' (e.symm u, 0), (0 : W))
    rw [hχe, e.apply_symm_apply]
  refine ⟨χ, E, hχ, ?_, hEu, fun q i ↦ by simp [χ]⟩
  rw [show (E : (Fin d → ℝ) × W →L[ℝ] (Fin d → ℝ) × W) = Θ' from ContinuousLinearMap.ext hEΘ]
  exact hχd.prodMk hasFDerivAt_snd

/-- **The Morse form near an aligned point**: coordinates near the point, beginning with the rows,
in which the height extends to a smooth function of all coordinates and parameters with second
differentials along the fibres negative on the first `j` axes and positive on the others. -/
theorem exists_formCoordinates (hj : j ≤ d) {O : Set ((Fin d → ℝ) × W)} (hO : IsOpen O)
    {t : (Fin d → ℝ) × W → ℝ} (ht : ContDiffOn ℝ ∞ t O)
    {h : (Fin d → ℝ) × W → Fin j → ℝ} (hh : ContDiffOn ℝ ∞ h O) {a : Fin d → ℝ} {x : W}
    (ha : (a, x) ∈ O) (hcrit : fderiv ℝ (fun e ↦ t (e, x)) a = 0)
    {N : Submodule ℝ (Fin d → ℝ)} (hN : Module.finrank ℝ N = j)
    (hneg : ∀ u ∈ N, u ≠ 0 → fderiv ℝ (fderiv ℝ fun e ↦ t (e, x)) a u u < 0)
    (hpos : ∀ u, fderiv ℝ (fun e ↦ h (e, x)) a u = 0 → u ≠ 0 →
      0 < fderiv ℝ (fderiv ℝ fun e ↦ t (e, x)) a u u) :
    ∃ (B S : Set ((Fin d → ℝ) × W)) (ξ : (Fin d → ℝ) × W → Fin d → ℝ)
      (F : (Fin d → ℝ) × W → ℝ),
      IsOpen B ∧ IsOpen S ∧ S ⊆ O ∧ (a, x) ∈ S ∧ ContDiffOn ℝ ∞ ξ B ∧
      BijOn (fun q ↦ (ξ q, q.2)) B S ∧
      (∀ q ∈ B, Injective (fderiv ℝ (fun p ↦ ξ (p, q.2)) q.1)) ∧
      ContDiff ℝ ∞ F ∧
      (∀ q : (Fin d → ℝ) × W, fderiv ℝ (fderiv ℝ fun p ↦ F (p, q.2)) q.1 ∈ morseForms j) ∧
      (∀ q ∈ B, F q = t (ξ q, q.2)) ∧
      ∀ q ∈ B, ∀ i, h (ξ q, q.2) i = q.1 (Fin.castLE hj i) := by
  classical
  let il := ContinuousLinearMap.inl ℝ (Fin d → ℝ) W
  let ir := ContinuousLinearMap.inr ℝ (Fin d → ℝ) W
  have hx : HasFDerivAt (fun e ↦ (e, x)) il a := hasFDerivAt_prodMk_left a x
  have htd := ((ht.contDiffAt (hO.mem_nhds ha)).differentiableAt (by simp)).hasFDerivAt
  obtain ⟨e, he, hneg', hpos'⟩ := CobordismGeneral.Sites.exists_linearEquiv_signs hj
    (Module.finrank_fin_fun ℝ) (fderiv ℝ (fderiv ℝ fun e ↦ t (e, x)) a)
    (fderiv ℝ (fun e ↦ h (e, x)) a) hN hneg hpos
  obtain ⟨χ, E, hχ, hΘd, hEu, hχh⟩ := exists_rowsCoordinates hj hO hh ha e he
  -- the height less its differential along the parameters
  let L : (Fin d → ℝ) × W →L[ℝ] ℝ :=
    ((fderiv ℝ t (a, x)).comp ir).comp (ContinuousLinearMap.snd ℝ _ _)
  have hf : ContDiffOn ℝ ∞ (fun q ↦ t q - L q) O := ht.sub L.contDiff.contDiffOn
  have hcrit' : fderiv ℝ (fun q ↦ t q - L q) (a, x) = 0 := by
    rw [(htd.fun_sub L.hasFDerivAt).fderiv]
    ext z
    · have h0 := DFunLike.congr_fun ((htd.comp a hx).fderiv.symm.trans hcrit) z
      simpa [L, il, ir, Prod.mk_zero_zero] using h0
    · simp [L, ir]
  have hdd : fderiv ℝ (fderiv ℝ fun q ↦ t q - L q) (a, x) = fderiv ℝ (fderiv ℝ t) (a, x) := by
    have hev : fderiv ℝ (fun q ↦ t q - L q) =ᶠ[𝓝 (a, x)] fun q ↦ fderiv ℝ t q - L :=
      eventually_of_mem (hO.mem_nhds ha) fun q hq ↦
        (((ht.contDiffAt (hO.mem_nhds hq)).differentiableAt (by simp)).hasFDerivAt.fun_sub
          L.hasFDerivAt).fderiv
    rw [hev.fderiv_eq, fderiv_sub_const]
  let ρ : ((Fin d → ℝ) × W →L[ℝ] (Fin d → ℝ) × W →L[ℝ] ℝ) →L[ℝ]
      ((Fin d → ℝ) →L[ℝ] (Fin d → ℝ) →L[ℝ] ℝ) :=
    (ContinuousLinearMap.compL ℝ _ _ _ ((ContinuousLinearMap.compL ℝ _ _ _).flip il)).comp
      ((ContinuousLinearMap.compL ℝ _ _ _).flip il)
  have hρ : ∀ B u v, ρ B u v = B (u, 0) (v, 0) := fun _ _ _ ↦ rfl
  have hR : IsOpen (ρ ⁻¹' morseForms j) := isOpen_morseForms.preimage ρ.continuous
  have hev : ∀ᶠ q in 𝓝 (a, x), ContDiffAt ℝ ∞ t q :=
    eventually_of_mem (hO.mem_nhds ha) fun q hq ↦ ht.contDiffAt (hO.mem_nhds hq)
  obtain ⟨r, φ, hr, hφ, hφa, hφO, hΘφ, himg, himm, hform⟩ :=
    CobordismGeneral.Sites.exists_chart_secondDeriv_mem (ψ := fun q ↦ (χ q, q.2)) E hO ha hf
      (hχ.prodMk contDiffOn_snd) hΘd.fderiv hcrit' hR fun B hB ↦ by
        have hBρ : ∀ u, ρ B u u = fderiv ℝ (fderiv ℝ fun e ↦ t (e, x)) a (e.symm u) (e.symm u) :=
          fun u ↦ by rw [hρ, hB, hdd, hEu, ← fderiv_fderiv_slice hev]
        exact ⟨fun v hv hv' ↦ (hBρ v).trans_lt (hneg' v hv' hv),
          fun v hv hv' ↦ (hpos' v hv' hv).trans_eq (hBρ v).symm⟩
  set z₀ : (Fin d → ℝ) × W := (χ (a, x), x)
  have hz₀ : z₀ ∈ ball z₀ r := mem_ball_self hr
  have hφ₂ : ∀ q ∈ ball z₀ r, φ q = ((φ q).1, q.2) := fun q hq ↦
    Prod.ext rfl (congrArg Prod.snd (hΘφ q hq) :)
  have hχφ : ∀ q ∈ ball z₀ r, χ (φ q) = q.1 := fun q hq ↦ congrArg Prod.fst (hΘφ q hq)
  have hcrit₀ : fderiv ℝ ((fun q ↦ t q - L q) ∘ φ) z₀ = 0 := by
    rw [fderiv_comp _ ((hf.contDiffAt (hO.mem_nhds (hφO hz₀))).differentiableAt (by simp))
      ((hφ.contDiffAt (isOpen_ball.mem_nhds hz₀)).differentiableAt (by simp)), hφa, hcrit',
      ContinuousLinearMap.zero_comp]
  obtain ⟨F₁, δ, hδ, hδr, hF₁, hF₁S, hF₁t⟩ := exists_contDiff_forall_fderiv_mem hR
    (convex_morseForms.is_linear_preimage ρ.toLinearMap.isLinear) isOpen_ball hz₀
    (hf.comp hφ hφO) hcrit₀ (hform _ hz₀)
  have hsub : ball z₀ δ ⊆ ball z₀ r := hδr
  refine ⟨ball z₀ δ, φ '' ball z₀ δ, fun q ↦ (φ q).1, fun q ↦ F₁ q + L q, isOpen_ball, ?_,
    (image_mono hsub).trans hφO.image_subset, ⟨z₀, mem_ball_self hδ, hφa⟩,
    contDiff_fst.comp_contDiffOn (hφ.mono hsub),
    ⟨fun q hq ↦ ⟨q, hq, hφ₂ q (hsub hq)⟩, fun q hq q' hq' e' ↦ ?_,
      fun y ⟨q, hq, hy⟩ ↦ ⟨q, hq, (hφ₂ q (hsub hq)).symm.trans hy⟩⟩,
    fun q hq ↦ injective_fderiv_fst_slice isOpen_ball hφ
      (fun q hq ↦ (congrArg Prod.snd (hΘφ q hq) :)) (hsub hq) (himm q (hsub hq)),
    hF₁.add L.contDiff, fun q ↦ ?_, fun q hq ↦ ?_, fun q hq i ↦ ?_⟩
  · have himg' : φ '' ball z₀ δ =
        φ '' ball z₀ r ∩ (O ∩ (fun q ↦ (χ q, q.2)) ⁻¹' ball z₀ δ) := by
      refine Subset.antisymm ?_ ?_
      · rintro _ ⟨z, hz, rfl⟩
        exact ⟨mem_image_of_mem _ (hsub hz), hφO (hsub hz),
          by rwa [mem_preimage, hΘφ z (hsub hz)]⟩
      · rintro _ ⟨⟨z, hz, rfl⟩, -, hzδ⟩
        exact mem_image_of_mem _ (by rwa [mem_preimage, hΘφ z hz] at hzδ)
    rw [himg']
    exact himg.inter
      ((hχ.continuousOn.prodMk continuousOn_snd).isOpen_inter_preimage hO isOpen_ball)
  · have hqq : φ q = φ q' := by rw [hφ₂ q (hsub hq), hφ₂ q' (hsub hq')]; exact e'
    rw [← hΘφ q (hsub hq), hqq, hΘφ q' (hsub hq')]
  · rw [show fderiv ℝ (fderiv ℝ fun p ↦ F₁ (p, q.2) + L (p, q.2)) q.1 =
      ρ (fderiv ℝ (fderiv ℝ F₁) q) from ContinuousLinearMap.ext fun u ↦
        ContinuousLinearMap.ext fun v ↦ (fderiv_fderiv_slice_add_linear hF₁ L q u v).trans
          (hρ _ _ _).symm]
    exact hF₁S q
  · show F₁ q + L q = t ((φ q).1, q.2)
    rw [hF₁t hq, ← hφ₂ q (hsub hq)]
    have hL : L (φ q) = L q := by rw [hφ₂ q (hsub hq)]; simp [L]
    simp [hL]
  · show h ((φ q).1, q.2) i = _
    rw [← hφ₂ q (hsub hq), ← hχφ q (hsub hq), hχh]

end TangleGeneral.Higher
