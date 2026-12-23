import Canon.CobordismGeneral.Generation.Proofs.Slopes.Rows
import Canon.Other.Proofs.Lemmas.HigherCategory.Manifold.SmoothAlongFibres
import Canon.TangleGeneral.Higher.Proofs.Morse.Chart
import Canon.TangleGeneral.Higher.Proofs.Morse.Coordinates
import Canon.TangleGeneral.Higher.Proofs.StepLocal.NewHessian

/-!
# A Morse form near a new point of a member

Let the marks of a point of a member allow the middle of a step of index `j` and not the filtration
before it, and let the Hessian of the height be positive, below the top index, where the last `j`
horizontal coordinates are stationary.  Then near the point the member has coordinates which begin
with these and in which the height extends to all coordinates with Hessians negative on the first
`j` axes and positive on the others.  So small boxes around the point see an aligned Morse form.

## Main results

* `TangleGeneral.Higher.exists_memberForm`: the form near the point.
* `TangleGeneral.Higher.exists_hasMorsePatchOn`: the member near the point has a patch on every set.
-/

open Set Filter Canon.Bordism HigherBord CobordismGeneral
open CobordismGeneral.Generation (morseForms rowDir)
open scoped ContDiff Topology

noncomputable section

-- The second derivative is valued in a space of linear maps, as in Mathlib's default.
set_option maxSynthPendingDepth 3

namespace TangleGeneral.Higher

variable {k n j : ℕ} {P : Type} [TopologicalSpace P] {K : Fin (k + (n + 1)) → ℕ}

/-- **A chart which factors through a graph**: the change of coordinates has bijective
differential, each coordinate pulls back along it, and at a critical point so does the Hessian. -/
theorem chart_through_graph {m N : ℕ} {c : (Fin m → ℝ) → Fin N → ℝ}
    {G : (Fin m → ℝ) → Fin N → ℝ} {ψ : (Fin m → ℝ) → Fin m → ℝ} {a : Fin m → ℝ}
    (hcs : ContDiffAt ℝ ∞ c 0) (hci : Function.Injective (fderiv ℝ c 0)) (hψ0 : ψ 0 = a)
    (hψ : ContDiffAt ℝ ∞ ψ 0) (hG : ContDiffAt ℝ ∞ G a) (hev : c =ᶠ[𝓝 0] G ∘ ψ) :
    Function.Bijective (fderiv ℝ ψ 0) ∧
      (∀ b, fderiv ℝ (fun ξ ↦ c ξ b) 0 =
        (fderiv ℝ (fun a ↦ G a b) a).comp (fderiv ℝ ψ 0)) ∧
      ∀ b, fderiv ℝ (fun a ↦ G a b) a = 0 → ∀ u z,
        fderiv ℝ (fderiv ℝ fun ξ ↦ c ξ b) 0 u z =
          fderiv ℝ (fderiv ℝ fun a ↦ G a b) a (fderiv ℝ ψ 0 u) (fderiv ℝ ψ 0 z) := by
  subst hψ0
  have hcd : ∀ b, fderiv ℝ (fun ξ ↦ c ξ b) 0 =
      (fderiv ℝ (fun a ↦ G a b) (ψ 0)).comp (fderiv ℝ ψ 0) := fun b ↦ by
    rw [show fderiv ℝ (fun ξ ↦ c ξ b) 0 = fderiv ℝ ((fun a ↦ G a b) ∘ ψ) 0 from
      Filter.EventuallyEq.fderiv_eq (hev.fun_comp fun y ↦ y b)]
    exact fderiv_comp (g := fun a ↦ G a b) 0 ((contDiffAt_pi.1 hG b).differentiableAt (by simp))
      (hψ.differentiableAt (by simp))
  have hi : Function.Injective (fderiv ℝ ψ 0) := fun u z huz ↦ hci <| funext fun b ↦ by
    have hd : ∀ u, fderiv ℝ c 0 u b = fderiv ℝ (fun ξ ↦ c ξ b) 0 u := fun u ↦ by
      rw [fderiv_pi fun i ↦ (contDiffAt_pi.1 hcs i).differentiableAt (by simp)]
      rfl
    rw [hd, hd, hcd, ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply, huz]
  refine ⟨⟨hi, (LinearMap.injective_iff_surjective (f := (fderiv ℝ ψ 0).toLinearMap)).1 hi⟩,
    hcd, fun b hb u z ↦ ?_⟩
  have h3 : (3 : WithTop ℕ∞) ≤ ∞ := WithTop.coe_le_coe.2 le_top
  rw [show fderiv ℝ (fderiv ℝ fun ξ ↦ c ξ b) 0 = fderiv ℝ (fderiv ℝ ((fun a ↦ G a b) ∘ ψ)) 0 from
    (Filter.EventuallyEq.fderiv (hev.fun_comp fun y ↦ y b)).fderiv_eq]
  exact CobordismLow.DimensionTwo.Framed.fderiv_fderiv_comp_of_fderiv_eq_zero
    (t := fun a ↦ G a b) ((contDiffAt_pi.1 hG b).of_le h3) (hψ.of_le h3) hb u z

/-- **The form near a new point** of a member. -/
theorem exists_memberForm {v : P → FamilyMember (k + (n + 1)) 1 K}
    (hv : IsMemberFamily (n + 1) v) (h0 : ∀ s, ∀ e ∈ (v s).part 0, e.1 = 0) {x : P}
    {e : Canon.Bordism.Ambient (k + (n + 1))} (he : e ∈ (v x).part 0) {w : Mark k n}
    (hmid : HasFrameData (fun J : CriticalData (n + 1) ↦ J.IsBeforeBirths j) ((v x).part 0) e w)
    (hnew : ¬ HasFrameData (CriticalData.IsInFiltration j) ((v x).part 0) e w)
    (hrows : j ≤ n → HasFrameData (fun J : CriticalData (n + 1) ↦ J.IsInFiltration j ∨
      ∀ u, u ≠ 0 → (∀ i : Fin j, J.slope u (rowDir i) = 0) → 0 < J.hessian u u)
        ((v x).part 0) e w) :
    ∃ (O : Set (Fin (k + (n + 1)) → ℝ)) (dom : Set (Fin (n + 1) → ℝ))
      (φ : (Fin (n + 1) → ℝ) → Fin (k + (n + 1)) → ℝ) (F : (Fin (n + 1) → ℝ) → ℝ),
      IsOpen O ∧ e.2 ∈ O ∧ IsOpen dom ∧ ContDiffOn ℝ ∞ φ dom ∧
      (∀ p ∈ dom, Function.Injective (fderiv ℝ φ p)) ∧ InjOn φ dom ∧
      (∀ y, ((0 : ℕ → ℝ), y) ∈ (v x).part 0 ∧ y ∈ O ↔ ∃ p ∈ dom, φ p = y) ∧
      ContDiff ℝ ∞ F ∧ (∀ p, fderiv ℝ (fderiv ℝ F) p ∈ morseForms j) ∧
      (∀ p ∈ dom, φ p (Fin.last (k + n)) = F p) ∧
      ∀ p ∈ dom, ∀ (_ : j ≤ n) (i : Fin j),
        φ p ⟨k + n - j + i, by omega⟩ = p ⟨i, by omega⟩ := by
  classical
  simp only [HasFrameData, FramedFunctions.HasDataAt, not_forall] at hnew
  obtain ⟨f, hf, c₀, hc, hcrit, hnot⟩ := hnew
  set J := criticalData c₀ (readLabels w f)
  have hM : J.IsMorse j := (hmid f hf c₀ hc hcrit).isMorse_of_not hnot
  obtain ⟨hj, Pm, hP, -, -⟩ := id hM
  obtain ⟨c, hcs, hce, hci, hcm, hfun⟩ := exists_timesParam (h0 x) hf hc
  obtain ⟨Og, W, ρ, g, hOg, hW, heW, hg, hgm, huniq⟩ :=
    exists_memberGraph (k := k + n) hv h0 he
  let G : (Fin (n + 1) → ℝ) → Fin (k + (n + 1)) → ℝ := fun a ↦ g (a, x)
  -- the slice of the graph
  let A : Set (Fin (n + 1) → ℝ) :=
    {a | (a, x) ∈ Og} ∩ (fun a ↦ ((((0 : ℕ → ℝ), G a) :
      Canon.Bordism.Ambient (k + (n + 1))), x)) ⁻¹' W
  have hGat : ∀ a, (a, x) ∈ Og → ContDiffAt ℝ ∞ G a := fun a ha ↦ hg.1 (a, x) ha
  have hA : IsOpen A :=
    ContinuousOn.isOpen_inter_preimage (fun a ha ↦ ((continuousAt_const.prodMk
      (hGat a ha).continuousAt).prodMk continuousAt_const).continuousWithinAt)
      (hOg.preimage (Continuous.prodMk_left x)) hW
  obtain ⟨heO, hge, -⟩ := huniq e x heW he
  have he0 : ((0 : ℕ → ℝ), e.2) = e := Prod.ext (h0 x e he).symm rfl
  have ha₀ : ρ e ∈ A := by
    refine ⟨heO, ?_⟩
    show ((((0 : ℕ → ℝ), G (ρ e)) : Canon.Bordism.Ambient (k + (n + 1))), x) ∈ W
    rw [show G (ρ e) = e.2 from hge, he0]
    exact heW
  -- the chart factors through the graph
  let ψ : (Fin (n + 1) → ℝ) → Fin (n + 1) → ℝ := fun ξ ↦ ρ ((0 : ℕ → ℝ), c ξ)
  have hψ0 : ψ 0 = ρ e := by
    show ρ _ = _
    rw [hce, he0]
  have hψ : ContDiffAt ℝ ∞ ψ 0 :=
    (ρ.comp (ContinuousLinearMap.inr ℝ _ _)).contDiff.contDiffAt.comp 0 hcs
  have hev : c =ᶠ[𝓝 0] G ∘ ψ := by
    have hin : ∀ᶠ ξ in 𝓝 (0 : Fin (n + 1) → ℝ),
        ((((0 : ℕ → ℝ), c ξ) : Canon.Bordism.Ambient (k + (n + 1))), x) ∈ W := by
      refine ((continuousAt_const.prodMk hcs.continuousAt).prodMk
        continuousAt_const).eventually (hW.mem_nhds ?_)
      show ((((0 : ℕ → ℝ), c 0) : Canon.Bordism.Ambient (k + (n + 1))), x) ∈ W
      rwa [hce, he0]
    filter_upwards [hin, hcm] with ξ hξ hξm
    exact (huniq _ x hξ hξm).2.1.symm
  obtain ⟨⟨hDi, hDs⟩, hcd, hcH⟩ :=
    chart_through_graph hcs hci hψ0 hψ (hGat _ heO) hev
  set D := fderiv ℝ ψ 0
  have hlast : (fun ξ ↦ c ξ (Fin.last (k + n))) = fun ξ ↦ (c₀ ξ).2 (Fin.last n) :=
    hfun (Fin.last n)
  let t₀ : (Fin (n + 1) → ℝ) → ℝ := fun a ↦ G a (Fin.last (k + n))
  have hcrit₀ : fderiv ℝ t₀ (ρ e) = 0 := ContinuousLinearMap.ext fun y ↦ by
    obtain ⟨u, rfl⟩ := hDs y
    have h := DFunLike.congr_fun (hcd (Fin.last (k + n))) u
    rw [hlast, hcrit] at h
    exact h.symm
  have hH : ∀ u z, J.hessian u z = fderiv ℝ (fderiv ℝ t₀) (ρ e) (D u) (D z) := fun u z ↦ by
    rw [← hcH _ hcrit₀ u z, show J = _ from criticalData_eq_ofJet hc.contDiffAt_snd _, hlast]
    rfl
  -- the height and the rows over the slice
  let t : (Fin (n + 1) → ℝ) × (Fin 0 → ℝ) → ℝ := fun q ↦ t₀ q.1
  let h : (Fin (n + 1) → ℝ) × (Fin 0 → ℝ) → Fin j → ℝ := fun q i ↦
    if j ≤ n then G q.1 (Fin.natAdd k (rowDir i)) else q.1 (Fin.castLE hj i)
  have hGc : ∀ b, ContDiffOn ℝ ∞ (fun q : (Fin (n + 1) → ℝ) × (Fin 0 → ℝ) ↦ G q.1 b)
      (A ×ˢ univ) := fun b q hq ↦
    ((contDiffAt_pi.1 (hGat _ hq.1.1) b).comp q contDiffAt_fst).contDiffWithinAt
  have hh : ContDiffOn ℝ ∞ h (A ×ˢ univ) := contDiffOn_pi.2 fun i ↦ by
    by_cases hjn : j ≤ n
    · simp only [h, if_pos hjn]
      exact hGc _
    · simp only [h, if_neg hjn]
      exact ((contDiff_apply ℝ ℝ _).comp contDiff_fst).contDiffOn
  have hpos : ∀ u, fderiv ℝ (fun a ↦ h (a, (0 : Fin 0 → ℝ))) (ρ e) u = 0 → u ≠ 0 →
      0 < fderiv ℝ (fderiv ℝ t₀) (ρ e) u u := fun u hu hne ↦ by
    have hda : DifferentiableAt ℝ (fun a ↦ h (a, (0 : Fin 0 → ℝ))) (ρ e) :=
      DifferentiableAt.comp (g := h) (ρ e)
        ((hh.contDiffAt ((hA.prod isOpen_univ).mem_nhds ⟨ha₀, trivial⟩)).differentiableAt
          (by simp)) (hasFDerivAt_prodMk_left (𝕜 := ℝ) (ρ e) _).differentiableAt
    have hui : ∀ i, fderiv ℝ (fun a ↦ h (a, (0 : Fin 0 → ℝ)) i) (ρ e) u = 0 := fun i ↦ by
      rw [(hasFDerivAt_pi'.1 hda.hasFDerivAt i).fderiv]
      exact congrFun hu i
    by_cases hjn : j ≤ n
    · obtain ⟨z, rfl⟩ := hDs u
      rw [← hH]
      refine ((hrows hjn f hf c₀ hc hcrit).resolve_left hnot) z
        (fun hz ↦ hne (by rw [hz, map_zero])) fun i ↦ ?_
      have hi := hui i
      simp only [h, if_pos hjn] at hi
      rw [← ContinuousLinearMap.comp_apply, ← hcd, hfun] at hi
      show fderiv ℝ (fun ξ ↦ (c₀ ξ).2) 0 z (rowDir i) = 0
      rwa [fderiv_pi fun b ↦ (contDiffAt_pi.1 hc.contDiffAt_snd b).differentiableAt (by simp),
        ContinuousLinearMap.coe_pi']
    · refine absurd (funext fun i ↦ ?_) hne
      have hi := hui ⟨i, by omega⟩
      simp only [h, if_neg hjn] at hi
      rw [show Fin.castLE hj ⟨i, by omega⟩ = i from Fin.ext rfl,
        (hasFDerivAt_apply i (ρ e)).fderiv] at hi
      simpa using hi
  obtain ⟨B, S, ξ, F, hB, hS, hSA, hxS, hξ, hbij, himm, hF, hFm, hFt, hrow⟩ :=
    exists_formCoordinates (t := t) (h := h) (x := (0 : Fin 0 → ℝ)) hj
      (hA.prod isOpen_univ) (hGc _) hh ⟨ha₀, trivial⟩ hcrit₀
      (N := (LinearMap.range Pm).map D.toLinearMap)
      (by rw [← (Submodule.equivMapOfInjective _ hDi _).finrank_eq, hP.finrank_range])
      (fun y hy hne ↦ by
        obtain ⟨-, ⟨u, rfl⟩, rfl⟩ := hy
        exact (hH (Pm u) (Pm u)).symm.trans_lt
          (hP.neg u fun hu ↦ hne (by rw [hu]; exact map_zero D)))
      hpos
  -- the positions near the point
  let dom : Set (Fin (n + 1) → ℝ) := (fun p ↦ (p, (0 : Fin 0 → ℝ))) ⁻¹' B
  let φ : (Fin (n + 1) → ℝ) → Fin (k + (n + 1)) → ℝ := fun p ↦ G (ξ (p, 0))
  let R : (Fin (k + (n + 1)) → ℝ) → (Fin (n + 1) → ℝ) × (Fin 0 → ℝ) :=
    fun y ↦ (ρ ((0 : ℕ → ℝ), y), 0)
  let O : Set (Fin (k + (n + 1)) → ℝ) := R ⁻¹' S ∩
    (fun y ↦ ((((0 : ℕ → ℝ), y) : Canon.Bordism.Ambient (k + (n + 1))), x)) ⁻¹' W
  have hξA : ∀ p ∈ dom, ξ (p, 0) ∈ A := fun p hp ↦ (hSA (hbij.mapsTo hp)).1
  have hξd : ∀ p ∈ dom, ContDiffAt ℝ ∞ (fun p ↦ ξ (p, (0 : Fin 0 → ℝ))) p := fun p hp ↦
    (hξ.contDiffAt (hB.mem_nhds hp)).comp p (contDiffAt_id.prodMk contDiffAt_const)
  have hρG : ∀ p ∈ dom, ρ ((0 : ℕ → ℝ), φ p) = ξ (p, 0) := fun p hp ↦
    (hgm (ξ (p, 0), x) (hξA p hp).1).2
  have hφd : ∀ p ∈ dom, ContDiffAt ℝ ∞ φ p := fun p hp ↦
    ContDiffAt.comp (g := G) p (hGat _ (hξA p hp).1) (hξd p hp)
  refine ⟨O, dom, φ, fun p ↦ F (p, 0), ?_, ⟨?_, ?_⟩, hB.preimage (Continuous.prodMk_left 0),
    fun p hp ↦ (hφd p hp).contDiffWithinAt, fun p hp u z huz ↦ ?_, fun p hp p' hp' hpp ↦ ?_,
    fun y ↦ ⟨fun ⟨hy, hyS, hyW⟩ ↦ ?_, fun ⟨p, hp, hpy⟩ ↦ ?_⟩,
    hF.comp (contDiff_id.prodMk contDiff_const), fun p ↦ hFm (p, 0),
    fun p hp ↦ (hFt _ hp).symm, fun p hp hjn i ↦ ?_⟩
  · exact (hS.preimage ((ρ.continuous.comp (continuous_const.prodMk continuous_id)).prodMk
      continuous_const)).inter
      (hW.preimage ((continuous_const.prodMk continuous_id).prodMk continuous_const))
  · show (ρ ((0 : ℕ → ℝ), e.2), 0) ∈ S
    rwa [he0]
  · show (((0 : ℕ → ℝ), e.2), x) ∈ W
    rwa [he0]
  · -- an immersion, as the projection inverts the graph
    have hd := (ρ.comp (ContinuousLinearMap.inr ℝ _ _)).hasFDerivAt.comp p
      ((hφd p hp).differentiableAt (by simp)).hasFDerivAt
    have hd' : HasFDerivAt (fun p ↦ ξ (p, (0 : Fin 0 → ℝ))) _ p :=
      hd.congr_of_eventuallyEq (eventually_of_mem
        ((hB.preimage (Continuous.prodMk_left 0)).mem_nhds hp) fun p' hp' ↦ (hρG p' hp').symm)
    exact himm (p, 0) hp (by rw [hd'.fderiv, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.comp_apply, huz]; rfl)
  · have hξe : ξ (p, (0 : Fin 0 → ℝ)) = ξ (p', 0) := by rw [← hρG p hp, ← hρG p' hp', hpp]
    exact congrArg Prod.fst (hbij.injOn hp hp' (Prod.ext hξe rfl))
  · obtain ⟨b, hb, hbe⟩ := hbij.surjOn hyS
    obtain ⟨b₁, b₂⟩ := b
    obtain rfl : b₂ = 0 := Subsingleton.elim _ _
    refine ⟨b₁, hb, ?_⟩
    have hbρ : ξ (b₁, 0) = ρ ((0 : ℕ → ℝ), y) := congrArg Prod.fst hbe
    show G (ξ (b₁, 0)) = y
    rw [hbρ]
    exact (huniq _ x hyW hy).2.1
  · subst hpy
    refine ⟨(hgm (ξ (p, 0), x) (hξA p hp).1).1, ?_, (hξA p hp).2⟩
    show (ρ ((0 : ℕ → ℝ), φ p), 0) ∈ S
    rw [hρG p hp]
    exact hbij.mapsTo hp
  · have hi := hrow (p, 0) hp i
    simp only [h, if_pos hjn] at hi
    refine Eq.trans (congrArg (G (ξ (p, 0))) (Fin.ext ?_)) hi
    simp only [Fin.val_natAdd, Generation.val_rowDir]
    omega

/-- **A patch near a new point**: near the point a member has an aligned Morse patch of index `j`
on every set. -/
theorem exists_hasMorsePatchOn {v : P → FamilyMember (k + (n + 1)) 1 K}
    (hv : IsMemberFamily (n + 1) v) (h0 : ∀ s, ∀ e ∈ (v s).part 0, e.1 = 0) {x : P}
    {e : Canon.Bordism.Ambient (k + (n + 1))} (he : e ∈ (v x).part 0) {w : Mark k n}
    (hmid : HasFrameData (fun J : CriticalData (n + 1) ↦ J.IsBeforeBirths j) ((v x).part 0) e w)
    (hnew : ¬ HasFrameData (CriticalData.IsInFiltration j) ((v x).part 0) e w)
    (hrows : j ≤ n → HasFrameData (fun J : CriticalData (n + 1) ↦ J.IsInFiltration j ∨
      ∀ u, u ≠ 0 → (∀ i : Fin j, J.slope u (rowDir i) = 0) → 0 < J.hessian u u)
        ((v x).part 0) e w) :
    ∃ O : Set (Fin (k + (n + 1)) → ℝ), IsOpen O ∧ e.2 ∈ O ∧
      ∀ B, HasMorsePatchOn j ({y | ((0 : ℕ → ℝ), y) ∈ (v x).part 0} ∩ O) B := by
  obtain ⟨O, dom, φ, F, hO, heO, hdom, hφ, himm, hinj, hiff, hF, hFm, hlast, hrow⟩ :=
    exists_memberForm hv h0 he hmid hnew hrows
  refine ⟨O, hO, heO, fun B ↦ ⟨univ, Prod.fst ⁻¹' dom, fun q ↦ φ q.1, fun q ↦ F q.1, isOpen_univ,
    subset_univ _,
    { isOpen_params := isOpen_univ
      isOpen := hdom.preimage continuous_fst
      snd_mem := fun _ _ ↦ trivial
      smooth := IsSmoothAlongFibres.of_contDiffOn_fst hdom hφ fun _ hq ↦ hq
      injective_fibreDeriv := fun q hq ↦ himm q.1 hq
      injOn := fun q hq q' hq' hqq ↦
        Prod.ext (hinj hq hq' (Prod.mk.inj hqq).1) (Subsingleton.elim _ _)
      mem_iff := fun y s _ ↦ by
        simp only [inter_univ]
        exact hiff y
      smooth_height := IsSmoothAlongFibres.of_contDiffOn_fst isOpen_univ hF.contDiffOn
        fun _ _ ↦ trivial
      mem_morseForms := fun q ↦ hFm q.1
      last_eq := fun q hq ↦ hlast q.1 hq
      row_eq := fun q hq ↦ hrow q.1 hq }⟩⟩

end TangleGeneral.Higher
