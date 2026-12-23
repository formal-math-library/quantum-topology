import Canon.Other.Proofs.Lemmas.Manifold.Surgery.SliceSurgery.Glue
import Canon.Other.Proofs.Lemmas.QuantumInvariant.CGP.SphereSum.LoopOff
import Canon.Other.Proofs.Lemmas.QuantumInvariant.CGP.SphereSum.ModifiedSum
import Canon.Other.Proofs.Lemmas.QuantumInvariant.CGP.SphereSum.SelfSumDescent
import Canon.Other.Proofs.Lemmas.QuantumInvariant.CGP.SphereSum.SumReading

/-!
# The new loop of a self-sum

A self-sum read as surgery on a link in the product of circle and sphere has one more loop: the
south ray. It is moved inside a window away from the first collar off the link and off the graph,
so that the class of the self-sum is non-integral on it, if the class of the piece is non-integral
on a circle round a strand away from the two balls.

## Main results

* `Canon.ColouredTriple.IsSelfSum.exists_isIsotopicToIdIn_southRay`
-/

noncomputable section

open Set Function Metric Filter OpenPartialHomeomorph
open scoped Real Manifold ContDiff Topology

namespace Canon.ColouredTriple

open CircleSurgery Skein

private abbrev E3 := EuclideanSpace ℝ (Fin 3)

/-- The south ray: at the time `t` its radius is `2 exp (2π (t - 1/4))`. -/
private lemma stereoProd_eq_shellProj (t : ℝ) : stereoProd 1 (t, 0) =
    shellProj ((2 * Real.exp (2 * π * (t - 1 / 4))) • !₂[(0 : ℝ), 0, -1]) := by
  refine congrArg CircleProdSphere.quotientMap ?_
  show polarVec 1 (t, (0 : ℂ)) = shellEquiv _
  rw [shellEquiv_apply, polarVec,
    show 2 * π * t = π / 2 + 2 * π * (t - 1 / 4) by ring, Real.exp_add]
  ext i
  fin_cases i <;> simp [Link.zReflection, sphereVec]
  ring

private lemma stereoProd_periodic : Periodic (fun t : ℝ => stereoProd 1 (t, (0 : ℂ))) 1 :=
  fun t => by
    show stereoProd 1 (t + 1, _) = stereoProd 1 (t, _)
    rw [stereoProd_eq, stereoProd_eq, mul_add, mul_one, Circle.exp_add, Circle.exp_two_pi, mul_one]

private lemma isPreconnected_shell (a b : ℝ) (ha : 0 ≤ a) :
    IsPreconnected {v : E3 | a < ‖v‖ ∧ ‖v‖ < b} := by
  have h : {v : E3 | a < ‖v‖ ∧ ‖v‖ < b} =
      (fun p : ℝ × E3 => p.1 • p.2) '' (Ioo a b ×ˢ sphere 0 1) := by
    ext v
    constructor
    · intro hv
      have h0 : 0 < ‖v‖ := ha.trans_lt hv.1
      exact ⟨(‖v‖, ‖v‖⁻¹ • v), ⟨hv, by simp [norm_smul, h0.ne']⟩,
        smul_inv_smul₀ h0.ne' v⟩
    · rintro ⟨⟨s, u⟩, ⟨hs, hu⟩, rfl⟩
      rw [mem_ofPred_eq, norm_smul, mem_sphere_zero_iff_norm.1 hu, mul_one,
        Real.norm_of_nonneg (ha.trans hs.1.le)]
      exact hs
  rw [h]
  exact (isPreconnected_Ioo.prod (isConnected_sphere (by
    rw [← Module.finrank_eq_rank, finrank_euclideanSpace_fin]; norm_num) (0 : E3)
      zero_le_one).isPreconnected).image _ continuous_smul.continuousOn

/-- The shrinking of space onto a ball about the origin keeps rays. -/
private lemma exists_shrink {δ : ℝ} (hδ : 0 < δ) :
    ∃ S : E3 → E3, IsLocalDiffeomorph (𝓡 3) (𝓡 3) ∞ S ∧ Injective S ∧ range S ⊆ ball 0 δ ∧
      ∀ x, ∃ a : ℝ, 0 < a ∧ S x = a • x := by
  refine ⟨fun x => δ • univUnitBall x, fun x => ?_, fun x y h => univUnitBall.injOn
    (mem_univ x) (mem_univ y) (smul_right_injective E3 hδ.ne' h), ?_,
    fun x => ⟨δ * (√(1 + ‖x‖ ^ 2))⁻¹, by positivity, ?_⟩⟩
  · exact (IsLocalDiffeomorphAt.comp (f := (univUnitBall : E3 → E3)) (K := 𝓡 3) (P := E3)
      ⟨{ toPartialEquiv := univUnitBall.toPartialEquiv
         open_source := isOpen_univ
         open_target := isOpen_ball
         contMDiffOn_toFun := contDiff_univUnitBall.contMDiff.contMDiffOn
         contMDiffOn_invFun := contDiffOn_univUnitBall_symm.contMDiffOn },
        mem_univ x, fun _ _ => rfl⟩
      (hg := (ContinuousLinearEquiv.smulLeft (R₁ := ℝ) (M₁ := E3)
        (Units.mk0 δ hδ.ne')).toDiffeomorph.isLocalDiffeomorph _))
  · rintro _ ⟨x, rfl⟩
    rw [mem_ball_zero_iff, norm_smul, Real.norm_of_nonneg hδ.le]
    exact mul_lt_of_lt_one_right hδ (mem_ball_zero_iff.1 (univUnitBall.map_source (mem_univ x)))
  · show δ • univUnitBall x = _
    rw [univUnitBall_apply, smul_smul]

variable {r : ℕ} [r.AtLeastTwo] {X Y : ColouredTriple r} {φ₁ φ₂ : E3 → Y.manifold.carrier}
  {e : Y.manifold.carrier → X.manifold.carrier}
  {t : List (TangleEnd (UnrolledWeightModule r))} {x : Fin t.length → ℝ} {L : SpatialFramedLink}
  {τ : Fin L.numComponents → ℝ × ℂ → E3} {ψ : SphereThree → Y.manifold.carrier}
  {σ : Fin L.numComponents → ℝ × ℂ → Y.manifold.carrier}

/-- A point of the piece off the balls, the collars and the new cores is seen in the shell
between the radii `4` and `exp (2π)`, off the link. -/
private lemma exists_mem_shell (hg : L.toLink.IsSurgeryGluing Y.manifold.orientation τ ψ σ)
    (hk₁ : ∀ w ∈ closedBall (0 : E3) 4,
      toSphereThree w ∉ L.toLink.sphereImage ∧ ψ (toSphereThree w) = φ₁ w)
    (hk₂ : ∀ w ∈ closedBall (0 : E3) 4,
      periodTurnChart w ∉ L.toLink.sphereImage ∧ ψ (periodTurnChart w) = φ₂ w)
    {y : Y.manifold.carrier} (hy : y ∉ φ₁ '' closedBall 0 1 ∪ φ₂ '' closedBall 0 1)
    (hy' : y ∉ φ₁ '' collarShell ∪ φ₂ '' collarShell) (hσ : ∀ i s, σ i (s, 0) ≠ y) :
    ∃ v : E3, 4 ≤ ‖v‖ ∧ ‖v‖ ≤ Real.exp (2 * π) ∧ v ∉ L.toLink.image ∧
      ψ (toSphereThree v) = y := by
  set Λ := Real.exp (2 * π) with hΛ
  rcases hg.cover y with ⟨q, hq, rfl⟩ | ⟨i, s, hs⟩
  swap
  · exact absurd hs (hσ i s)
  have hqN : q ≠ SphereThree.northPole := fun e' => hy <| .inr
    ⟨0, mem_closedBall_self zero_le_one, by
      rw [← (hk₂ 0 (mem_closedBall_self (by norm_num))).2, e', periodTurnChart, smul_zero,
        turnChart_zero]⟩
  obtain ⟨v, rfl⟩ : ∃ v, toSphereThree v = q := ⟨_, toSphereThree_ofSphereThree hqN⟩
  have hsmall : ∀ (φ : E3 → Y.manifold.carrier) (w : E3), φ w = ψ (toSphereThree v) → ‖w‖ < 4 →
      ψ (toSphereThree v) ∈ φ '' closedBall 0 1 ∪ φ '' collarShell := fun φ w hw h4 =>
    (le_or_gt ‖w‖ 1).elim (fun h1 => .inl ⟨w, mem_closedBall_zero_iff.2 h1, hw⟩)
      fun h1 => .inr ⟨w, ⟨h1, h4⟩, hw⟩
  refine ⟨v, not_lt.1 fun h4 => ?_, not_lt.1 fun h5 => ?_, fun hm => hq ⟨v, hm, rfl⟩, rfl⟩
  · exact (hsmall φ₁ v (hk₁ v (mem_closedBall_zero_iff.2 h4.le)).2.symm h4).elim
      (fun h => hy (.inl h)) fun h => hy' (.inl h)
  · have hv0 : 0 < ‖v‖ := (Real.exp_pos _).trans h5
    set w := sphereTurn (Λ⁻¹ • v) with hw
    have hn : ‖w‖ = 4 * Λ / ‖v‖ := by
      rw [hw, norm_sphereTurn, norm_smul, Real.norm_of_nonneg (inv_nonneg.2 (Real.exp_pos _).le)]
      field_simp
      exact hΛ.symm
    have h4 : ‖w‖ < 4 := by rw [hn, div_lt_iff₀ hv0]; linarith
    have hw0 : w ≠ 0 := norm_pos_iff.1 (by rw [hn]; positivity)
    have hψ : φ₂ w = ψ (toSphereThree v) := by
      rw [← (hk₂ w (mem_closedBall_zero_iff.2 h4.le)).2, periodTurnChart_eq hw0, hw,
        sphereTurn_sphereTurn, smul_smul, ← hΛ, mul_inv_cancel₀ (hΛ ▸ (Real.exp_pos _).ne'),
        one_smul]
    exact (hsmall φ₂ w hψ h4).elim (fun h => hy (.inr h)) fun h => hy' (.inr h)

/-- **The new loop.** In the product of circle and sphere that reads a self-sum, the south ray is
moved inside the window between the radii `3` and `2 exp (2π)` off the link and the graph, and
the class of the self-sum is non-integral on it: a point of it is brought next to a strand of the
piece away from the balls round which the class of the piece is non-integral. -/
theorem IsSelfSum.exists_isIsotopicToIdIn_southRay (h : X.IsSelfSum Y φ₁ φ₂ e t x)
    (hg : L.toLink.IsSurgeryGluing Y.manifold.orientation τ ψ σ)
    (hk₁ : ∀ w ∈ closedBall (0 : E3) 4,
      toSphereThree w ∉ L.toLink.sphereImage ∧ ψ (toSphereThree w) = φ₁ w)
    (hk₂ : ∀ w ∈ closedBall (0 : E3) 4,
      periodTurnChart w ∉ L.toLink.sphereImage ∧ ψ (periodTurnChart w) = φ₂ w)
    (hcore : ∀ i s, σ i (s, 0) ∉ Y.graph.image)
    {τ' : Fin L.numComponents → ℝ × ℂ → E3}
    {σ' : Fin L.numComponents → ℝ × ℂ → X.manifold.carrier}
    {E : CircleTimesSphere → X.manifold.carrier}
    (h' : IsDilationGluing X.manifold.orientation L.toLink τ' E σ')
    (hE : ∀ v : E3, 1 < ‖v‖ → ‖v‖ < 4 * Real.exp (2 * π) → v ∉ L.toLink.image →
      ψ (toSphereThree v) ∉ φ₁ '' closedBall 0 1 ∪ φ₂ '' closedBall 0 1 ∧
        E (shellProj v) = e (ψ (toSphereThree v)))
    {χ : E3 → Y.manifold.carrier} (hχ : IsLocalDiffeomorph (𝓡 3) (𝓡 3) ∞ χ)
    (hχi : Injective χ) (hχd : Disjoint (range χ) (φ₁ '' closedBall 0 4 ∪ φ₂ '' closedBall 0 4))
    (hax : ∀ z, χ z ∈ Y.graph.image ↔ z 0 = 0 ∧ z 1 = 0)
    {μ : C(Circle, ↥Y.graph.imageᶜ)}
    (hμ : ∀ w : Circle, (μ w : Y.manifold.carrier) = χ !₂[(w : ℂ).re, (w : ℂ).im, 0])
    (hμS : Y.omega (loopHomologyClass μ) ∉ integralDegrees) :
    ∃ g, IsIsotopicToIdIn (𝓡 3)
        (shellProj '' {v : E3 | 3 < ‖v‖ ∧ ‖v‖ < 2 * Real.exp (2 * π)}) g ∧
      (∀ s, g (stereoProd 1 (s, 0)) ∉ shellProj '' L.toLink.image ∧
        E (g (stereoProd 1 (s, 0))) ∉ X.graph.image) ∧
      ∀ γ : C(Circle, ↥X.graph.imageᶜ),
        (∀ s : ℝ, (γ (Circle.exp (2 * π * s)) : X.manifold.carrier) =
          E (g (stereoProd 1 (s, 0)))) →
          X.omega (loopHomologyClass γ) ∉ integralDegrees := by
  set Λ := Real.exp (2 * π) with hΛdef
  have hΛ : 7 < Λ := seven_lt_exp_two_pi
  set B := φ₁ '' closedBall 0 1 ∪ φ₂ '' closedBall 0 1
  set S := {v : E3 | 3 < ‖v‖ ∧ ‖v‖ < 2 * Λ}
  set W := shellProj '' S
  set Z := shellProj '' L.toLink.image
  have hcurve := norm_curve_mem (L := L) (fun w hw => (hk₁ w hw).1) fun w hw => (hk₂ w hw).1
  have hS0 : ∀ v ∈ S, v ≠ 0 := fun v hv => norm_pos_iff.1 (three_pos.trans hv.1)
  have hZW : Z ⊆ W := image_mono fun v hv => by
    obtain ⟨i, s, rfl⟩ := mem_iUnion.1 hv
    exact ⟨by linarith [(hcurve i s).1], by linarith [(hcurve i s).2]⟩
  -- points of the piece seen in the window
  have hlift : ∀ y ∉ B, y ∉ φ₁ '' collarShell ∪ φ₂ '' collarShell → (∀ i s, σ i (s, 0) ≠ y) →
      ∃ p ∈ W \ Z, E p = e y := fun y h1 h2 h3 => by
    obtain ⟨v, hv4, hvΛ, hvL, rfl⟩ := exists_mem_shell hg hk₁ hk₂ h1 h2 h3
    have hv : v ∈ periodShell := ⟨by linarith, by rw [← hΛdef]; linarith⟩
    exact ⟨_, ⟨⟨v, ⟨by linarith, by linarith⟩, rfl⟩,
      fun hm => hvL ((h'.shellProj_mem_iff hv).1 hm)⟩,
      (hE v (by linarith) (by linarith) hvL).2⟩
  -- the copy of space about the strand
  have hσc : IsClosed (⋃ i, range fun s => σ i (s, 0)) := isClosed_iUnion_of_finite fun i => by
    rw [← (show Periodic (fun s => σ i (s, 0)) 1 from fun s => hg.solid_periodic i s 0).image_Icc
      one_pos 0]
    exact (isCompact_Icc.image (continuous_iff_continuousAt.2 fun s =>
      (hg.solid_localDiffeomorph i (s, 0)).contMDiffAt.continuousAt.comp
        (f := fun s : ℝ => (s, (0 : ℂ))) (by fun_prop))).isClosed
  obtain ⟨δ, hδ, hδσ⟩ := Metric.isOpen_iff.1
    (hσc.isOpen_compl.preimage hχ.contMDiff.continuous) 0 fun hm => by
      obtain ⟨i, s, hs⟩ := mem_iUnion.1 hm
      exact hcore i s ((show σ i (s, 0) = χ 0 from hs) ▸ (hax 0).2 ⟨rfl, rfl⟩)
  obtain ⟨Sq, hSq, hSqi, hSqr, hSqa⟩ := exists_shrink hδ
  have h14 : ∀ φ : E3 → Y.manifold.carrier,
      φ '' closedBall 0 1 ⊆ φ '' closedBall 0 4 ∧ φ '' collarShell ⊆ φ '' closedBall 0 4 :=
    fun φ => ⟨image_closedBall_one_subset φ, image_collarShell_subset φ⟩
  have hχB : ∀ z, χ z ∉ B := fun z hm => disjoint_left.1 hχd (mem_range_self z) <|
    hm.imp (fun h => (h14 φ₁).1 h) fun h => (h14 φ₂).1 h
  have hχC : ∀ z, χ z ∉ φ₁ '' collarShell ∪ φ₂ '' collarShell := fun z hm =>
    disjoint_left.1 hχd (mem_range_self z) <| hm.imp (fun h => (h14 φ₁).2 h) fun h => (h14 φ₂).2 h
  set f := e ∘ χ ∘ Sq with hfdef
  have hex : ∀ z, ∃ p ∈ W \ Z, E p = f z := fun z => hlift _ (hχB _) (hχC _) fun i s hs =>
    hδσ (hSqr (mem_range_self z)) (mem_iUnion.2 ⟨i, s, hs⟩)
  choose φ hφWZ hφE using hex
  have hld : ∀ z, IsLocalDiffeomorphAt (𝓡 3) (𝓡 3) ∞ f z := fun z =>
    ((hSq z).comp (hg := hχ (Sq z))).comp (hg := h.exterior.isLocalDiffeomorphAt _ (hχB _))
  have hZc : IsClosed Z := h'.isClosed_image
  have hφd : IsLocalDiffeomorph (𝓡 3) (𝓡 3) ∞ φ := fun z => by
    have : Nonempty CircleTimesSphere := ⟨φ z⟩
    have hinv := (isLocalDiffeomorphAt_invFunOn_of_injOn (o := flatOrientation)
      (o' := X.manifold.orientation) hZc.isOpen_compl h'.exterior_localDiffeomorph
      h'.exterior_injOn (hφWZ z).2).1
    rw [hφE] at hinv
    exact ((hld z).comp (hg := hinv)).congr_of_eventuallyEq (.of_forall fun z' => by
      show φ z' = invFunOn E Zᶜ (f z')
      rw [← hφE z']
      exact (h'.exterior_injOn.leftInvOn_invFunOn (hφWZ z').2).symm)
  have hφi : Injective φ := fun a b hab => by
    have he : e (χ (Sq a)) = e (χ (Sq b)) :=
      (hφE a).symm.trans ((congrArg E hab).trans (hφE b))
    rcases h.eq_iff _ (hχB _) _ (hχB _) he with e' | ⟨u, hu, ⟨e', -⟩ | ⟨e', -⟩⟩
    · exact hSqi (hχi e')
    · exact (hχC (Sq a) (.inl ⟨u, hu, e'.symm⟩)).elim
    · exact (hχC (Sq b) (.inl ⟨u, hu, e'.symm⟩)).elim
  have haxφ : ∀ z, φ z ∈ Z ∪ E ⁻¹' X.graph.image ↔ z 0 = 0 ∧ z 1 = 0 := fun z => by
    obtain ⟨a, ha, he⟩ := hSqa z
    rw [mem_union, or_iff_right (hφWZ z).2, mem_preimage, hφE, hfdef, comp_apply, comp_apply,
      h.exterior.mem_image_iff (hχB _), hax, he]
    simp [ha.ne']
  -- the small circle round it
  let p : ℝ → E3 := fun s => !₂[(Circle.exp (2 * π * s) : ℂ).re, (Circle.exp (2 * π * s) : ℂ).im, 0]
  have hpc : Continuous p := (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i => by
    fin_cases i <;> simp <;> fun_prop)
  have hpp : ∀ s, p (s + 1) = p s := fun s => by
    simp only [p, mul_add, mul_one, Circle.exp_add, Circle.exp_two_pi]
  have hp0 : ∀ s, ¬(p s 0 = 0 ∧ p s 1 = 0) := fun s hs => Circle.coe_ne_zero _
    (Complex.ext (z := (Circle.exp (2 * π * s) : ℂ)) (w := 0)
      (by simpa [p, -Circle.coe_exp] using hs.1) (by simpa [p, -Circle.coe_exp] using hs.2))
  have hoff : ∀ u ∈ Icc (0 : ℝ) 1, ∀ s, χ ((1 - u) • p s + u • Sq (p s)) ∈ Y.graph.imageᶜ := by
    intro u hu s hm
    obtain ⟨a, ha, he⟩ := hSqa (p s)
    rw [he, smul_smul, ← add_smul, hax] at hm
    have hc : 1 - u + u * a ≠ 0 := by
      rcases eq_or_lt_of_le hu.1 with rfl | h0
      · norm_num
      · exact (add_pos_of_nonneg_of_pos (sub_nonneg.2 hu.2) (mul_pos h0 ha)).ne'
    simp only [PiLp.smul_apply, smul_eq_mul, mul_eq_zero, hc, false_or] at hm
    exact hp0 s hm
  obtain ⟨μ₀, hμ₀⟩ := exists_circleLoop (S := Y.graph.imageᶜ) (f := fun s => χ (Sq (p s)))
    (hχ.contMDiff.continuous.comp (hSq.contMDiff.continuous.comp hpc))
    (fun s => by simp [hpp]) fun s => by simpa using hoff 1 ⟨zero_le_one, le_rfl⟩ s
  have hclass : loopHomologyClass μ₀ = loopHomologyClass μ := by
    refine (loopHomologyClass_eq_of_periodic (S := Y.graph.imageᶜ)
      (H := fun u s => χ ((1 - u) • p s + u • Sq (p s))) ?_ (fun u s => by simp [hpp]) hoff
      (a := μ) (b := μ₀) (fun s => by simp [hμ, p]) fun s => by simp [hμ₀]).symm
    exact hχ.contMDiff.continuous.comp (((continuous_const.sub continuous_fst).smul
      (hpc.comp continuous_snd)).add
        (continuous_fst.smul (hSq.contMDiff.continuous.comp (hpc.comp continuous_snd))))
  have hμB : ∀ w, (μ₀ w : Y.manifold.carrier) ∉ B := fun w => by
    obtain ⟨a, rfl⟩ := Circle.exp_surjective w
    rw [show a = 2 * π * (a / (2 * π)) by field_simp, hμ₀]
    exact hχB _
  have hexp : ∀ w : Circle, ∃ s : ℝ, Circle.exp (2 * π * s) = w := fun w => by
    obtain ⟨a, rfl⟩ := Circle.exp_surjective w
    exact ⟨a / (2 * π), by field_simp⟩
  let μ' : C(Circle, ↥X.graph.imageᶜ) :=
    ⟨fun w => ⟨e (μ₀ w), fun hm => (μ₀ w).2 ((h.exterior.mem_image_iff (hμB w)).1 hm)⟩,
      (continuous_iff_continuousAt.2 fun w =>
        (h.exterior.isLocalDiffeomorphAt _ (hμB w)).contMDiffAt.continuousAt.comp
          (f := fun w => (μ₀ w : Y.manifold.carrier))
          (continuous_subtype_val.comp μ₀.continuous).continuousAt).subtype_mk _⟩
  have hμ'S : X.omega (loopHomologyClass μ') ∉ integralDegrees := by
    rw [h.exterior.omega_eq (c₀ := μ₀) hμB fun _ => rfl, hclass]
    exact hμS
  -- the ray outside the window
  have hout : ∀ s, stereoProd 1 (s, 0) ∉ W →
      stereoProd 1 (s, 0) ∉ Z ∧ E (stereoProd 1 (s, 0)) ∉ X.graph.image := fun s hs => by
    refine ⟨fun hm => hs (hZW hm), ?_⟩
    set k : ℤ := ⌊s - 1 / 4⌋
    set s₁ := s - k with hs₁
    have hk0 : 0 ≤ s₁ - 1 / 4 := by rw [hs₁]; linarith [Int.floor_le (s - 1 / 4)]
    have hk1 : s₁ - 1 / 4 < 1 := by rw [hs₁]; linarith [Int.lt_floor_add_one (s - 1 / 4)]
    have hper : stereoProd 1 (s, (0 : ℂ)) = stereoProd 1 (s₁, 0) := by
      simpa [hs₁] using (stereoProd_periodic.int_mul k s₁)
    rw [hper, stereoProd_eq_shellProj] at hs ⊢
    set ρ := 2 * Real.exp (2 * π * (s₁ - 1 / 4))
    set v := ρ • !₂[(0 : ℝ), 0, -1]
    have hρ2 : 2 ≤ ρ := le_mul_of_one_le_right zero_le_two
      (Real.one_le_exp (mul_nonneg Real.two_pi_pos.le hk0))
    have hρΛ : ρ < 2 * Λ := mul_lt_mul_of_pos_left
      (Real.exp_lt_exp.2 (mul_lt_of_lt_one_right Real.two_pi_pos hk1)) two_pos
    have hn : ‖v‖ = ρ := by
      simp [v, norm_smul, EuclideanSpace.norm_eq, Fin.sum_univ_three,
        abs_of_nonneg (zero_le_two.trans hρ2)]
    have hρ3 : ρ ≤ 3 := not_lt.1 fun h3 => hs ⟨v, ⟨by rwa [hn], by rwa [hn]⟩, rfl⟩
    have hv4 : v ∈ closedBall (0 : E3) 4 := mem_closedBall_zero_iff.2 (by rw [hn]; linarith)
    have hvL : v ∉ L.toLink.image := fun hm => (hk₁ v hv4).1 ⟨v, hm, rfl⟩
    have hvc : v ∈ collarShell := ⟨by linarith, by linarith⟩
    rw [(hE v (by linarith) (by linarith) hvL).2, (hk₁ v hv4).2,
      h.exterior.mem_image_iff (h.collar₁ hvc)]
    rintro (hm | hm)
    · obtain ⟨i, u, hu, hi⟩ := mem_iUnion.1 hm
      obtain ⟨P, hP, hPe⟩ := h.row
      obtain ⟨d, hd, hde⟩ := (congrArg RibbonPicture.ribbons hPe).subset
        ⟨⟨i, u, hu, 1, one_pos, rfl⟩, show Y.graph.curve i u ∈ φ₁ '' collarShell from
          hi.symm ▸ mem_image_of_mem φ₁ hvc⟩
      obtain ⟨-, j, c, -, -, hdp, -⟩ := hP.straight d hd
      have hd' : φ₁ d.framed.proj = φ₁ v := (congrArg (fun d => d.1.proj) hde).trans hi
      have h2 := congrArg (fun z : E3 => z 2) ((h.chart₁.injective hd').symm.trans hdp)
      simp [v] at h2
      linarith
    · obtain ⟨j, q, hq, hj⟩ := mem_iUnion.1 hm
      exact disjoint_left.1 (h.row.disjoint_coupon j) ⟨q, hq, hj⟩ ⟨v, hvc, rfl⟩
  -- the squares
  have hcoup : ∀ q, X.graph.coupon q '' Icc 0 1 ⊆ E '' (W \ Z) := fun q => by
    rintro _ ⟨p₀, hp₀, rfl⟩
    obtain ⟨y, hyB, hy⟩ := h.surjective.ge (mem_univ (X.graph.coupon q p₀))
    obtain ⟨_, ⟨⟨k, rfl⟩, ⟨a, ha⟩⟩, hk⟩ :=
      (congrArg RibbonPicture.coupons h.exterior.picture).superset
        (show (_, _) ∈ ((RibbonPicture.ofGraph X.graph).restrict (e '' Bᶜ)).coupons from
          ⟨⟨q, rfl⟩, ⟨p₀, hp₀⟩, y, hyB, hy⟩)
    set z := Y.graph.coupon k p₀
    have hzB : z ∉ B := fun hm => ha <| hm.imp (h.chart₁.coupon_mem h.row.disjoint_coupon hp₀ a.2)
      (h.chart₂.coupon_mem h.disjoint_coupon₂ hp₀ a.2)
    obtain ⟨p, hp, hpe⟩ := hlift z hzB (fun hm => hm.elim
        (disjoint_left.1 (h.row.disjoint_coupon k) (mem_image_of_mem _ hp₀))
        (disjoint_left.1 (h.disjoint_coupon₂ k) (mem_image_of_mem _ hp₀)))
      fun i s hs => hcore i s (hs ▸ Y.graph.coupon_mem_image k hp₀)
    exact ⟨p, hp, hpe.trans (congrFun (congrArg Prod.fst hk) ⟨p₀, hp₀⟩)⟩
  -- the ray
  have hc : ContMDiff 𝓘(ℝ) (𝓡 3) ∞ fun s : ℝ => stereoProd 1 (s, (0 : ℂ)) := fun s =>
    (isLocalDiffeomorphAt_stereoProd 1 _).contMDiffAt.comp s
      (contDiff_id.prodMk contDiff_const).contMDiff.contMDiffAt
  have hreg : ∀ s, curveVelocity (𝓡 3) (fun s : ℝ => stereoProd 1 (s, (0 : ℂ))) s ≠ 0 := fun s => by
    have hl := isLocalDiffeomorphAt_stereoProd 1 (s, (0 : ℂ))
    have hd : HasFDerivAt (fun u : ℝ => (u, (0 : ℂ))) (ContinuousLinearMap.inl ℝ ℝ ℂ) s :=
      (ContinuousLinearMap.inl ℝ ℝ ℂ).hasFDerivAt
    rw [curveVelocity, show (fun u : ℝ => stereoProd 1 (u, (0 : ℂ))) =
      stereoProd 1 ∘ fun u => (u, 0) from rfl, mfderiv_comp s
        (hl.mdifferentiableAt (by simp)) hd.hasMFDerivAt.mdifferentiableAt,
      hd.hasMFDerivAt.mfderiv]
    show mfderiv _ _ _ _ ((1 : ℝ), (0 : ℂ)) ≠ 0
    intro h0
    have h1 := (bijective_differential hl (by simp)).1 (h0.trans (map_zero _).symm)
    exact one_ne_zero (congrArg Prod.fst h1)
  have hWo : IsOpen W := isOpen_iff_mem_nhds.2 fun _ ⟨v, hv, he⟩ => by
    obtain ⟨P, hP, hPe⟩ := isLocalDiffeomorphAt_shellProj (hS0 v hv)
    have hSo : IsOpen S := (isOpen_lt continuous_const continuous_norm).inter
      (isOpen_lt continuous_norm continuous_const)
    rw [← he, hPe hP]
    show W ∈ 𝓝 (P.toOpenPartialHomeomorph v)
    rw [← P.toOpenPartialHomeomorph.map_nhds_eq hP]
    exact (Filter.map_congr (eventually_of_mem (P.open_source.mem_nhds hP) hPe)).ge
      (image_mem_map (hSo.mem_nhds hv))
  refine exists_isIsotopicToIdIn_loop_class X hZc
    (k := fun i s => shellProj (L.curve i s))
    (fun i s => (isLocalDiffeomorphAt_shellProj
      (norm_pos_iff.1 (by linarith [(hcurve i s).1]))).contMDiffAt.comp s
        (L.toLink.smooth i).contMDiff.contMDiffAt)
    (by rintro _ ⟨v, hv, rfl⟩
        obtain ⟨i, s, rfl⟩ := mem_iUnion.1 hv
        exact mem_iUnion.2 ⟨i, s, rfl⟩)
    h'.exterior_localDiffeomorph h'.exterior_injOn hWo
    ((isPreconnected_shell 3 _ (by norm_num)).image _ fun v hv =>
      (isLocalDiffeomorphAt_shellProj (hS0 v hv)).contMDiffAt.continuousAt.continuousWithinAt)
    (fun q => .inl (hcoup q)) hc stereoProd_periodic (fun a b hab => ?_) hreg hout ?_
    hφd hφi (range_subset_iff.2 fun z => (hφWZ z).1) haxφ (μ := μ') (fun w => ?_) hμ'S
  · rw [stereoProd_eq, stereoProd_eq] at hab
    obtain ⟨k, hk⟩ := Circle.exp_eq_exp.1 (congrArg Prod.fst hab)
    refine ⟨-k, mul_left_cancel₀ Real.two_pi_pos.ne' ?_⟩
    push_cast
    linarith
  · refine ⟨3 / 4, _, ⟨?_, ?_⟩, (stereoProd_eq_shellProj _).symm⟩ <;>
      simp [norm_smul, EuclideanSpace.norm_eq, Fin.sum_univ_three,
        show 2 * π * (3 / 4 - 4⁻¹) = π by ring]
    · linarith [Real.add_one_le_exp π, Real.pi_gt_three]
    · exact Real.exp_lt_exp.2 (by linarith [Real.pi_pos])
  · obtain ⟨s, rfl⟩ := hexp w
    show e (μ₀ _ : Y.manifold.carrier) = _
    rw [hφE, hμ₀]
    rfl

end Canon.ColouredTriple

end
