import Canon.Other.Proofs.Lemmas.Manifold.Surgery.DilationGluing
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.GluingFramedSurgery
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.GraphPullback
import Canon.Other.Proofs.Lemmas.QuantumInvariant.CGP.SphereSum.SumGluing
import Mathlib.Analysis.Real.Pi.Bounds

/-!
# A self-sum as surgery in the product of circle and sphere

When the triple that is cut is surgery on a link that sees the first capped ball in the standard
chart and the second in the chart of the pole scaled by `exp (2π)`, the link lies in the shell
between the balls and the two collars differ by that dilation. So the self-sum is surgery on the
link in the quotient of space less the origin by the dilation.

## Main definitions

* `Canon.periodTurnChart`: the chart of the second ball.

## Main results

* `Canon.ColouredTriple.IsSelfSum.exists_isDilationGluing`
-/

noncomputable section

open Set Function Metric Filter
open scoped Real Manifold ContDiff Topology
open Real (exp two_pi_pos)

namespace Canon

private abbrev E3 := EuclideanSpace ℝ (Fin 3)

/-! ### The chart of the second ball -/

/-- The chart about the pole that is the change of chart in the collar scaled by `exp (2π)`. -/
def periodTurnChart (w : EuclideanSpace ℝ (Fin 3)) : SphereThree :=
  turnChart ((Real.exp (2 * π))⁻¹ • w)

/-- The dilation by the inverse of the period. -/
private def periodScale : E3 ≃L[ℝ] E3 :=
  ContinuousLinearEquiv.smulLeft (R₁ := ℝ) (M₁ := E3)
    (Units.mk0 (Real.exp (2 * π))⁻¹ (inv_ne_zero (Real.exp_pos _).ne'))

lemma periodTurnChart_eq {w : EuclideanSpace ℝ (Fin 3)} (hw : w ≠ 0) :
    periodTurnChart w = toSphereThree (Real.exp (2 * π) • sphereTurn w) := by
  have hΛ := Real.exp_pos (2 * π)
  rw [periodTurnChart, turnChart_eq (smul_ne_zero (inv_ne_zero hΛ.ne') hw), sphereTurn,
    sphereTurn, norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hΛ.le), map_smul, smul_smul,
    smul_smul]
  congr 2
  field_simp

theorem periodTurnChart_injective : Injective periodTurnChart :=
  turnChart_injective.comp periodScale.injective

theorem isLocalDiffeomorph_periodTurnChart :
    IsLocalDiffeomorph (𝓡 3) (𝓡 3) ∞ periodTurnChart := fun w =>
  (periodScale.toDiffeomorph.isLocalDiffeomorph w).comp
    (hg := isLocalDiffeomorph_turnChart (periodScale w))

theorem isOrientationPreserving_periodTurnChart :
    IsOrientationPreserving (standardOrientation 3) (ManifoldOrientation.sphere 3)
      periodTurnChart := by
  intro w
  have hm : IsLocalDiffeomorphAt (𝓡 3) (𝓡 3) ∞ periodScale w :=
    periodScale.toDiffeomorph.isLocalDiffeomorph w
  refine PreservesOrientationAt.comp (o' := standardOrientation 3) (g := turnChart)
    (f := periodScale) (isOrientationPreserving_turnChart _) ?_
    ((isLocalDiffeomorph_turnChart _).mdifferentiableAt (by simp)) (hm.mdifferentiableAt (by simp))
  show PreservesOrientation _ _ _
  rw [differential, mfderiv_eq_fderiv,
    show fderiv ℝ periodScale w = _ from periodScale.fderiv]
  refine (preservesOrientation_self_iff_det_pos _ _).2 ?_
  rw [show ((periodScale : E3 →L[ℝ] E3) : E3 →ₗ[ℝ] E3) =
    (Real.exp (2 * π))⁻¹ • LinearMap.id from LinearMap.ext fun _ => rfl]
  simp [LinearMap.det_smul, Real.exp_pos]

lemma seven_lt_exp_two_pi : 7 < Real.exp (2 * π) := by
  linarith [Real.add_one_le_exp (2 * π), Real.pi_gt_three]

namespace ColouredTriple

open CircleSurgery

variable {r : ℕ} [r.AtLeastTwo] {X Y : ColouredTriple r} {φ₁ φ₂ : E3 → Y.manifold.carrier}
  {e : Y.manifold.carrier → X.manifold.carrier}
  {t : List (TangleEnd (UnrolledWeightModule r))} {x : Fin t.length → ℝ} {L : SpatialFramedLink}
  {τ : Fin L.numComponents → ℝ × ℂ → E3} {ψ : SphereThree → Y.manifold.carrier}
  {σ : Fin L.numComponents → ℝ × ℂ → Y.manifold.carrier}

/-- The link stays off the two balls: it lies in the shell between the radii `4` and
`exp (2π)`. -/
theorem norm_curve_mem
    (hk₁ : ∀ w ∈ closedBall (0 : E3) 4, toSphereThree w ∉ L.toLink.sphereImage)
    (hk₂ : ∀ w ∈ closedBall (0 : E3) 4, periodTurnChart w ∉ L.toLink.sphereImage)
    (i : Fin L.numComponents) (s : ℝ) :
    4 < ‖L.curve i s‖ ∧ ‖L.curve i s‖ < Real.exp (2 * π) := by
  have hmem : L.curve i s ∈ L.toLink.image := mem_iUnion.2 ⟨i, s, rfl⟩
  have h4 : 4 < ‖L.curve i s‖ := not_le.1 fun hle =>
    hk₁ _ (mem_closedBall_zero_iff.2 hle) (mem_image_of_mem _ hmem)
  refine ⟨h4, not_le.1 fun hle => ?_⟩
  set v := L.curve i s
  have hv : 0 < ‖v‖ := by linarith
  have hn : ‖sphereTurn ((Real.exp (2 * π))⁻¹ • v)‖ = 4 * Real.exp (2 * π) / ‖v‖ := by
    rw [norm_sphereTurn, norm_smul, Real.norm_of_nonneg (inv_nonneg.2 (Real.exp_pos _).le)]
    field_simp
  set w := sphereTurn ((Real.exp (2 * π))⁻¹ • v)
  have hw : w ∈ closedBall (0 : E3) 4 := by
    rw [mem_closedBall_zero_iff, hn, div_le_iff₀ hv]
    linarith
  have hw0 : w ≠ 0 := norm_pos_iff.1 (by rw [hn]; positivity)
  refine hk₂ w hw ?_
  rw [periodTurnChart_eq hw0, sphereTurn_sphereTurn, smul_smul,
    mul_inv_cancel₀ (Real.exp_pos _).ne', one_smul]
  exact mem_image_of_mem _ hmem

/-- **The descent.** If the triple that is cut is surgery on a link that sees its capped balls in
the standard chart and the scaled chart of the pole, the self-sum is surgery on the link in the
product of circle and sphere, by the gluing followed by the map of the exterior. -/
theorem IsSelfSum.exists_isDilationGluing (h : X.IsSelfSum Y φ₁ φ₂ e t x)
    (hg : L.toLink.IsSurgeryGluing Y.manifold.orientation τ ψ σ)
    (hτ : L.toLink.HasTubeFramings τ L.framingNumber)
    (hk₁ : ∀ w ∈ closedBall (0 : E3) 4,
      toSphereThree w ∉ L.toLink.sphereImage ∧ ψ (toSphereThree w) = φ₁ w)
    (hk₂ : ∀ w ∈ closedBall (0 : E3) 4,
      periodTurnChart w ∉ L.toLink.sphereImage ∧ ψ (periodTurnChart w) = φ₂ w) :
    ∃ (τ' : Fin L.numComponents → ℝ × ℂ → E3)
      (σ' : Fin L.numComponents → ℝ × ℂ → X.manifold.carrier)
      (E : CircleTimesSphere → X.manifold.carrier),
      L.toLink.HasTubeFramings τ' L.framingNumber ∧
      IsDilationGluing X.manifold.orientation L.toLink τ' E σ' ∧
      (∀ i s, σ' i (s, 0) = e (σ i (s, 0)) ∧
        σ i (s, 0) ∉ φ₁ '' closedBall 0 1 ∪ φ₂ '' closedBall 0 1) ∧
      ∀ v : E3, 1 < ‖v‖ → ‖v‖ < 4 * Real.exp (2 * π) → v ∉ L.toLink.image →
        ψ (toSphereThree v) ∉ φ₁ '' closedBall 0 1 ∪ φ₂ '' closedBall 0 1 ∧
          E (shellProj v) = e (ψ (toSphereThree v)) := by
  set Λ := Real.exp (2 * π) with hΛdef
  have hΛ : 7 < Λ := seven_lt_exp_two_pi
  have hΛ0 : 0 < Λ := by linarith
  set B := φ₁ '' closedBall 0 1 ∪ φ₂ '' closedBall 0 1
  set F := ψ ∘ toSphereThree
  set T : Set E3 := {v | 1 < ‖v‖ ∧ ‖v‖ < 4 * Λ}
  have hcurve := norm_curve_mem (L := L) (fun w hw => (hk₁ w hw).1) fun w hw => (hk₂ w hw).1
  have himg : ∀ l ∈ L.toLink.image, 4 < ‖l‖ ∧ ‖l‖ < Λ := fun l hl => by
    obtain ⟨i, s, rfl⟩ := mem_iUnion.1 hl
    exact hcurve i s
  have hnot : ∀ {v : E3}, v ∉ L.toLink.image → toSphereThree v ∉ L.toLink.sphereImage :=
    fun hv hm => hv (toSphereThree_injective.mem_set_image.1 hm)
  -- the two balls
  have h14 : closedBall (0 : E3) 1 ⊆ closedBall 0 4 := closedBall_subset_closedBall (by norm_num)
  have hnotB : ∀ v ∈ T, v ∉ L.toLink.image → F v ∉ B := fun v hv hvL hm => by
    rcases hm with ⟨w, hw, e'⟩ | ⟨w, hw, e'⟩
    · rw [← (hk₁ w (h14 hw)).2] at e'
      rw [← toSphereThree_injective
        (hg.exterior_injective (hk₁ w (h14 hw)).1 (hnot hvL) e')] at hv
      linarith [mem_closedBall_zero_iff.1 hw, hv.1]
    · rw [← (hk₂ w (h14 hw)).2] at e'
      have hq := hg.exterior_injective (hk₂ w (h14 hw)).1 (hnot hvL) e'
      rcases eq_or_ne w 0 with rfl | hw0
      · rw [periodTurnChart, smul_zero, turnChart_zero] at hq
        exact toSphereThree_ne_northPole v hq.symm
      · rw [periodTurnChart_eq hw0] at hq
        have hn := congrArg norm (toSphereThree_injective hq)
        rw [norm_smul, Real.norm_of_nonneg hΛ0.le, norm_sphereTurn] at hn
        have hwp : 0 < ‖w‖ := norm_pos_iff.2 hw0
        have h1 := hv.2
        rw [← hn, mul_div_assoc', div_lt_iff₀ hwp] at h1
        nlinarith [mem_closedBall_zero_iff.1 hw]
  -- points of the two collars
  have hcollar : ∀ u ∈ collarShell, (u ∈ T ∧ u ∉ L.toLink.image ∧ F u = φ₁ u) ∧
      Λ • u ∈ T ∧ Λ • u ∉ L.toLink.image ∧ F (Λ • u) = φ₂ (sphereTurn u) := by
    intro u hu
    have hu4 : u ∈ closedBall (0 : E3) 4 := mem_closedBall_zero_iff.2 hu.2.le
    refine ⟨⟨⟨hu.1, by nlinarith [hu.2]⟩, fun hm => by linarith [(himg u hm).1, hu.2],
      (hk₁ u hu4).2⟩, ⟨?_, ?_⟩, fun hm => ?_, ?_⟩
    · rw [norm_smul, Real.norm_of_nonneg hΛ0.le]; nlinarith [hu.1]
    · rw [norm_smul, Real.norm_of_nonneg hΛ0.le]; nlinarith [hu.2]
    · have := (himg _ hm).2
      rw [norm_smul, Real.norm_of_nonneg hΛ0.le] at this
      nlinarith [hu.1]
    · have hst := sphereTurn_mem_collarShell hu
      have h := (hk₂ _ (mem_closedBall_zero_iff.2 hst.2.le)).2
      rwa [periodTurnChart_eq (norm_pos_iff.1 (zero_lt_one.trans hst.1)),
        sphereTurn_sphereTurn] at h
  -- the map
  choose rep hrep hπrep using surjective_shellProj
  set E : CircleTimesSphere → X.manifold.carrier := fun p => e (F (rep p))
  have hne : ∀ {v : E3}, v ∈ T → v ≠ 0 := fun {v} hv =>
    norm_pos_iff.1 (zero_lt_one.trans hv.1)
  have hrepT : ∀ p, rep p ∈ T := fun p =>
    ⟨by linarith [(hrep p).1], by linarith [(hrep p).2]⟩
  have hshift : ∀ v ∈ T, ∀ w ∈ T, shellProj v = shellProj w →
      w = v ∨ w = Λ • v ∨ v = Λ • w := by
    intro v hv w hw hvw
    obtain ⟨k, rfl⟩ := (shellProj_eq_iff (hne hv) (hne hw)).1 hvw
    have hk : exp (((k : ℤ) : ℝ) * (2 * π)) = Λ ^ k := by
      rw [hΛdef, ← Real.rpow_intCast, ← Real.exp_mul, mul_comm]
    rw [hk] at hw ⊢
    have hwn : ‖Λ ^ k • v‖ = Λ ^ k * ‖v‖ := by
      rw [norm_smul, Real.norm_of_nonneg (zpow_pos hΛ0 k).le]
    obtain ⟨hw1, hw2⟩ := hw
    rw [hwn] at hw1 hw2
    have hk1 : k < 2 := by
      by_contra hk2
      have := zpow_le_zpow_right₀ (by linarith : 1 ≤ Λ) (not_lt.1 hk2)
      rw [show Λ ^ (2 : ℤ) = Λ * Λ by rw [zpow_two]] at this
      nlinarith [mul_le_mul this hv.1.le zero_le_one (zpow_pos hΛ0 k).le]
    have hk2 : -2 < k := by
      by_contra hk2
      have := zpow_le_zpow_right₀ (by linarith : 1 ≤ Λ) (not_lt.1 hk2)
      rw [show Λ ^ (-2 : ℤ) = (Λ * Λ)⁻¹ by rw [zpow_neg, zpow_two]] at this
      have h3 := mul_le_mul this hv.2.le (norm_nonneg v) (inv_nonneg.2 (mul_nonneg hΛ0.le hΛ0.le))
      have h4 : (Λ * Λ)⁻¹ * (4 * Λ) ≤ 1 := by
        rw [inv_mul_le_one₀ (by positivity)]
        nlinarith
      linarith
    obtain rfl | rfl | rfl : k = -1 ∨ k = 0 ∨ k = 1 := by omega
    · exact .inr (.inr (by simp [smul_smul, hΛ0.ne']))
    · exact .inl (by simp)
    · exact .inr (.inl (by simp))
  have hkey : ∀ u, u ∈ T → Λ • u ∈ T → e (F (Λ • u)) = e (F u) := fun u hu hu' => by
    have hc : u ∈ collarShell := ⟨hu.1, by
      have := hu'.2
      rw [norm_smul, Real.norm_of_nonneg hΛ0.le] at this
      nlinarith⟩
    obtain ⟨⟨-, -, h1⟩, -, -, h2⟩ := hcollar u hc
    rw [h1, h2]
    exact (h.turn u hc).symm
  have hEeq : ∀ v ∈ T, E (shellProj v) = e (F v) := fun v hv => by
    rcases hshift v hv _ (hrepT _) (hπrep (shellProj v)).symm with e' | e' | e'
    · exact congrArg (e ∘ F) e'
    · show e (F _) = _
      rw [e']
      exact hkey v hv (e' ▸ hrepT _)
    · conv_rhs => rw [e']
      exact (hkey _ (hrepT _) (e' ▸ hv)).symm
  have hZ : ∀ v ∈ T, (shellProj v ∈ shellProj '' L.toLink.image ↔ v ∈ L.toLink.image) := by
    refine fun v hv => ⟨fun ⟨l, hl, hπ⟩ => ?_, mem_image_of_mem _⟩
    obtain ⟨hl4, hlΛ⟩ := himg l hl
    rcases hshift v hv l ⟨by linarith, by nlinarith⟩ hπ.symm with rfl | rfl | rfl
    · exact hl
    · rw [norm_smul, Real.norm_of_nonneg hΛ0.le] at hlΛ
      nlinarith [hv.1]
    · have := hv.2
      rw [norm_smul, Real.norm_of_nonneg hΛ0.le] at this
      nlinarith
  have hrepL : ∀ {p}, p ∉ shellProj '' L.toLink.image → rep p ∉ L.toLink.image := fun hp hm =>
    hp ⟨_, hm, hπrep _⟩
  have hlocal : ∀ {p}, p ∉ shellProj '' L.toLink.image →
      IsLocalDiffeomorphAt (𝓡 3) (𝓡 3) ∞ E p ∧
        PreservesOrientationAt flatOrientation X.manifold.orientation E p := fun {p} hp => by
    set v := rep p
    have hvT := hrepT p
    have hvL := hrepL hp
    have hπ := isLocalDiffeomorphAt_shellProj (hne hvT)
    have hF := hg.isLocalDiffeomorphAt_comp_toSphereThree hvL
    have he := h.exterior.isLocalDiffeomorphAt _ (hnotB v hvT hvL)
    have hev : E ∘ shellProj =ᶠ[𝓝 v] e ∘ F := eventually_of_mem
      (((isOpen_lt continuous_const continuous_norm).inter
        (isOpen_lt continuous_norm continuous_const)).mem_nhds hvT) hEeq
    have h1 : IsLocalDiffeomorphAt (𝓡 3) (𝓡 3) ∞ (E ∘ shellProj) v :=
      (hF.comp (hg := he)).congr_of_eventuallyEq hev
    have hEp : IsLocalDiffeomorphAt (𝓡 3) (𝓡 3) ∞ E (shellProj v) :=
      IsLocalDiffeomorphAt.of_comp_right hπ h1
    have hsph := L.toLink.isCompact_image.image continuous_toSphereThree
    have hFo : PreservesOrientationAt (standardOrientation 3) Y.manifold.orientation F v :=
      (hg.preservesOrientationAt_exterior (hnot hvL) hsph.isClosed).comp
        (preservesOrientationAt_toSphereThree v)
        ((hg.exterior_localDiffeomorph _ (hnot hvL)).mdifferentiableAt (by simp))
        (contMDiff_toSphereThree.mdifferentiableAt (by simp))
    have h2 : PreservesOrientationAt (standardOrientation 3) X.manifold.orientation
        (E ∘ shellProj) v :=
      PreservesOrientationAt.congr ((h.exterior.positive _ (hnotB v hvT hvL)).comp hFo
        (he.mdifferentiableAt (by simp)) (hF.mdifferentiableAt (by simp))) hev
    have h3 := (preservesOrientationAt_shellProj (hne hvT)).of_comp_right h2
      (hEp.mdifferentiableAt (by simp)) (hπ.mdifferentiableAt (by simp))
    exact hπrep p ▸ ⟨hEp, h3⟩
  -- the cores
  have hσF : ∀ i s, ∀ v ∈ T, v ∉ L.toLink.image → σ i (s, 0) ≠ F v := fun i s v _ hv he =>
    hg.core_notMem i s ⟨_, hnot hv, he.symm⟩
  have hσB : ∀ i s, σ i (s, 0) ∉ B := fun i s hm => by
    rcases hm with ⟨w, hw, e'⟩ | ⟨w, hw, e'⟩
    · exact hg.core_notMem i s ⟨_, (hk₁ w (h14 hw)).1, (hk₁ w (h14 hw)).2.trans e'⟩
    · exact hg.core_notMem i s ⟨_, (hk₂ w (h14 hw)).1, (hk₂ w (h14 hw)).2.trans e'⟩
  have hσc : ∀ i s, ∀ u ∈ collarShell,
      σ i (s, 0) ≠ φ₁ u ∧ σ i (s, 0) ≠ φ₂ (sphereTurn u) := fun i s u hu => by
    obtain ⟨⟨h1, h1', h1''⟩, h2, h2', h2''⟩ := hcollar u hu
    exact ⟨h1'' ▸ hσF i s u h1 h1', h2'' ▸ hσF i s _ h2 h2'⟩
  have hσe : ∀ i s, ∀ p ∉ B, e (σ i (s, 0)) = e p → σ i (s, 0) = p := fun i s p hp he => by
    rcases h.eq_iff _ (hσB i s) p hp he with e' | ⟨u, hu, ⟨e', -⟩ | ⟨-, e'⟩⟩
    · exact e'
    · exact ((hσc i s u hu).1 e').elim
    · exact ((hσc i s u hu).2 e').elim
  -- thin tubes
  obtain ⟨τ', σ', hτ', hg', hoff, hcore⟩ := hg.exists_shrink_off hτ
    (C := {v : E3 | ‖v‖ ≤ 4} ∪ {v : E3 | Λ ≤ ‖v‖})
    ((isClosed_le continuous_norm continuous_const).union
      (isClosed_le continuous_const continuous_norm))
    fun i s hm => hm.elim (fun h' => by linarith [(hcurve i s).1, show ‖L.curve i s‖ ≤ 4 from h'])
      fun h' => by linarith [(hcurve i s).2, show Λ ≤ ‖L.curve i s‖ from h']
  have hin : ∀ i p, τ' i p ∈ T ∧ τ' i p ∈ periodShell := fun i p => by
    have h4 : 4 < ‖τ' i p‖ := not_le.1 fun h' => hoff i p (.inl h')
    have h5 : ‖τ' i p‖ < Λ := not_le.1 fun h' => hoff i p (.inr h')
    exact ⟨⟨by linarith, by linarith⟩, by linarith, by rw [← hΛdef]; linarith⟩
  have htube : ∀ i (u : ℝ) (w : ℂ), w ≠ 0 → τ' i (u, w) ∉ L.toLink.image := fun i u w hw hm => by
    obtain ⟨j, s, hs⟩ := mem_iUnion.1 hm
    rw [← hg'.tubes.core j s] at hs
    exact hw (hg'.tubes.eq_imp _ _ _ _ hs).2.1.symm
  have hsolid : ∀ i p, σ' i p ∉ B := fun i p => by
    obtain ⟨s, z⟩ := p
    rcases eq_or_ne z 0 with rfl | hz
    · rw [hcore]; exact hσB i s
    · obtain ⟨u, hu⟩ : ∃ u : ℝ, z = (‖z‖ : ℝ) * unitPoint u := by
        refine ⟨Complex.arg z / (2 * π), ?_⟩
        rw [unitPoint, mul_div_cancel₀ _ two_pi_pos.ne', Circle.coe_exp]
        exact (Complex.norm_mul_exp_arg_mul_I z).symm
      rw [hu, hg'.gluing i s u _ (norm_pos_iff.2 hz)]
      exact hnotB _ (hin i _).1 (htube i _ _ (mul_ne_zero
        (Complex.ofReal_ne_zero.2 (norm_ne_zero_iff.2 hz)) (Circle.coe_ne_zero _)))
  refine ⟨τ', fun i => e ∘ σ' i, E, hτ', ?_, fun i s =>
    ⟨congrArg e (hcore i s), hσB i s⟩, fun v h1 h2 hvL =>
    ⟨hnotB v ⟨h1, h2⟩ hvL, hEeq v ⟨h1, h2⟩⟩⟩
  refine
    { tubes := hg'.tubes
      tube_mem := fun i p => (hin i p).2
      exterior_localDiffeomorph := fun p hp => (hlocal hp).1
      exterior_injOn := fun p hp q hq hpq => ?_
      exterior_oriented := fun p hp => (hlocal hp).2
      solid_localDiffeomorph := fun i p => (hg'.solid_localDiffeomorph i p).comp
        (hg := h.exterior.isLocalDiffeomorphAt _ (hsolid i p))
      solid_periodic := fun i s z => congrArg e (hg'.solid_periodic i s z)
      gluing := fun i s u a ha => ?_
      core_eq_imp := fun i j s s' hs => ?_
      core_notMem := fun i s hm => ?_
      cover := fun y => ?_ }
  · have hvp := hrepL hp
    have hvq := hrepL hq
    have hFinj : ∀ {a b : E3}, a ∉ L.toLink.image → b ∉ L.toLink.image → F a = F b → a = b :=
      fun ha hb he => toSphereThree_injective (hg.exterior_injective (hnot ha) (hnot hb) he)
    rcases h.eq_iff _ (hnotB _ (hrepT p) hvp) _ (hnotB _ (hrepT q) hvq) hpq with
      e' | ⟨u, hu, ⟨e1, e2⟩ | ⟨e1, e2⟩⟩
    · rw [← hπrep p, hFinj hvp hvq e', hπrep]
    · obtain ⟨⟨-, hu', h1⟩, -, hu'', h2⟩ := hcollar u hu
      rw [← hπrep p, hFinj hvp hu' (e1.trans h1.symm), ← hπrep q,
        hFinj hvq hu'' (e2.trans h2.symm)]
      exact (shellProj_exp_smul u).symm
    · obtain ⟨⟨-, hu', h1⟩, -, hu'', h2⟩ := hcollar u hu
      rw [← hπrep q, hFinj hvq hu' (e1.trans h1.symm), ← hπrep p,
        hFinj hvp hu'' (e2.trans h2.symm)]
      exact shellProj_exp_smul u
  · show e (σ' i _) = _
    rw [hg'.gluing i s u a ha]
    exact (hEeq _ (hin i _).1).symm
  · simp only [comp_apply, hcore] at hs
    exact hg.core_eq_imp i j s s' (hσe i s _ (hσB j s') hs)
  · obtain ⟨p, hp, e'⟩ := hm
    rw [comp_apply, hcore] at e'
    exact hσF i s _ (hrepT p) (hrepL hp) (hσe i s _ (hnotB _ (hrepT p) (hrepL hp)) e'.symm)
  · obtain ⟨p, hpB, rfl⟩ := h.surjective.ge (mem_univ y)
    rcases hg.cover p with ⟨q, hq, rfl⟩ | ⟨i, s, rfl⟩
    · have hqN : q ≠ SphereThree.northPole := fun e' => hpB <| .inr
        ⟨0, mem_closedBall_self zero_le_one, by
          rw [← (hk₂ 0 (mem_closedBall_self (by norm_num))).2, e', periodTurnChart, smul_zero,
            turnChart_zero]⟩
      set v := ofSphereThree q
      have hv : toSphereThree v = q := toSphereThree_ofSphereThree hqN
      have h1 : 1 < ‖v‖ := not_le.1 fun hle => hpB <| .inl
        ⟨v, mem_closedBall_zero_iff.2 hle,
          by rw [← (hk₁ v (h14 (mem_closedBall_zero_iff.2 hle))).2, hv]⟩
      have h2 : ‖v‖ < 4 * Λ := not_le.1 fun hle => by
        have hn : ‖sphereTurn (Λ⁻¹ • v)‖ = 4 * Λ / ‖v‖ := by
          rw [norm_sphereTurn, norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hΛ0.le)]
          field_simp
        have hw : sphereTurn (Λ⁻¹ • v) ∈ closedBall (0 : E3) 1 := by
          rwa [mem_closedBall_zero_iff, hn, div_le_one (zero_lt_one.trans h1)]
        refine hpB (.inr ⟨_, hw, ?_⟩)
        rw [← (hk₂ _ (h14 hw)).2, periodTurnChart_eq (norm_pos_iff.1 (by rw [hn]; positivity)),
          sphereTurn_sphereTurn, smul_smul, ← hΛdef, mul_inv_cancel₀ hΛ0.ne', one_smul, hv]
      have hvL : v ∉ L.toLink.image := fun hm => hq ⟨v, hm, hv⟩
      refine .inl ⟨shellProj v, fun hm => hvL ((hZ v ⟨h1, h2⟩).1 hm), ?_⟩
      rw [hEeq v ⟨h1, h2⟩]
      exact congrArg (e ∘ ψ) hv
    · exact .inr ⟨i, s, congrArg e (hcore i s)⟩

end ColouredTriple

end Canon

end
