/-
The surgered double of a handle space read in the cylinder of the glued surface.
-/
import Canon.Lemmas.Manifold.LocalDiffeomorphMapNhds
import Canon.TensorCat.ExtendedModularFunctor.Proofs.Handle.Span.DoublePoint
import Canon.TensorCat.ExtendedModularFunctor.Proofs.Handle.Span.SurgeryFacts

/-!
# The space after surgery along the loop

Surgery along the loop replaces the loop by the circle of the directions at it.  The fold of the
space of the two halves sends these directions to the seam at height `0`, so it continues to a
continuous bijection of the surgered space onto the cylinder over the glued surface.

## Main results

* `BordismPresentation.ModularFunctor.exists_loopTube_eq`: the tube in polar coordinates.
* `BordismPresentation.ModularFunctor.IsHandleMap.exists_exchanged`: the bijection.
-/

open scoped Manifold ContDiff Topology
open BordismB BordismB.ParametrizedSurface Metric Set Filter Function Manifold

noncomputable section

namespace BordismPresentation.ModularFunctor

variable {S T : ParametrizedSurface} {a b : S.index} {G : Gluing S a b T} {X : SmoothModel S}
  {Y : SmoothModel T} {B : BordismB X.surface Y.surface} {Z W : BordismB Y.surface Y.surface}
  {j₁ : (BordismB.reverse B).carrier → Z.carrier} {j₂ : B.carrier → Z.carrier}
  {q : X.surface.carrier × ℝ → B.carrier} {τ : Circle × ℂ → Z.carrier}
  {σ : Fin 1 → Circle × ℂ → W.carrier} {ψ : Z.carrier → W.carrier}

/-- The squeeze of the plane into the disc of radius `r` goes along the rays. -/
theorem univBall_zero_apply {r : ℝ} (hr : 0 < r) (x : ℂ) :
    OpenPartialHomeomorph.univBall (0 : ℂ) r x = (r * (√(1 + ‖x‖ ^ 2))⁻¹) • x := by
  rw [OpenPartialHomeomorph.univBall, dif_pos hr]
  simp [OpenPartialHomeomorph.trans', OpenPartialHomeomorph.unitBallBall,
    OpenPartialHomeomorph.univUnitBall_apply, mul_assoc]

/-- **The tube of the loop in polar coordinates**: a point of the plane goes to a positive
multiple of its image by a map `L` which keeps norms and rays. -/
theorem exists_loopTube_eq
    (hτ : τ = loopTube X a b q j₁ j₂ ∨ τ = loopTube X a b q j₁ j₂ ∘ Canon.discConj) :
    ∃ (L : ℂ → ℂ) (g : ℂ → ℝ), Continuous L ∧ Bijective L ∧ (∀ x, ‖L x‖ = ‖x‖) ∧
      (∀ (r : ℝ) x, L (r • x) = r • L x) ∧ Continuous g ∧ (∀ x, 0 < g x) ∧
      ∀ p : Circle × ℂ, τ p =
        loopLine X a b q j₁ j₂ (g p.2 • L p.2, 4 * ((p.1 : ℂ).arg / (2 * Real.pi))) := by
  set g : ℂ → ℝ := fun x => 1 / 8 * (√(1 + ‖x‖ ^ 2))⁻¹ with hgdef
  have hgc : Continuous g := continuous_const.mul
    ((continuous_const.add (continuous_norm.pow 2)).sqrt.inv₀ fun x =>
      Real.sqrt_ne_zero'.2 (add_pos_of_pos_of_nonneg one_pos (sq_nonneg _)))
  have hg0 : ∀ x, 0 < g x := fun x =>
    mul_pos (by norm_num) (inv_pos.2 (Real.sqrt_pos.2 (by positivity)))
  have hbij : Bijective fun x : ℂ => -Complex.I * x :=
    mulLeft_bijective₀ _ (neg_ne_zero.2 Complex.I_ne_zero)
  have key : ∀ (c : Circle) (x : ℂ), loopTube X a b q j₁ j₂ (c, x) = loopLine X a b q j₁ j₂
      (g x • (-Complex.I * x), 4 * ((c : ℂ).arg / (2 * Real.pi))) := fun c x => by
    refine congrArg (fun z => loopLine X a b q j₁ j₂
      (z, 4 * ((c : ℂ).arg / (2 * Real.pi)))) ?_
    rw [univBall_zero_apply (by norm_num), mul_smul_comm]
  rcases hτ with rfl | rfl
  · exact ⟨fun x => -Complex.I * x, g, continuous_const.mul continuous_id, hbij,
      fun x => by simp, fun r x => mul_smul_comm _ _ _, hgc, hg0, fun p => key p.1 p.2⟩
  · refine ⟨fun x => -Complex.I * (starRingEnd ℂ) x, g,
      continuous_const.mul Complex.continuous_conj, hbij.comp (Involutive.bijective
        (Complex.conj_conj)), fun x => by simp, fun r x => ?_, hgc, hg0, fun p => ?_⟩
    · simp [Complex.real_smul]; ring
    · have e : g ((starRingEnd ℂ) p.2) = g p.2 := by simp [hgdef]
      exact (key p.1 ((starRingEnd ℂ) p.2)).trans (by rw [e])

variable (hg : IsGluing (BordismB.reverse B) B Z j₁ j₂) (hq : IsHandleMap G X Y B q (1 / 4))
  (hτ : τ = loopTube X a b q j₁ j₂ ∨ τ = loopTube X a b q j₁ j₂ ∘ Canon.discConj)
  (h : IsTubeSurgery Z W τ σ ψ)

include hτ in
/-- Turning the tube over keeps the core. -/
theorem coreCircle_eq_of_eq : Canon.coreCircle τ = Canon.coreCircle (loopTube X a b q j₁ j₂) := by
  rcases hτ with rfl | rfl
  · rfl
  · exact congrArg range (funext fun z => congrArg (fun w => loopTube X a b q j₁ j₂ (z, w))
      (map_zero Complex.conjCLE))

include hg hq hτ in
/-- Only the centres go to the core. -/
theorem IsHandleMap.tube_notMem_core (c : Circle) {x : ℂ} (hx : x ≠ 0) :
    τ (c, x) ∉ Canon.coreCircle τ := by
  have hinj : Injective τ := by
    rcases hτ with rfl | rfl
    exacts [hq.injective_loopTube hg,
      (hq.injective_loopTube hg).comp Canon.discConj.injective]
  rintro ⟨c', e⟩
  exact hx (congrArg Prod.snd (hinj e)).symm

include hg hq hτ h

/-- **The surgered space is the cylinder over the glued surface.** -/
theorem IsHandleMap.exists_exchanged {D : S.index → ℂ → S.surface.carrier}
    (hD : ∀ i, Topology.IsOpenEmbedding (D i))
    (hDe : ∀ i, EqOn (D i) (S.disc i) (closedBall 0 1))
    (hDd : Pairwise fun i j => Disjoint (range (D i)) (range (D j))) :
    ∃ F : W.carrier → T.surface.carrier × ℝ, Continuous F ∧ Injective F ∧
      (∀ w, |(F w).2| ≤ 1) ∧ (∀ y (H : ℝ), |H| ≤ 1 → (y, H) ∈ range F) ∧
      ∀ u ∈ offAxes S a b, F (ψ (doublePoint X q j₁ j₂ u)) = pushed G D u := by
  classical
  obtain ⟨L, g, hL, hLb, hLn, hLs, hgc, hg0, htube⟩ := exists_loopTube_eq hτ
  have hcore := coreCircle_eq_of_eq hτ
  have hclosed : IsClosed (Canon.coreCircle (loopTube X a b q j₁ j₂)) :=
    (isCompact_range ((hq.isLocalDiffeomorph_loopTube hg).contMDiff.continuous.comp
      (continuous_id.prodMk continuous_const))).isClosed
  have hψimg := h.image_compl
  have hψinj := h.injOn
  rw [hcore] at hψimg hψinj
  have hσe := h.isOpenEmbedding_newTube
  have hdir : ∀ z : Circle, L z ∈ sphere (0 : ℂ) 1 := fun z =>
    mem_sphere_zero_iff_norm.2 ((hLn z).trans (Circle.norm_coe z))
  have hσ₀ : Injective fun z : Circle => σ 0 (z, 0) := fun z z' e =>
    congrArg Prod.fst (hσe.injective e)
  have : Nonempty Z.carrier := ⟨τ (1, 0)⟩
  have : Nonempty Circle := ⟨1⟩
  set F : W.carrier → T.surface.carrier × ℝ := fun w =>
    if w ∈ Canon.coreCircle (σ 0) then
      (cappedMap G (S.disc a (L (invFun (fun z : Circle => σ 0 (z, 0)) w : Circle))), 0)
    else unloop G X q j₁ j₂ D (invFunOn ψ (Canon.coreCircle (loopTube X a b q j₁ j₂))ᶜ w)
    with hF
  have hFcore : ∀ z : Circle, F (σ 0 (z, 0)) = (cappedMap G (S.disc a (L z)), 0) := fun z => by
    have e : invFun (fun z : Circle => σ 0 (z, 0)) (σ 0 (z, 0)) = z :=
      leftInverse_invFun hσ₀ z
    rw [hF]
    dsimp only
    rw [if_pos ⟨z, rfl⟩, e]
  have hFout : ∀ x ∉ Canon.coreCircle (loopTube X a b q j₁ j₂),
      F (ψ x) = unloop G X q j₁ j₂ D x := fun x hx => by
    have hm : ψ x ∉ Canon.coreCircle (σ 0) := hψimg.subset ⟨x, hx, rfl⟩
    have e : invFunOn ψ (Canon.coreCircle (loopTube X a b q j₁ j₂))ᶜ (ψ x) = x :=
      hψinj (invFunOn_mem ⟨x, hx, rfl⟩) hx (invFunOn_eq ⟨x, hx, rfl⟩)
    rw [hF]
    dsimp only
    rw [if_neg hm, e]
  have hout : ∀ w ∉ Canon.coreCircle (σ 0),
      ∃ x ∉ Canon.coreCircle (loopTube X a b q j₁ j₂), ψ x = w := fun w hw => hψimg.superset hw
  have hcont : Continuous F := by
    refine continuous_iff_continuousAt.2 fun w => ?_
    by_cases hw : w ∈ Canon.coreCircle (σ 0)
    · obtain ⟨z₀, rfl⟩ := hw
      intro O hO
      show F ⁻¹' O ∈ 𝓝 (σ 0 (z₀, 0))
      rw [← hσe.map_nhds_eq, mem_map]
      rw [hFcore] at hO
      have hc : Continuous fun p : Circle × ℂ => (cappedMap G (S.disc a (L p.1)), (0 : ℝ)) :=
        ((continuousOn_cappedMap G).comp_continuous
          ((S.continuousOn_disc a).comp_continuous
            (hL.comp (continuous_subtype_val.comp continuous_fst))
            fun p => sphere_subset_closedBall (hdir p.1))
          fun p => disc_mem_pairBody_of_mem_sphere (hdir p.1)).prodMk continuous_const
      have hv : Continuous fun p : Circle × ℂ => (L p.1, g (‖p.2‖ • (p.1 : ℂ)) * ‖p.2‖) :=
        (hL.comp (continuous_subtype_val.comp continuous_fst)).prodMk
          ((hgc.comp (continuous_snd.norm.smul (continuous_subtype_val.comp continuous_fst))).mul
            continuous_snd.norm)
      filter_upwards [hc.continuousAt.preimage_mem_nhds (x := (z₀, (0 : ℂ))) hO,
        (hv.tendsto' (z₀, 0) (L z₀, 0) (by simp)).eventually
          (hq.eventually_unloop_loopLine_mem hg hD hDe hDd (hdir z₀) hO)] with p hp hp'
      obtain ⟨z, v⟩ := p
      show F (σ 0 (z, v)) ∈ O
      by_cases hv0 : v = 0
      · subst hv0
        rw [hFcore]
        exact hp
      have hn : 0 < ‖v‖ := norm_pos_iff.2 hv0
      set x : ℂ := ‖v‖ • (z : ℂ) with hxdef
      have hx : x ≠ 0 := smul_ne_zero hn.ne' (Circle.coe_ne_zero z)
      have hxn : ‖x‖ = ‖v‖ := by rw [hxdef, norm_smul, norm_norm, Circle.norm_coe, mul_one]
      have hex : Canon.exchangeCircles (Circle.exp v.arg, x) = (z, v) := by
        refine Prod.ext ?_ ?_
        · show Circle.exp x.arg = z
          rw [hxdef, Complex.real_smul, Complex.arg_real_mul _ hn, Circle.exp_arg]
        · show (‖x‖ : ℂ) * Circle.exp v.arg = v
          rw [hxn, Circle.coe_exp, Complex.norm_mul_exp_arg_mul_I]
      have hnot := hq.tube_notMem_core hg hτ (Circle.exp v.arg) hx
      rw [hcore] at hnot
      rw [← hex, ← h.gluing_eq _ hx, hFout _ hnot, htube]
      dsimp only
      rw [hxdef, hLs, smul_smul]
      exact hp' (mul_pos (hg0 _) hn) (mem_sphere_zero_iff_norm.1 (hdir z)) _
    · obtain ⟨x, hx, rfl⟩ := hout w hw
      have hd := h.isLocalDiffeomorphAt (x := x) (by rwa [hcore])
      show Tendsto F (𝓝 (ψ x)) (𝓝 (F (ψ x)))
      rw [← hd.map_nhds_eq', tendsto_map'_iff, hFout x hx]
      exact (hq.continuousAt_unloop hg hD hDe hDd hx).congr'
        (eventually_of_mem (hclosed.isOpen_compl.mem_nhds hx) fun y hy => (hFout y hy).symm)
  refine ⟨F, hcont, ?_, fun w => ?_, fun y H hH => ?_, fun u hu => ?_⟩
  · intro w w' e
    by_cases hw : w ∈ Canon.coreCircle (σ 0) <;> by_cases hw' : w' ∈ Canon.coreCircle (σ 0)
    · obtain ⟨z, rfl⟩ := hw
      obtain ⟨z', rfl⟩ := hw'
      simp only [hFcore] at e
      rcases (cappedMap_eq_iff G (disc_mem_pairBody_of_mem_sphere (hdir z))
          (disc_mem_pairBody_of_mem_sphere (hdir z'))).1
        (Prod.ext_iff.1 e).1 with e | ⟨u, hu, -, e⟩ | ⟨u, hu, -, e⟩
      · have := (disc_eq_disc_imp (sphere_subset_closedBall (hdir z))
          (sphere_subset_closedBall (hdir z')) e).2
        rw [Circle.coe_injective (hLb.injective this)]
      all_goals exact absurd (disc_eq_disc_imp (sphere_subset_closedBall (hdir _))
        (sphere_subset_closedBall (by simpa [norm_seamReflection] using hu)) e).1 G.ne
    · obtain ⟨z, rfl⟩ := hw
      obtain ⟨x, hx, rfl⟩ := hout w' hw'
      rw [hFcore, hFout x hx] at e
      exact absurd e.symm (hq.unloop_ne_seam hg hD hDe hDd hx (hdir z))
    · obtain ⟨z, rfl⟩ := hw'
      obtain ⟨x, hx, rfl⟩ := hout w hw
      rw [hFcore, hFout x hx] at e
      exact absurd e (hq.unloop_ne_seam hg hD hDe hDd hx (hdir z))
    · obtain ⟨x, hx, rfl⟩ := hout w hw
      obtain ⟨x', hx', rfl⟩ := hout w' hw'
      rw [hFout x hx, hFout x' hx'] at e
      rw [hq.injOn_unloop hg hD hDe hDd hx hx' e]
  · by_cases hw : w ∈ Canon.coreCircle (σ 0)
    · obtain ⟨z, rfl⟩ := hw
      simp [hFcore]
    · obtain ⟨x, hx, rfl⟩ := hout w hw
      rw [hFout x hx]
      exact hq.abs_unloop_snd_le hg hD hDe hDd hx
  · by_cases hs : H = 0 ∧ y ∈ cappedMap G '' (S.disc a '' sphere 0 1)
    · obtain ⟨rfl, _, ⟨u, hu, rfl⟩, rfl⟩ := hs
      obtain ⟨v, rfl⟩ := hLb.surjective u
      have hv : ‖v‖ = 1 := (hLn v).symm.trans (mem_sphere_zero_iff_norm.1 hu)
      exact ⟨σ 0 (⟨v, mem_sphere_zero_iff_norm.2 hv⟩, 0), hFcore _⟩
    · obtain ⟨x, hx, e⟩ := hq.exists_unloop_eq hg hD hDe hDd y hH fun h0 hy => hs ⟨h0, hy⟩
      exact ⟨ψ x, (hFout x hx).trans e⟩
  · rw [hFout _ ((hq.mem_offAxes_iff hg).1 hu).2, hq.unloop_doublePoint hg hD hDe hDd hu]

end BordismPresentation.ModularFunctor

end
