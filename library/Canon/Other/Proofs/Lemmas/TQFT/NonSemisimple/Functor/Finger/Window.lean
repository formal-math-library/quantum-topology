import Canon.Other.Proofs.Lemmas.Manifold.Disc.Thickening
import Canon.Other.Proofs.Lemmas.Manifold.HalfLine
import Canon.Other.Proofs.Lemmas.Manifold.Interval.Shift
import Canon.Other.Proofs.TQFT.NonSemisimple.DecoratedCobordism

/-!
# Windows in the collar over planes

Over a plane of the outgoing surface the collar is a window, parametrised by the upper half
space. A compactly supported diffeomorphism of the open upper half space acts on the cobordism
through the window.

## Main definitions

* `Canon.DecoratedCobordism.window`

## Main results

* `Canon.DecoratedCobordism.exists_windowDiffeomorph`
-/

noncomputable section

open Set Filter Function Topology
open scoped Manifold ContDiff

namespace Canon.DecoratedCobordism

private abbrev E2 := EuclideanSpace ℝ (Fin 2)
private abbrev E1 := EuclideanSpace ℝ (Fin 1)
private abbrev E3 := EuclideanSpace ℝ (Fin 3)

open Canon.Manifold (halfLineMk halfLineCoord)
open DiscThickening (splitting)

variable {r : ℕ} [r.AtLeastTwo] {R S : DecoratedSurface r} (W : DecoratedCobordism R S)
  {f : E2 → S.surface.carrier}

variable (f) in
/-- The collar over a plane, in the coordinates of space, the height last. -/
def window (p : E3) : W.Carrier :=
  W.bordism.outCollar (f (splitting p).1, halfLineMk (splitting p).2)

lemma window_symm (a : E2) (u : ℝ) :
    W.window f (splitting.symm (a, u)) = W.bordism.outCollar (f a, halfLineMk u) := by
  simp [window]

lemma continuous_window (hf : Continuous f) : Continuous (W.window f) :=
  W.bordism.isOpenEmbedding_outCollar.continuous.comp
    ((hf.comp (continuous_fst.comp splitting.continuous)).prodMk
      (Manifold.continuous_halfLineMk.comp (continuous_snd.comp splitting.continuous)))

lemma injOn_window (hf : Injective f) : InjOn (W.window f) {p | 0 ≤ p 2} := fun p hp q hq h => by
  obtain ⟨h₁, h₂⟩ := Prod.ext_iff.1 (W.bordism.isOpenEmbedding_outCollar.injective h)
  refine splitting.injective (Prod.ext (hf h₁) ?_)
  have h' := congrArg halfLineCoord h₂
  rw [Manifold.halfLineCoord_mk, Manifold.halfLineCoord_mk,
    max_eq_left (show 0 ≤ (splitting p).2 from hp),
    max_eq_left (show 0 ≤ (splitting q).2 from hq)] at h'
  exact h'

/-- Space as plane times line, with the product model. -/
private def split : E3 ≃ₘ^∞⟮𝓡 3, (𝓡 2).prod 𝓘(ℝ)⟯ E2 × ℝ where
  toEquiv := splitting.toLinearEquiv.toEquiv
  contMDiff_toFun := (contDiff_fst.comp splitting.contDiff).contMDiff.prodMk
    (contDiff_snd.comp splitting.contDiff).contMDiff
  contMDiff_invFun := splitting.symm.contDiff.contMDiff.comp
    (contMDiff_fst.prodMk_space contMDiff_snd)

lemma isLocalDiffeomorphAt_window (hf : IsLocalDiffeomorph (𝓡 2) (𝓡 2) ∞ f) {p : E3}
    (hp : 0 < p 2) : IsLocalDiffeomorphAt (𝓡 3) (collarModel 2) ∞ (W.window f) p :=
  (split.isLocalDiffeomorph p).comp
    (g := W.bordism.outCollar ∘ Prod.map f halfLineMk)
    (hg := ((hf _).prodMap (Manifold.isLocalDiffeomorphAt_halfLineMk hp)).comp
      (g := W.bordism.outCollar) (hg := W.bordism.isLocalDiffeomorph_outCollar _))

/-- The differential of a window at positive height. -/
lemma differential_window (hf : IsLocalDiffeomorph (𝓡 2) (𝓡 2) ∞ f) {p : E3} (hp : 0 < p 2)
    (v : E2) (u : ℝ) :
    differential (𝓡 3) (collarModel 2) (W.window f) p (splitting.symm (v, u)) =
      differential (collarModel 2) (collarModel 2) W.bordism.outCollar
        (f (splitting p).1, halfLineMk (splitting p).2)
        (differential (𝓡 2) (𝓡 2) f (splitting p).1 v, u • EuclideanSpace.single 0 1) := by
  set a := (splitting p).1
  set h := (splitting p).2
  have hm := (Manifold.isLocalDiffeomorphAt_halfLineMk (n := ∞) (show 0 < h from hp)
    ).mdifferentiableAt (by simp)
  have hmk : ∀ u : ℝ, differential 𝓘(ℝ) (𝓡∂ 1) halfLineMk h u =
      u • (EuclideanSpace.single 0 1 : E1) := fun u => by
    have hc : HasMFDerivAt (𝓡∂ 1) 𝓘(ℝ) halfLineCoord (halfLineMk h)
        (EuclideanSpace.proj (0 : Fin 1) : E1 →L[ℝ] ℝ) :=
      ((EuclideanSpace.proj (0 : Fin 1) : E1 →L[ℝ] ℝ).hasFDerivAt.hasMFDerivAt).comp _
        (𝓡∂ 1).hasMFDerivAt
    have he : halfLineCoord ∘ halfLineMk =ᶠ[𝓝 h] id := by
      filter_upwards [eventually_gt_nhds (show 0 < h from hp)] with y hy
      simp [max_eq_left hy.le]
    have h' := (hc.comp h hm.hasMFDerivAt).mfderiv
    rw [he.mfderiv_eq, mfderiv_id] at h'
    ext k
    rw [Subsingleton.elim k 0]
    have h₀ : differential 𝓘(ℝ) (𝓡∂ 1) halfLineMk h u 0 = u := (DFunLike.congr_fun h' u).symm
    simpa using h₀
  have hc := (W.bordism.isLocalDiffeomorph_outCollar.mdifferentiable (by simp)
    (f a, halfLineMk h)).hasMFDerivAt
  have hfm := ((hf a).mdifferentiableAt (by simp)).hasMFDerivAt.prodMap (p := (a, h))
    hm.hasMFDerivAt
  have hs : HasMFDerivAt (𝓡 3) ((𝓡 2).prod 𝓘(ℝ)) split p (splitting : E3 →L[ℝ] E2 × ℝ) := by
    have h1 : HasMFDerivAt (𝓡 3) (𝓡 2) (fun y => (splitting y).1) p
        ((ContinuousLinearMap.fst ℝ E2 ℝ).comp (splitting : E3 →L[ℝ] E2 × ℝ)) :=
      hasMFDerivAt_iff_hasFDerivAt.2 splitting.hasFDerivAt.fst
    have h2 : HasMFDerivAt (𝓡 3) 𝓘(ℝ) (fun y => (splitting y).2) p
        ((ContinuousLinearMap.snd ℝ E2 ℝ).comp (splitting : E3 →L[ℝ] E2 × ℝ)) :=
      hasMFDerivAt_iff_hasFDerivAt.2 splitting.hasFDerivAt.snd
    exact h1.prodMk h2
  refine (DFunLike.congr_fun (HasMFDerivAt.comp p (hc.comp (a, h) hfm) hs).mfderiv _).trans ?_
  change differential (collarModel 2) (collarModel 2) W.bordism.outCollar _
    (differential (𝓡 2) (𝓡 2) f a (splitting (splitting.symm (v, u))).1,
      differential 𝓘(ℝ) (𝓡∂ 1) halfLineMk h (splitting (splitting.symm (v, u))).2) = _
  rw [splitting.apply_symm_apply, hmk]

/-- A compactly supported diffeomorphism of the open upper half space acts through a window. -/
theorem exists_windowDiffeomorph (hf : IsLocalDiffeomorph (𝓡 2) (𝓡 2) ∞ f) (hfi : Injective f)
    (Φ : E3 ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯ E3) {K : Set E3} (hK : IsCompact K) (hKpos : ∀ p ∈ K, 0 < p 2)
    (hΦ : ∀ p ∉ K, Φ p = p) :
    ∃ Λ : W.Carrier ≃ₘ^∞⟮collarModel 2, collarModel 2⟯ W.Carrier,
      IsOrientationPreserving W.bordism.orientation W.bordism.orientation Λ ∧
      (∀ p, 0 ≤ p 2 → Λ (W.window f p) = W.window f (Φ p)) ∧
      ∀ m ∉ W.window f '' K, Λ m = m := by
  have hpos : ∀ p : E3, 0 < p 2 → 0 < Φ p 2 := fun p hp => by
    by_cases h : Φ p ∈ K
    · exact hKpos _ h
    · have e : Φ p = p := Φ.injective (hΦ _ h)
      rwa [e]
  have hpos' : ∀ p : E3, 0 < p 2 → 0 < Φ.symm p 2 := fun p hp => by
    by_cases h : Φ.symm p ∈ K
    · exact hKpos _ h
    · rw [← (Φ.apply_symm_apply p)] at hp
      rwa [hΦ _ h] at hp
  -- the upper half space as a copy of space
  set h : E3 → E3 := fun q => splitting.symm ((splitting q).1, Real.exp (splitting q).2) with hh
  set g : E3 → E3 := fun q => splitting.symm ((splitting q).1, Real.log (splitting q).2) with hg
  have hhg : ∀ p : E3, 0 < p 2 → h (g p) = p := fun p hp => by
    simp only [hh, hg, ContinuousLinearEquiv.apply_symm_apply,
      Real.exp_log (show 0 < (splitting p).2 from hp), Prod.mk.eta,
      ContinuousLinearEquiv.symm_apply_apply]
  have hgh : ∀ q, g (h q) = q := fun q => by
    simp only [hh, hg, ContinuousLinearEquiv.apply_symm_apply, Real.log_exp, Prod.mk.eta,
      ContinuousLinearEquiv.symm_apply_apply]
  have hh0 : ∀ q, 0 < h q 2 := fun q => by
    show 0 < (splitting (h q)).2
    simp only [hh, ContinuousLinearEquiv.apply_symm_apply]
    exact Real.exp_pos _
  have hhs : ContDiff ℝ ∞ h := splitting.symm.contDiff.comp
    ((contDiff_fst.comp splitting.contDiff).prodMk
      (Real.contDiff_exp.comp (contDiff_snd.comp splitting.contDiff)))
  have hgs : ∀ p : E3, 0 < p 2 → ContDiffAt ℝ ∞ g p := fun p hp =>
    splitting.symm.contDiff.contDiffAt.comp p
      ((contDiff_fst.comp splitting.contDiff).contDiffAt.prodMk
        ((Real.contDiffAt_log.2 (ne_of_gt (show 0 < (splitting p).2 from hp))).comp p
          (contDiff_snd.comp splitting.contDiff).contDiffAt))
  have hdiff : ∀ A : E3 ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯ E3, (∀ p : E3, 0 < p 2 → 0 < A p 2) →
      ContMDiff (𝓡 3) (𝓡 3) ∞ (g ∘ A ∘ h) := fun A hA => contMDiff_iff_contDiff.2 <|
    contDiff_iff_contDiffAt.2 fun q => (hgs _ (hA _ (hh0 q))).comp q
      ((A.contDiff.comp hhs).contDiffAt)
  let F : E3 ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯ E3 :=
    { toFun := g ∘ Φ ∘ h
      invFun := g ∘ Φ.symm ∘ h
      left_inv := fun q => by
        simp only [comp_apply, hhg _ (hpos _ (hh0 q)), Φ.symm_apply_apply, hgh]
      right_inv := fun q => by
        simp only [comp_apply, hhg _ (hpos' _ (hh0 q)), Φ.apply_symm_apply, hgh]
      contMDiff_toFun := hdiff Φ hpos
      contMDiff_invFun := hdiff Φ.symm hpos' }
  have hK' : IsCompact (g '' K) :=
    hK.image_of_continuousOn fun p hp => (hgs p (hKpos p hp)).continuousAt.continuousWithinAt
  have hF : ∀ q ∉ g '' K, F q = q := fun q hq => by
    show g (Φ (h q)) = q
    rw [hΦ _ fun hm => hq ⟨_, hm, hgh q⟩, hgh]
  set P : E3 → W.Carrier := W.window f ∘ h
  have hPi : Injective P := fun q q' e => by
    have := W.injOn_window hfi (show 0 ≤ h q 2 from (hh0 q).le)
      (show 0 ≤ h q' 2 from (hh0 q').le) e
    rw [← hgh q, ← hgh q', this]
  have hexp : ∀ u : ℝ, IsLocalDiffeomorphAt 𝓘(ℝ) 𝓘(ℝ) ∞ Real.exp u := fun u =>
    ⟨{ toFun := Real.exp
       invFun := Real.log
       source := univ
       target := Ioi 0
       map_source' := fun x _ => Real.exp_pos x
       map_target' := fun _ _ => mem_univ _
       left_inv' := fun x _ => Real.log_exp x
       right_inv' := fun _ hx => Real.exp_log hx
       open_source := isOpen_univ
       open_target := isOpen_Ioi
       contMDiffOn_toFun := Real.contDiff_exp.contMDiff.contMDiffOn
       contMDiffOn_invFun :=
        (Real.contDiffOn_log.mono fun _ hx => ne_of_gt hx).contMDiffOn },
      mem_univ u, fun _ _ => rfl⟩
  have hPd : IsLocalDiffeomorph (𝓡 3) (collarModel 2) ∞ P := fun q => by
    have hl : IsLocalDiffeomorphAt (𝓡 3) (𝓡 3) ∞ h q :=
      (split.isLocalDiffeomorph q).comp (g := ⇑split.symm ∘ Prod.map id Real.exp)
        (hg := ((((Diffeomorph.refl (𝓡 2) E2 ∞).isLocalDiffeomorph _)).prodMap
          (hexp _)).comp (g := ⇑split.symm) (hg := split.symm.isLocalDiffeomorph _))
    exact hl.comp (g := W.window f) (hg := W.isLocalDiffeomorphAt_window hf (hh0 q))
  set Λ := Manifold.extendDiffeomorph hPi hPd F hK' hF
  have hout : ∀ m ∉ W.window f '' K, Λ m = m := fun m hm => by
    refine Manifold.extend_comp_id_of_notMem hPi hF fun ⟨q, hq, e⟩ => hm ?_
    obtain ⟨p, hp, rfl⟩ := hq
    exact ⟨p, hp, by rw [← e]; simp [P, hhg p (hKpos p hp)]⟩
  refine ⟨Λ, fun m => ?_, fun p hp => ?_, hout⟩
  · have hcl : IsClosed (W.window f '' K) :=
      (hK.image (W.continuous_window hf.contMDiff.continuous)).isClosed
    have hloc : ∀ y ∉ W.window f '' K,
        PreservesOrientationAt W.bordism.orientation W.bordism.orientation Λ y := fun y hy =>
      (preservesOrientationAt_id y).congr <| by
        filter_upwards [hcl.isOpen_compl.mem_nhds hy] with x hx using hout x hx
    by_cases hm : m ∈ W.window f '' K
    · obtain ⟨q₀, hq₀⟩ := (ne_univ_iff_exists_notMem _).1 hK'.ne_univ
      obtain ⟨p, hp, rfl⟩ := hm
      refine PreservesOrientationAt.of_isPreconnected
        (isPreconnected_range hPd.contMDiff.continuous)
        (fun y _ => (Λ.contMDiff y).of_le (by simp))
        (fun y _ => bijective_differential (Λ.isLocalDiffeomorph y) (by simp))
        (mem_range_self q₀) (hloc _ ?_) ⟨g p, by simp [P, hhg p (hKpos p hp)]⟩
      rintro ⟨p', hp', e⟩
      refine hq₀ ⟨p', hp', ?_⟩
      rw [W.injOn_window hfi (show 0 ≤ p' 2 from (hKpos p' hp').le)
        (show 0 ≤ h q₀ 2 from (hh0 q₀).le) e, hgh]
    · exact hloc m hm
  · rcases hp.lt_or_eq with hp | hp
    · have e : W.window f p = P (g p) := by simp [P, hhg p hp]
      rw [e, Manifold.extendDiffeomorph_apply]
      show W.window f (h (g (Φ (h (g p))))) = _
      rw [hhg p hp, hhg _ (hpos p hp)]
    · have hnK : p ∉ K := fun h' => (hKpos p h').ne hp
      rw [hΦ p hnK, hout]
      rintro ⟨p', hp', e⟩
      exact hnK (W.injOn_window hfi (show 0 ≤ p' 2 from (hKpos p' hp').le)
        (show 0 ≤ p 2 from hp.le) e ▸ hp')

end Canon.DecoratedCobordism
