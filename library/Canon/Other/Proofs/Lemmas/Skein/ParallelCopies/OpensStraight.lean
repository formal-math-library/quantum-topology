import Canon.Other.Proofs.Lemmas.Manifold.OpensVal
import Canon.Other.Proofs.Lemmas.Skein.Slide.AffineBands
import Canon.Other.Proofs.Skein.SkeinModule.Map

/-!
# Straight parallel copies in an open part of space

A framed link in an open subset of space has, for small distances, parallel copies inside the
subset that are shifts along the framings, framed by the framings.

## Main result

* `Canon.FramedLink.eventually_exists_parallel_copies_opens`
-/

noncomputable section

open Set Filter Function
open scoped Topology ContDiff Manifold

namespace Canon.FramedLink

open Skein.FrameParity Skein.WritheForm

variable {U : TopologicalSpace.Opens E3}

/-- A framed link in an open subset of space, as a framed link in space. -/
abbrev mapVal (L : FramedLink (𝓡 3) U) : FramedLink (𝓡 3) E3 :=
  L.map contMDiff_subtype_val Subtype.val_injective
    ((standardOrientation 3).isOrientationPreserving_restrict U).injective_mfderiv

/-- The inclusion keeps framed points. -/
lemma tangentMap_opens_val (v : TangentBundle (𝓡 3) U) :
    tangentMap (𝓡 3) (𝓡 3) (Subtype.val : U → E3) v = ⟨(v.proj : E3), v.2⟩ :=
  Bundle.TotalSpace.ext rfl
    (heq_of_eq (DFunLike.congr_fun (mfderiv_opens_val U v.proj) v.2))

/-- A map into an open subset has the differential of its composition with the inclusion. -/
lemma mfderiv_opens_val_comp {e : ℝ × ℝ → U} (he : ContMDiff 𝓘(ℝ, ℝ × ℝ) (𝓡 3) ∞ e)
    (p v : ℝ × ℝ) :
    (mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡 3) e p v : E3) =
      mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡 3) (fun q => (e q : E3)) p v := by
  rw [show (fun q => (e q : E3)) = Subtype.val ∘ e from rfl,
    mfderiv_comp p (contMDiff_subtype_val.mdifferentiableAt (by simp : (∞ : ℕ∞ω) ≠ 0))
      (he.mdifferentiableAt (by simp)), mfderiv_opens_val]
  rfl

/-- Narrow straight strips of a link in an open subset give parallel copies in the subset that
are shifts along the framings, framed by the framings. -/
theorem eventually_exists_parallel_copies_opens (L : FramedLink (𝓡 3) U)
    (j : Fin L.numComponents → ℕ) :
    ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∃ (L' : FramedLink (𝓡 3) U)
      (e : (Σ i, Fin (j i)) ≃ Fin L'.numComponents),
      L.IsParallelCopies j L' ∧
      (∀ p, (toSpatial L'.mapVal).curve (e p) =
        parallelCurve (toSpatial L.mapVal).curve (toSpatial L.mapVal).framing ε p) ∧
      ∀ p, (toSpatial L'.mapVal).framing (e p) = (toSpatial L.mapVal).framing p.1 := by
  classical
  let F := toSpatial L.mapVal
  have hmem : ∀ᶠ s in 𝓝 (0 : ℝ), ∀ t ∈ Icc (0 : ℝ) 1,
      ∀ i, F.straightBand i (t, s) ∈ U :=
    isCompact_Icc.eventually_forall_of_forall_eventually fun t _ => eventually_all.2 fun i => by
      have hc : Continuous fun w : ℝ × ℝ => F.straightBand i (w.2, w.1) :=
        (F.contDiff_straightBand i).continuous.comp (continuous_snd.prodMk continuous_fst)
      refine hc.continuousAt.eventually_mem (U.isOpen.mem_nhds ?_)
      simp [SpatialFramedLink.straightBand, SpatialFramedLink.pushOff]
      exact (L.band i t).proj.2
  obtain ⟨δ₁, hδ₁, hU⟩ := Metric.eventually_nhds_iff.1 hmem
  obtain ⟨δ₀, hδ₀, hb, hd⟩ := F.exists_isSmoothBand_straightBand
  have hper : ∀ i t s, F.straightBand i (t, s) ∈ U → ∀ k : ℤ,
      F.straightBand i (t + k, s) ∈ U := fun i t s h k => by
    rwa [show F.straightBand i (t + k, s) = F.straightBand i (t, s) by
      simpa using ((hb i).periodic s).int_mul k t]
  let b : ContDiffBump (0 : ℝ) := ⟨δ₁ / 4, δ₁ / 2, by linarith, by linarith⟩
  let ψ : ℝ → ℝ := fun s => s * b s
  have hψ : ∀ s, |ψ s| < δ₁ := fun s => by
    rw [abs_mul, abs_of_nonneg b.nonneg]
    by_cases hs : δ₁ / 2 ≤ |s|
    · rw [b.zero_of_le_dist (by simpa [Real.dist_eq] using hs), mul_zero]
      exact hδ₁
    · calc |s| * b s ≤ |s| * 1 := mul_le_mul_of_nonneg_left b.le_one (abs_nonneg _)
        _ < δ₁ := by linarith [not_le.1 hs]
  have hψ₁ : ∀ s, |s| ≤ δ₁ / 4 → ψ s = s := fun s hs => by
    simp only [ψ]
    rw [b.one_of_mem_closedBall (by simpa [Metric.mem_closedBall, Real.dist_eq] using hs), mul_one]
  have heU : ∀ c (q : ℝ × ℝ), F.straightBand c (q.1, ψ q.2) ∈ U := fun c q => by
    have h := hper c (Int.fract q.1) (ψ q.2)
      (hU (by simpa [Real.dist_eq] using hψ q.2) _
        ⟨Int.fract_nonneg _, (Int.fract_lt_one _).le⟩ c) ⌊q.1⌋
    rwa [Int.fract_add_floor] at h
  let e : Fin L.numComponents → ℝ × ℝ → U := fun c q => ⟨_, heU c q⟩
  have hes : ∀ c, ContMDiff 𝓘(ℝ, ℝ × ℝ) (𝓡 3) ∞ (e c) := fun c =>
    (ContMDiff.subtypeVal_comp_iff U (e c)).1 (((F.contDiff_straightBand c).comp
      (contDiff_fst.prodMk (contDiff_snd.mul (b.contDiff.comp contDiff_snd)))).contMDiff)
  let δ := min δ₀ (δ₁ / 8)
  have hδ : 0 < δ := lt_min hδ₀ (by linarith)
  have hδδ₀ : δ ≤ δ₀ := min_le_left _ _
  have hnear : ∀ c t s, |s| ≤ δ → (fun q => (e c q : E3)) =ᶠ[𝓝 (t, s)] F.straightBand c :=
    fun c t s hs => by
      have h : ∀ᶠ q : ℝ × ℝ in 𝓝 (t, s), |q.2| < δ₁ / 4 :=
        (continuous_snd.abs).continuousAt.eventually_lt_const
          (lt_of_le_of_lt (hs.trans (min_le_right _ _)) (by linarith))
      filter_upwards [h] with q hq
      show F.straightBand c (q.1, ψ q.2) = _
      rw [hψ₁ _ hq.le]
  have heq : ∀ c t s, |s| ≤ δ → (e c (t, s) : E3) = F.straightBand c (t, s) := fun c t s hs =>
    (hnear c t s hs).eq_of_nhds
  have hder : ∀ c t s, |s| ≤ δ → ∀ v : ℝ × ℝ,
      (mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡 3) (e c) (t, s) v : E3) =
        mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡 3) (F.straightBand c) (t, s) v := fun c t s hs v => by
    rw [mfderiv_opens_val_comp (hes c)]
    exact DFunLike.congr_fun (hnear c t s hs).mfderiv_eq v
  have heb : ∀ c, IsSmoothBand (𝓡 3) (e c) δ := fun c => by
    refine ⟨hδ, hes c, fun s t => Subtype.ext ((hb c).periodic _ t),
      fun t t' s s' hs hs' h => ?_, fun t s hs v w h => ?_⟩
    · have h' := congrArg (Subtype.val : U → E3) h
      rw [heq c t s hs, heq c t' s' hs'] at h'
      exact (hb c).injective t t' s s' (hs.trans hδδ₀) (hs'.trans hδδ₀) h'
    · exact (hb c).immersion t s (hs.trans hδδ₀)
        ((hder c t s hs v).symm.trans (h.trans (hder c t s hs w)))
  have hed : ∀ c c' t t' s s', |s| ≤ δ → |s'| ≤ δ → e c (t, s) = e c' (t', s') → c = c' :=
    fun c c' t t' s s' hs hs' h => by
      have h' := congrArg (Subtype.val : U → E3) h
      rw [heq c t s hs, heq c' t' s' hs'] at h'
      exact hd c c' t t' s s' (hs.trans hδδ₀) (hs'.trans hδδ₀) h'
  have hframing : ∀ c t, F.framing c t = ((L.band c t).2 : E3) := fun c t =>
    congrArg (fun v : TangentBundle (𝓡 3) E3 => (v.2 : E3)) (tangentMap_opens_val (L.band c t))
  have hK : ∀ c t, L.band c t = bandLongitude (𝓡 3) (e c) 0 t := fun c t => by
    refine Bundle.TotalSpace.ext (Subtype.ext ?_) (heq_of_eq ?_)
    · show _ = (e c (t, 0) : E3)
      rw [heq c t 0 (by simpa using hδ.le)]
      simp [SpatialFramedLink.straightBand, SpatialFramedLink.pushOff]
      rfl
    · exact ((hder c t 0 (by simpa using hδ.le) _).trans
        ((F.mfderiv_straightBand_snd c t 0).trans (hframing c t))).symm
  have hsmall : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ i, (j i : ℝ) * ε < δ :=
    eventually_all.2 fun i => ((continuous_const_mul (j i : ℝ)).tendsto' 0 0 (mul_zero _)
      |>.mono_left nhdsWithin_le_nhds).eventually_lt_const hδ
  filter_upwards [self_mem_nhdsWithin, hsmall] with ε (hε : 0 < ε) hsm
  let f := (Fintype.equivFin ((i : Fin L.numComponents) × Fin (j i))).symm
  let x : Fin (Fintype.card ((i : Fin L.numComponents) × Fin (j i))) → ℝ :=
    fun a => -(((f a).2 : ℕ) : ℝ) * ε
  have hx : ∀ a b, (f a).1 = (f b).1 → x a = x b → a = b := fun a b h₁ h₂ => by
    refine f.injective ?_
    have h₃ : ((f a).2 : ℕ) = (f b).2 := by
      exact_mod_cast neg_injective (mul_right_cancel₀ hε.ne' h₂)
    revert h₁ h₃
    generalize f a = p
    generalize f b = q
    obtain ⟨i, k⟩ := p
    obtain ⟨i', k'⟩ := q
    rintro (rfl : i = i') h₃
    obtain rfl : k = k' := Fin.ext h₃
    rfl
  have hxδ : ∀ a, |x a| < δ := fun a => by
    rw [abs_mul, abs_neg, Nat.abs_cast, abs_of_pos hε]
    refine (mul_le_mul_of_nonneg_right ?_ hε.le).trans_lt (hsm (f a).1)
    exact_mod_cast (f a).2.isLt.le
  let L' : FramedLink (𝓡 3) U :=
    ⟨_, _, isFramedLinkBand_bandLongitude heb hed (κ := fun a => (f a).1) hx hxδ⟩
  refine ⟨L', f.symm, ⟨e, δ, heb, hed, hK, f, x, hx, hxδ, fun a t => rfl⟩,
    fun p => funext fun t => ?_, fun p => funext fun t => ?_⟩
  · show (e (f (f.symm p)).1 (t, x (f.symm p)) : E3) = _
    rw [heq _ t _ (hxδ _).le]
    simp only [x]
    rw [f.apply_symm_apply]
    simp [SpatialFramedLink.straightBand, SpatialFramedLink.pushOff, parallelCurve, F]
  · refine (congrArg (fun v : TangentBundle (𝓡 3) E3 => (v.2 : E3))
      (tangentMap_opens_val (L'.band (f.symm p) t))).trans ?_
    refine (hder _ t _ (hxδ _).le _).trans ((F.mfderiv_straightBand_snd _ t _).trans ?_)
    rw [f.apply_symm_apply]

end Canon.FramedLink

end
