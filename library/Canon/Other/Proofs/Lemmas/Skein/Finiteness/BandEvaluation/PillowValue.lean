import Canon.Other.Proofs.Lemmas.Skein.Finiteness.BandEvaluation.PillowShape
import Canon.Other.Proofs.Lemmas.Skein.Finiteness.CrossinglessValue
import Canon.Other.Proofs.Lemmas.Skein.Homotopy.SupportedIsotopy
import Canon.Other.Proofs.Lemmas.Skein.SkeinModule.OpenPiece

/-!
# The value of a link on pillows in disjoint balls

A framed link whose points lie, in disjoint balls, on pillows with arms and whose vectors point
out of them is seen from the centres without crossings: it is `-(A² + A⁻²)` to the number of its
components times the empty link.
-/

noncomputable section

open Set Function Metric Bundle
open scoped Manifold ContDiff Topology

namespace Canon.Skein

open LineKink (Space framed)

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {o : ManifoldOrientation I M} {R : Type*} [CommRing R] {A : Rˣ}

/-- A smooth curve of framed points over a coordinate domain has smooth coordinates. -/
theorem IsPositiveEmbedding.exists_framed_eq {φ : Space → M} (hφ : IsPositiveEmbedding o φ)
    {G : ℝ → TangentBundle I M} (hG : ContMDiff 𝓘(ℝ) I.tangent ∞ G)
    (hb : ∀ t, (G t).proj ∈ range φ) :
    ∃ p u : ℝ → Space, ContDiff ℝ ∞ p ∧ ContDiff ℝ ∞ u ∧ ∀ t, G t = framed I φ (p t, u t) := by
  have hU := hφ.1.isOpen_range
  have hs : ContMDiffOn I (𝓡 3) ∞ (invFun φ) (range φ) := by
    rintro _ ⟨q, rfl⟩
    exact (contMDiffAt_invFun hφ.2.1 hφ.1 (hφ.bijective_mfderiv q)).contMDiffWithinAt
  have hV : IsOpen (TotalSpace.proj ⁻¹' range φ : Set (TangentBundle I M)) :=
    hU.preimage (FiberBundle.continuous_proj E (TangentSpace I : M → Type _))
  have hw := hs.contMDiffOn_tangentMapWithin (m := ∞) (by simp) hU.uniqueMDiffOn
  have hlift : ContMDiff 𝓘(ℝ) (𝓡 3).tangent ∞ fun t => tangentMap I (𝓡 3) (invFun φ) (G t) :=
    fun t => ((hw.contMDiffAt (hV.mem_nhds (hb t))).comp t (hG t)).congr_of_eventuallyEq
      (.of_forall fun r => by
        simp only [comp_apply, tangentMap, tangentMapWithin, mfderivWithin_of_isOpen hU (hb r)])
  have hpair' : ContMDiff 𝓘(ℝ) 𝓘(ℝ, Space × Space) ∞ (fun t => ((tangentMap I (𝓡 3) (invFun φ)
      (G t)).1, (tangentMap I (𝓡 3) (invFun φ) (G t)).2) : ℝ → Space × Space) :=
    (contMDiff_tangentBundleModelSpaceHomeomorph (I := 𝓡 3) (n := ∞)).comp hlift
  have hpair := hpair'.contDiff
  refine ⟨fun t => (tangentMap I (𝓡 3) (invFun φ) (G t)).1,
    fun t => (tangentMap I (𝓡 3) (invFun φ) (G t)).2, contDiff_fst.comp hpair,
    contDiff_snd.comp hpair, fun t => ?_⟩
  have he : φ ∘ invFun φ =ᶠ[𝓝 (G t).proj] id := by
    filter_upwards [hU.mem_nhds (hb t)] with z hz using invFun_eq hz
  show G t = tangentMap (𝓡 3) I φ (tangentMap I (𝓡 3) (invFun φ) (G t))
  rw [← tangentMap_comp_at _ (hφ.2.1.mdifferentiableAt (by simp))
    ((hs.contMDiffAt (hU.mem_nhds (hb t))).mdifferentiableAt (by simp)), tangentMap,
    he.mfderiv_eq, he.self_of_nhds, mfderiv_id]
  rfl

/-- A link on pillows in disjoint balls is a product of trivial circles. -/
theorem mk_eq_pow_smul_empty_of_pillow [T2Space M] {ι : Type*} {β : ι → Space → M}
    (hβ : ∀ v, IsPositiveEmbedding o (β v)) {c r : ℝ} (hc : 0 < c)
    (hd : Pairwise fun v w => Disjoint (β v '' closedBall (pillowCentre c) r)
      (β w '' closedBall (pillowCentre c) r))
    {κ : ι → Type*} {θ : ∀ v, κ v → ℝ} (hsep : ∀ v, AreSeparated c (θ v))
    (L : FramedLink I M)
    (hon : ∀ z ∈ L.support, ∃ v q u, z = framed I (β v) (q, u) ∧ q ∈ ball (pillowCentre c) r ∧
      IsOnPillow c (θ v) q u) :
    SkeinModule.mk o R A L = (-((A : R) ^ 2 + (↑A⁻¹ : R) ^ 2)) ^ L.numComponents •
      SkeinModule.mk o R A (FramedLink.emptyLink I M) := by
  classical
  have hband : ∀ i t, L.band i t ∈ L.support := fun i t => mem_iUnion.2 ⟨i, t, rfl⟩
  -- each component stays in one ball
  have hone : ∀ i, ∃ v, ∀ t, L.curve i t ∈ β v '' ball (pillowCentre c) r := by
    intro i
    obtain ⟨v, q, u, hz, hq, -⟩ := hon _ (hband i 0)
    refine ⟨v, fun t => ?_⟩
    have hcont : Continuous (L.curve i) :=
      (FiberBundle.continuous_proj E (TangentSpace I : M → Type _)).comp
        (L.isFramedLinkBand.smooth i).continuous
    set U := β v '' ball (pillowCentre c) r
    set V := ⋃ w ∈ {w | w ≠ v}, β w '' ball (pillowCentre c) r
    have hopen : ∀ w, IsOpen (β w '' ball (pillowCentre c) r) := fun w =>
      (hβ w).1.isOpenMap _ isOpen_ball
    have hcov : ∀ s, L.curve i s ∈ U ∪ V := fun s => by
      obtain ⟨w, q', u', hz', hq', -⟩ := hon _ (hband i s)
      have : L.curve i s = β w q' := congrArg (·.proj) hz'
      rcases eq_or_ne w v with rfl | hw
      · exact .inl ⟨q', hq', this.symm⟩
      · exact .inr (mem_biUnion (show w ∈ {w | w ≠ v} from hw) ⟨q', hq', this.symm⟩)
    have hUV : Disjoint U V := disjoint_iUnion₂_right.2 fun w hw =>
      (hd (Ne.symm hw)).mono (image_mono ball_subset_closedBall) (image_mono ball_subset_closedBall)
    exact (isPreconnected_range hcont).subset_left_of_subset_union (hopen v)
      (isOpen_biUnion fun w _ => hopen w) hUV (range_subset_iff.2 hcov)
      ⟨_, ⟨0, rfl⟩, q, hq, (congrArg (·.proj) hz).symm⟩ ⟨t, rfl⟩
  choose v hv using hone
  have hcoord := fun i => (hβ (v i)).exists_framed_eq (L.isFramedLinkBand.smooth i)
    fun t => image_subset_range _ _ (hv i t)
  choose p u hp hu hpu using hcoord
  have hcurve : ∀ i t, L.curve i t = β (v i) (p i t) := fun i t => congrArg (·.proj) (hpu i t)
  have hball : ∀ i t, p i t ∈ ball (pillowCentre c) r := fun i t => by
    obtain ⟨q, hq, he⟩ := hv i t
    obtain rfl : q = p i t := (hβ (v i)).1.injective (he.trans (hcurve i t))
    exact hq
  have hpon : ∀ i t, IsOnPillow c (θ (v i)) (p i t) (u i t) := by
    intro i t
    obtain ⟨w, q, u', hz, hq, hon'⟩ := hon _ (hband i t)
    obtain rfl : w = v i := by
      by_contra hne
      exact (hd hne).le_bot ⟨⟨q, ball_subset_closedBall hq, (congrArg (·.proj) hz).symm⟩,
        p i t, ball_subset_closedBall (hball i t), (hcurve i t).symm⟩
    have heq : (⟨q, u'⟩ : TangentBundle (𝓡 3) Space) = ⟨p i t, u i t⟩ :=
      injective_tangentMap (hβ (v i)).1.injective
        (fun x => ((hβ (v i)).bijective_mfderiv x).injective) (hz.symm.trans (hpu i t))
    obtain ⟨rfl, hv'⟩ := TotalSpace.mk.inj heq
    obtain rfl := eq_of_heq hv'
    exact hon'
  refine mk_eq_pow_smul_empty_of_radial hβ hd L v hp hu hpu hball
    (fun i t => (hpon i t).ne_centre hc) ?_ ?_
  · intro i j hij a b l hl he
    have hl1 : l = 1 := (hpon i a).eq_one_of_ray hc (hsep _) (hij ▸ hpon j b) hl he
    subst hl1
    rw [one_smul] at he
    have : L.curve i a = L.curve j b := by
      rw [hcurve, hcurve, sub_left_injective he, hij]
    obtain ⟨rfl, k, hk⟩ := L.isFramedLinkBand.injective i j a b this
    exact ⟨rfl, k, hk⟩
  · intro i t s hs
    refine linearIndependent_of_isOnPillow hc (hsep _) ((hp i).differentiable (by simp) t) ?_
      (fun t' => ⟨_, hpon i t'⟩) (hpon i t) hs
    intro h0
    have hli := L.isFramedLinkBand.independent i t
    have hvel : curveVelocity I (fun s => (L.band i s).proj) t = 0 := by
      rw [show (fun s => (L.band i s).proj) = β (v i) ∘ p i from funext (hcurve i), curveVelocity,
        mfderiv_comp t ((hβ (v i)).2.1.mdifferentiableAt (by simp))
          (((hp i).differentiable (by simp) t).mdifferentiableAt), mfderiv_eq_fderiv]
      show mfderiv (𝓡 3) I (β (v i)) (p i t) (fderiv ℝ (p i) t 1) = 0
      rw [show fderiv ℝ (p i) t 1 = deriv (p i) t from rfl, h0]
      exact map_zero _
    exact hli.ne_zero 0 (by simpa using hvel)

end Canon.Skein
