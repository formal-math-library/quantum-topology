import Canon.Other.Proofs.Lemmas.Manifold.CutComplement
import Canon.Other.Proofs.Lemmas.Manifold.EdgeCollar.Strip
import Canon.Other.Proofs.Lemmas.Manifold.SurfaceGluing.Proper
import Canon.Other.Proofs.Lemmas.Skein.GoodPosition.Bands
import Mathlib.Topology.Metrizable.Urysohn

/-!
# Level bands along interior ideal arcs

An interior ideal arc is the zero line of a level band in any neighbourhood of it, so the cuts of a
surface are the zero lines of pairwise disjoint level bands.

## Main results

* `Canon.IdealArc.exists_levelBand`
* `Canon.SurfaceGluing.exists_levelBands`
-/

noncomputable section

open Set Function Topology
open scoped Manifold ContDiff

namespace Canon

open Skein

variable {S : MarkedSurface}

/-- An interior ideal arc is the zero line of a level band in any neighbourhood of it. -/
theorem IdealArc.exists_levelBand (a : IdealArc S) (ha : a.IsInterior) {W : Set S.punctured}
    (hW : IsOpen W) (haW : (Subtype.val : S.punctured → S.carrier) ⁻¹' a.inner ⊆ W) :
    ∃ B : LevelBand S.punctured, B.range ⊆ W ∧
      B.strip 0 0 = (Subtype.val : S.punctured → S.carrier) ⁻¹' a.inner := by
  obtain ⟨b, hb, hemb, hpos, hline, hrange, hm, hl, hr⟩ := a.exists_band ha
    (S.punctured.isOpen.isOpenEmbedding_subtypeVal.isOpenMap W hW)
    (fun x ⟨t, ht, e⟩ => ⟨⟨x, e ▸ a.notMem_marked t ht⟩, haW ⟨t, ht, e⟩, rfl⟩)
  let σ : (ℝ × ℝ) ≃L[ℝ] ℝ × ℝ := ContinuousLinearEquiv.prodComm ℝ ℝ ℝ
  let f : ℝ × ℝ → S.punctured := fun q => ⟨b q.swap, hm _⟩
  have hfc : ContMDiff 𝓘(ℝ, ℝ × ℝ) (𝓡∂ 2) ∞ f := fun q =>
    (ContMDiffAt.subtypeVal_comp_iff _ f q).1
      ((hb.comp σ.contDiff.contMDiff) q)
  have hbij : ∀ q, Bijective (mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡∂ 2) f q) := fun q => by
    set D : ℝ × ℝ →L[ℝ] EuclideanSpace ℝ (Fin 2) := mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡∂ 2) f q
    suffices hD : Injective D from
      ⟨hD, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (f := D.toLinearMap)
        (by simp)).1 hD⟩
    set A : ℝ × ℝ →L[ℝ] EuclideanSpace ℝ (Fin 2) := mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡∂ 2) b q.swap
    have hA : Injective A :=
      MarkedSurface.injective_of_isPositiveFrame (A := A.toLinearMap) (u := (1, 0)) (v := (0, 1))
        (fun z => ⟨z.1, z.2, by simp⟩) (hpos q.swap)
    have heq : mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡∂ 2) (Subtype.val ∘ f) q =
        A.comp (σ : ℝ × ℝ →L[ℝ] ℝ × ℝ) := by
      rw [show Subtype.val ∘ f = b ∘ σ from rfl,
        mfderiv_comp q ((hb _).mdifferentiableAt (by simp)) σ.differentiableAt.mdifferentiableAt,
        mfderiv_eq_fderiv, σ.fderiv]
      rfl
    intro v w h
    refine σ.injective (hA ?_)
    have h' : mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡∂ 2) (Subtype.val ∘ f) q v =
        mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡∂ 2) (Subtype.val ∘ f) q w := by
      rw [mfderiv_comp q ((contMDiff_subtype_val (n := ∞)).mdifferentiableAt (by simp))
        ((hfc q).mdifferentiableAt (by simp))]
      exact congrArg (mfderiv (𝓡∂ 2) (𝓡∂ 2) (Subtype.val : S.punctured → S.carrier) (f q)) h
    rw [heq] at h'
    exact h'
  let B : LevelBand S.punctured :=
    { toFun := f
      isOpenEmbedding := .of_comp _ S.punctured.isOpen.isOpenEmbedding_subtypeVal
        (hemb.comp σ.toHomeomorph.isOpenEmbedding)
      contMDiff := hfc
      bijective_mfderiv := hbij
      isClosed_strip := fun c d => by
        convert MarkedSurface.isClosed_preimage_image_of_tendsto hb.continuous a.zero_mem
          a.one_mem hl hr (A := univ ×ˢ Icc c d) (isClosed_univ.prod isClosed_Icc)
          (fun z hz => hz.2) using 1
        ext x
        exact ⟨fun ⟨q, hq, e⟩ => ⟨q.swap, ⟨trivial, hq.1⟩, congrArg Subtype.val e⟩,
          fun ⟨z, hz, e⟩ => ⟨z.swap, ⟨hz.2, trivial⟩, Subtype.ext e⟩⟩ }
  refine ⟨B, ?_, ?_⟩
  · rintro _ ⟨q, rfl⟩
    obtain ⟨w, hw, e⟩ := (hrange (mem_range_self q.swap)).1
    show f q ∈ W
    rwa [show f q = w from Subtype.ext e.symm]
  · ext x
    constructor
    · rintro ⟨⟨t, s⟩, ⟨ht, -⟩, rfl⟩
      obtain rfl : t = 0 := le_antisymm ht.2 ht.1
      exact ⟨_, ⟨Real.sigmoid_pos s, Real.sigmoid_lt_one s⟩, (hline s).symm⟩
    · rintro ⟨t, ht, e⟩
      refine ⟨(0, arcLogit t), ⟨⟨le_rfl, le_rfl⟩, trivial⟩, Subtype.ext ?_⟩
      show b (arcLogit t, 0) = _
      rw [hline, sigmoid_arcLogit ht, e]

/-- The cuts of a surface are the zero lines of pairwise disjoint level bands. -/
theorem SurfaceGluing.exists_levelBands (G : SurfaceGluing S) :
    ∃ b : Fin G.numCuts → LevelBand S.punctured, Pairwise (Disjoint on fun c => (b c).range) ∧
      ∀ c, (b c).strip 0 0 =
        (Subtype.val : S.punctured → S.carrier) ⁻¹' (G.cutArc c).inner := by
  have := S.secondCountableTopology_carrier
  let : MetricSpace S.carrier := TopologicalSpace.metrizableSpaceMetric S.carrier
  let A : Fin G.numCuts → Set S.punctured := fun c => Subtype.val ⁻¹' (G.cutArc c).inner
  have hA : ∀ c, IsClosed (A c) := fun c => G.isClosed_preimage_inner c
  have hd : ∀ c, Disjoint (A c) (⋃ d ∈ ({c}ᶜ : Set (Fin G.numCuts)), A d) := fun c =>
    disjoint_iUnion₂_right.2 fun d hd => (G.cutArc_disjoint (Ne.symm hd)).preimage _
  choose U V hU hV hAU hAV hUV using fun c =>
    normal_separation (hA c) ((toFinite _).isClosed_biUnion fun d _ => hA d) (hd c)
  let W : Fin G.numCuts → Set S.punctured := fun c =>
    U c ∩ ⋂ d ∈ ({c}ᶜ : Set (Fin G.numCuts)), V d
  have hW : ∀ c, IsOpen (W c) := fun c =>
    (hU c).inter ((toFinite _).isOpen_biInter fun d _ => hV d)
  have hAW : ∀ c, A c ⊆ W c := fun c x hx => ⟨hAU c hx, mem_iInter₂.2 fun d hd =>
    hAV d (mem_iUnion₂.2 ⟨c, Ne.symm hd, hx⟩)⟩
  choose b hb hzero using fun c =>
    (G.cutArc c).exists_levelBand (G.cutArc_isInterior c) (hW c) (hAW c)
  refine ⟨b, fun c d hcd => ?_, hzero⟩
  exact disjoint_left.2 fun x hc hd' =>
    (hUV d).notMem_of_mem_left (hb d hd').1 (mem_iInter₂.1 (hb c hc).2 d (Ne.symm hcd))

end Canon

end
