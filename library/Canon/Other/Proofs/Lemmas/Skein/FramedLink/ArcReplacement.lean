import Canon.Other.Proofs.Lemmas.Skein.Homotopy.BandPath
import Canon.Other.Proofs.Lemmas.Skein.IsotopyFamily
import Canon.Other.Proofs.Lemmas.Skein.FramedLink.LocalReparam

/-!
# Replacing one arc of a link

A link holds an arc in an open set when, outside the set, it is a fixed set of framed points and,
inside, that arc. Any arc with the same framed germs at the two ends that stays in the set may
take its place, and smooth families of such arcs give isotopies.

## Main definitions

* `Canon.HoldsArc`, `Canon.IsArc`, `Canon.IsArcFamily`

## Main results

* `Canon.IsArc.exists_holdsArc`, `Canon.IsArcFamily.exists_isSmoothFamily`,
  `Canon.IsArcFamily.isIsotopic`: replacement and isotopy.
-/

noncomputable section

open Set Filter Function Bundle
open scoped Manifold ContDiff Topology

namespace Canon

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M]

/-- Outside `U` the link consists of the framed points `C`; inside, of the arc `P` over the
parameters between `-R` and `R`. -/
def HoldsArc (U : Set M) (C : Set (TangentBundle I M)) (R : ℝ) (P : ℝ → TangentBundle I M)
    (L : FramedLink I M) : Prop :=
  Disjoint (TotalSpace.proj '' C) U ∧ L.support = C ∪ P '' Ioo (-R) R

/-- An arc of framed points in `U` over the parameters between `-R` and `R`, whose ends lie
outside. -/
structure IsArc (U : Set M) (R : ℝ) (P : ℝ → TangentBundle I M) : Prop where
  band : ∀ σ ∈ Ioo (-R) R, IsBandAt P σ
  continuous : Continuous fun σ => (P σ).proj
  mem : ∀ σ ∈ Ioo (-R) R, (P σ).proj ∈ U
  notMem : ∀ σ, |σ| = R → (P σ).proj ∉ U
  injOn : InjOn (fun σ => (P σ).proj) (Ioo (-R) R)

/-- A smooth family of arcs that is constant near the ends. -/
structure IsArcFamily (U : Set M) (R : ℝ) (P : ℝ × ℝ → TangentBundle I M) : Prop where
  smooth : ContMDiff 𝓘(ℝ, ℝ × ℝ) I.tangent ∞ P
  isArc : ∀ s, IsArc U R fun σ => P (s, σ)
  ends : ∀ s σ, R - 1 / 4 ≤ |σ| → P (s, σ) = P (0, σ)

variable {U : Set M} {C : Set (TangentBundle I M)} {R : ℝ} {P Q : ℝ → TangentBundle I M}
  {L L' : FramedLink I M}

open Classical in
/-- A framed point on the arc `P` is replaced by the point of `Q` at the same parameter. -/
def arcMap (R : ℝ) (P Q : ℝ → TangentBundle I M) (z : TangentBundle I M) : TangentBundle I M :=
  if z.proj ∈ (fun σ => (P σ).proj) '' Ioo (-R) R then
    Q (invFunOn (fun σ => (P σ).proj) (Ioo (-R) R) z.proj)
  else z

omit [IsManifold I ∞ M] in
lemma arcMap_of_notMem {z : TangentBundle I M}
    (h : z.proj ∉ (fun σ => (P σ).proj) '' Ioo (-R) R) : arcMap R P Q z = z := if_neg h

namespace HoldsArc

lemma band_mem (h : HoldsArc U C R P L) {i : Fin L.numComponents} {t : ℝ}
    (hU : L.curve i t ∈ U) : ∃ σ ∈ Ioo (-R) R, L.band i t = P σ := by
  rcases h.2.subset (mem_iUnion.2 ⟨i, t, rfl⟩) with hC | ⟨σ, hσ, e⟩
  · exact absurd hU (h.1.notMem_of_mem_left (mem_image_of_mem _ hC))
  · exact ⟨σ, hσ, e.symm⟩

lemma arc_mem (h : HoldsArc U C R P L) {σ : ℝ} (hσ : σ ∈ Ioo (-R) R) :
    ∃ i t, L.band i t = P σ := by
  simpa [FramedLink.support] using h.2.symm.subset (Or.inr (mem_image_of_mem P hσ))

/-- Two links that hold the same arc are isotopic. -/
lemma isIsotopic [T2Space M] (h : HoldsArc U C R P L) (h' : HoldsArc U C R Q L')
    (e : ∀ σ ∈ Ioo (-R) R, P σ = Q σ) : L.IsIsotopic L' :=
  FramedLink.isIsotopic_of_support_eq (by rw [h.2, h'.2, image_congr e])

end HoldsArc

namespace IsArc

variable (hP : IsArc U R P)
include hP

lemma invFunOn_apply {σ : ℝ} (hσ : σ ∈ Ioo (-R) R) :
    invFunOn (fun u => (P u).proj) (Ioo (-R) R) (P σ).proj = σ :=
  have hm : ∃ u ∈ Ioo (-R) R, (P u).proj = (P σ).proj := ⟨σ, hσ, rfl⟩
  hP.injOn (invFunOn_mem hm) hσ (invFunOn_eq hm)

lemma arcMap_apply {σ : ℝ} (hσ : σ ∈ Ioo (-R) R) {z : TangentBundle I M}
    (e : z.proj = (P σ).proj) : arcMap R P Q z = Q σ := by
  rw [arcMap, if_pos ⟨σ, hσ, e.symm⟩, e, hP.invFunOn_apply hσ]

variable [T2Space M]

/-- Where a component runs along the arc it is a regular change of its parameter. -/
lemma exists_param (h : HoldsArc U C R P L) {i : Fin L.numComponents} {t σ : ℝ}
    (hσ : σ ∈ Ioo (-R) R) (e : L.curve i t = (P σ).proj) :
    ∃ u : ℝ → ℝ, ContDiffAt ℝ ∞ u t ∧ deriv u t ≠ 0 ∧ u t = σ ∧
      ∀ᶠ x in 𝓝 t, u x ∈ Ioo (-R) R ∧ L.curve i x = (P (u x)).proj := by
  have hb := hP.band σ hσ
  obtain ⟨j, v, hv, hv0, hev⟩ := L.exists_local_reparam (c := fun x => (P x).proj) (t := σ)
    (((Bundle.contMDiff_proj (IB := I) (TangentSpace I : M → Type _)) _).comp σ hb.smooth)
    (fun h0 => by
      have := (LinearIndependent.pair_iff.1 hb.independent) 1 0
      simp [h0] at this) (by
      filter_upwards [Ioo_mem_nhds hσ.1 hσ.2] with x hx
      obtain ⟨k, w, hw⟩ := h.arc_mem hx
      exact FramedLink.mem_image.2 ⟨k, w, congrArg TotalSpace.proj hw⟩)
  obtain ⟨rfl, k, hk⟩ := L.isFramedLinkBand.injective i j t (v σ)
    (e.trans hev.self_of_nhds.symm)
  -- the local inverse of the parameter, moved by the period
  have hd : HasDerivAt v (deriv v σ) σ := (hv.differentiableAt (by simp)).hasDerivAt
  have hf : HasFDerivAt v ((ContinuousLinearEquiv.unitsEquivAut ℝ (Units.mk0 _ hv0) : ℝ ≃L[ℝ] ℝ) :
      ℝ →L[ℝ] ℝ) σ := by
    refine hd.hasFDerivAt.congr_fderiv ?_
    ext; simp
  have hn : (∞ : WithTop ℕ∞) ≠ 0 := by simp
  set g := hv.localInverse hf hn
  have hg : ContDiffAt ℝ ∞ g (v σ) := hv.to_localInverse hf hn
  have hgσ : g (v σ) = σ := hv.localInverse_apply_image hf hn
  have hgr : ∀ᶠ y in 𝓝 (v σ), v (g y) = y :=
    (hv.hasStrictFDerivAt' hf hn).eventually_right_inverse
  have hshift : Tendsto (fun x : ℝ => x + k) (𝓝 t) (𝓝 (v σ)) := by
    rw [hk]; exact (continuous_id.add continuous_const).tendsto t
  refine ⟨fun x => g (x + k), ?_, ?_, (congrArg g hk).symm.trans hgσ, ?_⟩
  · exact (hk ▸ hg).comp t (contDiffAt_id.add contDiffAt_const)
  · rw [deriv_comp_add_const, ← hk]
    intro h0
    have hd' : HasDerivAt v (deriv v σ) (g (v σ)) := by rwa [hgσ]
    have h1 : HasDerivAt (v ∘ g) (deriv v σ * deriv g (v σ)) (v σ) :=
      hd'.comp (v σ) (hg.differentiableAt (by simp)).hasDerivAt
    rw [h0, mul_zero] at h1
    exact zero_ne_one (h1.unique ((hasDerivAt_id (v σ)).congr_of_eventuallyEq hgr))
  · have hgt : Tendsto (fun x => g (x + k)) (𝓝 t) (𝓝 σ) :=
      (hgσ ▸ hg.continuousAt.tendsto).comp hshift
    filter_upwards [hgt.eventually hev, hgt.eventually (Ioo_mem_nhds hσ.1 hσ.2),
      hshift.eventually hgr] with x h1 h2 h3
    refine ⟨h2, ?_⟩
    rw [← h1, h3]
    simpa using ((L.periodic_curve i).int_mul k x).symm

/-- Away from the arc only parameters near its ends are met. -/
lemma eventually_arcMap_eq (h : HoldsArc U C R P L) {i : Fin L.numComponents} {t : ℝ}
    (ht : L.curve i t ∉ (fun σ => (P σ).proj) '' Ioo (-R) R) :
    ∀ᶠ x in 𝓝 t, ∀ Q : ℝ → TangentBundle I M, (∀ σ, R - 1 / 4 ≤ |σ| → Q σ = P σ) →
      arcMap R P Q (L.band i x) = L.band i x := by
  have hK : IsClosed ((fun σ => (P σ).proj) '' Icc (-R + 1 / 4) (R - 1 / 4)) :=
    (isCompact_Icc.image hP.continuous).isClosed
  have hnot : L.curve i t ∉ (fun σ => (P σ).proj) '' Icc (-R + 1 / 4) (R - 1 / 4) := fun hm =>
    ht (image_mono (Icc_subset_Ioo (by linarith) (by linarith)) hm)
  filter_upwards [(L.contMDiff_curve i).continuous.continuousAt.preimage_mem_nhds
    (hK.isOpen_compl.mem_nhds hnot)] with x hx Q hQ
  by_cases hm : L.curve i x ∈ (fun σ => (P σ).proj) '' Ioo (-R) R
  · obtain ⟨σ, hσ, e⟩ := hm
    have hfar : R - 1 / 4 ≤ |σ| := by
      by_contra hlt
      obtain ⟨h1, h2⟩ := abs_lt.1 (not_le.1 hlt)
      exact hx ⟨σ, ⟨by linarith, h2.le⟩, e⟩
    obtain ⟨k, w, hw⟩ := h.arc_mem hσ
    rw [hP.arcMap_apply hσ e.symm, hQ σ hfar, ← hw]
    exact (L.eq_band_of_mem_support (mem_iUnion.2 ⟨k, w, rfl⟩)
      ((congrArg TotalSpace.proj hw).trans e)).symm ▸ rfl
  · exact arcMap_of_notMem hm

variable (hQ : IsArc U R Q)
include hQ

lemma isBandAt_arcMap (h : HoldsArc U C R P L)
    (hend : ∀ σ, R - 1 / 4 ≤ |σ| → Q σ = P σ) (i : Fin L.numComponents) (t : ℝ) :
    IsBandAt (fun x => arcMap R P Q (L.band i x)) t := by
  by_cases ht : L.curve i t ∈ (fun σ => (P σ).proj) '' Ioo (-R) R
  · obtain ⟨σ, hσ, e⟩ := ht
    obtain ⟨u, hu, hu0, hut, hev⟩ := hP.exists_param h hσ e.symm
    refine IsBandAt.congr (IsBandAt.comp (P := Q) (hut ▸ hQ.band σ hσ) hu hu0) ?_
    filter_upwards [hev] with x hx
    exact hP.arcMap_apply hx.1 hx.2
  · refine (L.isFramedLinkBand.isBandAt i t).congr ?_
    filter_upwards [hP.eventually_arcMap_eq h ht] with x hx
    exact hx Q hend

lemma isFramedLinkBand_arcMap (h : HoldsArc U C R P L)
    (hend : ∀ σ, R - 1 / 4 ≤ |σ| → Q σ = P σ) :
    IsFramedLinkBand fun i t => arcMap R P Q (L.band i t) := by
  refine ⟨fun i t => (hP.isBandAt_arcMap hQ h hend i t).smooth,
    fun i t => congrArg (arcMap R P Q) (L.isFramedLinkBand.periodic i t), fun i j a b e => ?_,
    fun i t => (hP.isBandAt_arcMap hQ h hend i t).independent⟩
  have out : ∀ σ ∈ Ioo (-R) R, ∀ j b,
      L.curve j b ∉ (fun σ => (P σ).proj) '' Ioo (-R) R → (Q σ).proj ≠ L.curve j b :=
    fun σ hσ j b hn e => by
      obtain ⟨σ', hσ', e'⟩ := h.band_mem (e ▸ hQ.mem σ hσ)
      exact hn ⟨σ', hσ', (congrArg TotalSpace.proj e').symm⟩
  by_cases ha : L.curve i a ∈ (fun σ => (P σ).proj) '' Ioo (-R) R <;>
    by_cases hb : L.curve j b ∈ (fun σ => (P σ).proj) '' Ioo (-R) R
  · obtain ⟨σ, hσ, ea⟩ := ha
    obtain ⟨τ, hτ, eb⟩ := hb
    rw [hP.arcMap_apply hσ ea.symm, hP.arcMap_apply hτ eb.symm] at e
    obtain rfl := hQ.injOn hσ hτ e
    exact L.isFramedLinkBand.injective i j a b (ea.symm.trans eb)
  · obtain ⟨σ, hσ, ea⟩ := ha
    rw [hP.arcMap_apply hσ ea.symm, arcMap_of_notMem hb] at e
    exact absurd e (out σ hσ j b hb)
  · obtain ⟨τ, hτ, eb⟩ := hb
    rw [arcMap_of_notMem ha, hP.arcMap_apply hτ eb.symm] at e
    exact absurd e.symm (out τ hτ i a ha)
  · rw [arcMap_of_notMem ha, arcMap_of_notMem hb] at e
    exact L.isFramedLinkBand.injective i j a b e

/-- An arc with the same germs at the ends may take the place of the arc of a link. -/
theorem holdsArc_arcMap (h : HoldsArc U C R P L)
    (hend : ∀ σ, R - 1 / 4 ≤ |σ| → Q σ = P σ) :
    HoldsArc U C R Q ⟨_, _, hP.isFramedLinkBand_arcMap hQ h hend⟩ := by
  refine ⟨h.1, ?_⟩
  ext z
  constructor
  · intro hz
    obtain ⟨i, t, rfl⟩ : ∃ i t, arcMap R P Q (L.band i t) = z := by
      simpa [FramedLink.support] using hz
    by_cases ht : (L.band i t).proj ∈ (fun σ => (P σ).proj) '' Ioo (-R) R
    · obtain ⟨σ, hσ, e⟩ := ht
      exact .inr ⟨σ, hσ, (hP.arcMap_apply hσ e.symm).symm⟩
    · rw [arcMap_of_notMem ht]
      rcases h.2.subset (mem_iUnion.2 ⟨i, t, rfl⟩) with hC | ⟨σ, hσ, e⟩
      · exact .inl hC
      · exact absurd ⟨σ, hσ, congrArg TotalSpace.proj e⟩ ht
  · rintro (hC | ⟨σ, hσ, rfl⟩)
    · obtain ⟨i, t, rfl⟩ : ∃ i t, L.band i t = z := by
        simpa [FramedLink.support] using h.2.symm.subset (Or.inl hC)
      refine mem_iUnion.2 ⟨i, t, arcMap_of_notMem ?_⟩
      rintro ⟨σ, hσ, e⟩
      exact h.1.notMem_of_mem_left (mem_image_of_mem _ hC) (e ▸ hP.mem σ hσ)
    · obtain ⟨i, t, e⟩ := h.arc_mem hσ
      exact mem_iUnion.2 ⟨i, t, hP.arcMap_apply hσ (congrArg TotalSpace.proj e)⟩

/-- Some link holds a given arc in place of the arc of a link. -/
theorem exists_holdsArc (h : HoldsArc U C R P L)
    (hend : ∀ σ, R - 1 / 4 ≤ |σ| → Q σ = P σ) :
    ∃ L' : FramedLink I M, HoldsArc U C R Q L' :=
  ⟨_, hP.holdsArc_arcMap hQ h hend⟩

end IsArc

/-- A link that holds the first arc of a family has a smooth family of links that hold the arcs
in turn. -/
theorem IsArcFamily.exists_isSmoothFamily [T2Space M] {P : ℝ × ℝ → TangentBundle I M}
    (hP : IsArcFamily U R P) (h₀ : HoldsArc U C R (fun σ => P (0, σ)) L) :
    ∃ (Φ : Fin L.numComponents → ℝ × ℝ → TangentBundle I M)
      (hΦ : FramedLink.IsSmoothFamily Φ),
      ∀ s, HoldsArc U C R (fun σ => P (s, σ)) (hΦ.member s) := by
  have hP₀ := hP.isArc 0
  let Φ : Fin L.numComponents → ℝ × ℝ → TangentBundle I M := fun i p =>
    arcMap R (fun σ => P (0, σ)) (fun σ => P (p.1, σ)) (L.band i p.2)
  have hfam : FramedLink.IsSmoothFamily Φ := by
    refine ⟨fun i p => ?_,
      fun s => hP₀.isFramedLinkBand_arcMap (hP.isArc s) h₀ fun σ hσ => hP.ends s σ hσ⟩
    by_cases ht : L.curve i p.2 ∈ (fun σ => (P (0, σ)).proj) '' Ioo (-R) R
    · obtain ⟨σ, hσ, e⟩ := ht
      obtain ⟨u, hu, -, -, hev⟩ := hP₀.exists_param h₀ hσ e.symm
      have hc : ContDiffAt ℝ ∞ (fun q : ℝ × ℝ => (q.1, u q.2)) p :=
        contDiffAt_fst.prodMk (hu.comp p contDiffAt_snd)
      refine (hP.smooth.contMDiffAt.comp p hc.contMDiffAt).congr_of_eventuallyEq ?_
      filter_upwards [(continuous_snd.tendsto p).eventually hev] with q hq
      exact hP₀.arcMap_apply hq.1 hq.2
    · refine ((L.isFramedLinkBand.smooth i).comp contDiff_snd.contMDiff
        p).congr_of_eventuallyEq ?_
      filter_upwards [(continuous_snd.tendsto p).eventually (hP₀.eventually_arcMap_eq h₀ ht)]
        with q hq
      exact hq _ fun σ hσ => hP.ends q.1 σ hσ
  have hholds : ∀ s, HoldsArc U C R (fun σ => P (s, σ)) (hfam.member s) := fun s =>
    hP₀.holdsArc_arcMap (hP.isArc s) h₀ fun σ hσ => hP.ends s σ hσ
  exact ⟨Φ, hfam, hholds⟩

/-- Links that hold the first and the last arc of a family are isotopic. -/
theorem IsArcFamily.isIsotopic [T2Space M] {P : ℝ × ℝ → TangentBundle I M}
    (hP : IsArcFamily U R P) (h₀ : HoldsArc U C R (fun σ => P (0, σ)) L)
    (h₁ : HoldsArc U C R (fun σ => P (1, σ)) L') : L.IsIsotopic L' := by
  obtain ⟨Φ, hfam, hholds⟩ := hP.exists_isSmoothFamily h₀
  exact ((h₀.isIsotopic (hholds 0) fun _ _ => rfl).trans _ _ _ hfam.isIsotopic).trans _ _ _
    ((hholds 1).isIsotopic h₁ fun _ _ => rfl)

end Canon
