import Canon.Other.Proofs.Lemmas.Skein.Encircling.BoxPieces
import Canon.Other.Proofs.Lemmas.Skein.Homotopy.SupportedIsotopy
import Canon.Other.Proofs.Lemmas.Skein.LineKink.Families

/-!
# Moving one strand of a link in a box

A link holds in a box a straight vertically framed strand along the second axis and other framed
points that miss it. Each member of a family of framed curves that are straight near the two faces
and miss the other points may take the place of the strand; whatever the parameter of the
component is, the links so obtained form a smooth family, so the first and last are isotopic.
-/

noncomputable section

open Set Function Filter Bundle
open scoped Manifold ContDiff Topology

namespace Canon.Skein.Encircling

open LineKink (Space framed axis IsLocalFamily axis_mem_modelBox axis_injective)

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] {φ : Space → M} {C : Set (TangentBundle I M)} {Q : Set (Space × Space)}
  {L L₀ L₁ : FramedLink I M} {β : ℝ × ℝ → Space × Space}

/-- The vertically framed axis. -/
def axisSet : Set (Space × Space) := range fun σ => (axis σ, vertical)

/-- The framed points of a member of a family. -/
def memberSet (β : ℝ × ℝ → Space × Space) (s : ℝ) : Set (Space × Space) :=
  range fun σ => β (s, σ)

/-- The open straight segment of the strand, in the manifold. -/
def segment (φ : Space → M) : Set M := (fun σ => φ (axis σ)) '' Ioo (-1) 1

variable (I) in
/-- A framed point on the segment is replaced by the point of the family at the same height. -/
def strandMap (φ : Space → M) (β : ℝ × ℝ → Space × Space) (s : ℝ) (z : TangentBundle I M) :
    TangentBundle I M :=
  open Classical in
  if z.proj ∈ segment φ then framed I φ (β (s, invFun φ z.proj 1)) else z

omit [IsManifold I ∞ M] in
lemma strandMap_of_eq (hφ : Injective φ) {σ : ℝ} (hσ : |σ| < 1) {z : TangentBundle I M}
    (e : z.proj = φ (axis σ)) (s : ℝ) : strandMap I φ β s z = framed I φ (β (s, σ)) := by
  rw [strandMap, if_pos ⟨σ, abs_lt.1 hσ, e.symm⟩, e, leftInverse_invFun hφ (axis σ)]
  simp [axis]

omit [IsManifold I ∞ M] in
lemma strandMap_of_notMem {z : TangentBundle I M} (h : z.proj ∉ segment φ) (s : ℝ) :
    strandMap I φ β s z = z := if_neg h

/-- A strand of a link in a box: the link holds the axis and a closed set of other framed points
that misses it. -/
structure IsStrand (φ : Space → M) (C : Set (TangentBundle I M)) (Q : Set (Space × Space))
    (L : FramedLink I M) : Prop where
  isOpenEmbedding : Topology.IsOpenEmbedding φ
  smooth : ContMDiff (𝓡 3) I ∞ φ
  bijective_mfderiv : ∀ p, Bijective (mfderiv (𝓡 3) I φ p)
  holds : HoldsInBox φ C (axisSet ∪ Q) L
  isClosed : IsClosed (Prod.fst '' Q)
  axis_notMem : ∀ σ, axis σ ∉ Prod.fst '' Q

namespace IsStrand

variable (hS : IsStrand φ C Q L)
include hS

lemma band_eq {i : Fin L.numComponents} {t σ : ℝ} (hσ : |σ| < 1)
    (e : L.curve i t = φ (axis σ)) : L.band i t = framed I φ (axis σ, vertical) := by
  obtain ⟨v, ⟨σ', hv⟩ | hv, hb⟩ := hS.holds.mem_of_proj hS.isOpenEmbedding.injective
    (mem_iUnion.2 ⟨i, t, rfl⟩) (axis_mem_modelBox.2 hσ) e
  · obtain ⟨-, rfl⟩ := Prod.ext_iff.1 hv
    exact hb
  · exact absurd ⟨_, hv, rfl⟩ (hS.axis_notMem σ)

lemma eq_axis {x : M} (hx : x ∈ L.image) {p : Space} (hp : p ∈ modelBox)
    (hP : p ∉ Prod.fst '' Q) (e : x = φ p) : ∃ σ, |σ| < 1 ∧ p = axis σ := by
  obtain ⟨z, hz, rfl⟩ := hx
  obtain ⟨v, ⟨σ, hv⟩ | hv, -⟩ := hS.holds.mem_of_proj hS.isOpenEmbedding.injective hz hp e
  · obtain ⟨rfl, -⟩ := Prod.ext_iff.1 hv
    exact ⟨σ, axis_mem_modelBox.1 hp, rfl⟩
  · exact absurd ⟨_, hv, rfl⟩ hP

/-- Near a parameter on the segment the component runs along it. -/
lemma eventually_axis {i : Fin L.numComponents} {t σ : ℝ} (hσ : |σ| < 1)
    (e : L.curve i t = φ (axis σ)) :
    ∀ᶠ u in 𝓝 t, |invFun φ (L.curve i u) 1| < 1 ∧
      L.curve i u = φ (axis (invFun φ (L.curve i u) 1)) := by
  have hU : IsOpen (φ '' (modelBox \ Prod.fst '' Q)) :=
    hS.isOpenEmbedding.isOpenMap _ (isOpen_modelBox.sdiff hS.isClosed)
  have hmem : L.curve i t ∈ φ '' (modelBox \ Prod.fst '' Q) :=
    ⟨axis σ, ⟨axis_mem_modelBox.2 hσ, hS.axis_notMem σ⟩, e.symm⟩
  filter_upwards [(L.contMDiff_curve i).continuous.continuousAt.preimage_mem_nhds
    (hU.mem_nhds hmem)] with u ⟨p, hp, hpe⟩
  obtain ⟨σ', hσ', rfl⟩ := hS.eq_axis (L.proj_band_mem_image i u) hp.1 hp.2 hpe.symm
  rw [← hpe, leftInverse_invFun hS.isOpenEmbedding.injective (axis σ')]
  simpa [axis] using hσ'

/-- The height along the segment is smooth. -/
lemma contDiffAt_height {i : Fin L.numComponents} {t σ : ℝ} (e : L.curve i t = φ (axis σ)) :
    ContDiffAt ℝ ∞ (fun u => invFun φ (L.curve i u) 1) t := by
  have h : ContMDiffAt 𝓘(ℝ) (𝓡 3) ∞ (fun u => invFun φ (L.curve i u)) t :=
    ((contMDiffAt_invFun hS.smooth hS.isOpenEmbedding (hS.bijective_mfderiv (axis σ))).comp_of_eq
      (L.contMDiff_curve i t) e)
  exact contDiffAt_euclidean.1 (contMDiffAt_iff_contDiffAt.1 h) 1

omit hS in
/-- The velocity of a curve that follows the axis. -/
lemma hasDerivAt_axis_comp {c : ℝ → ℝ} {t : ℝ} (hc : DifferentiableAt ℝ c t) :
    HasDerivAt (axis ∘ c) (deriv c t • axis 1) t :=
  (LineKink.hasDerivAt_axis (c t)).scomp t hc.hasDerivAt

variable [T2Space M]

/-- Away from the segment the replaced bands are those of the link. -/
lemma eventually_eq_band (hβ : IsLocalFamily β) {i : Fin L.numComponents} {p : ℝ × ℝ}
    (h : L.curve i p.2 ∉ segment φ) :
    ∀ᶠ q : ℝ × ℝ in 𝓝 p, strandMap I φ β q.1 (L.band i q.2) = L.band i q.2 := by
  have hK : IsClosed ((fun σ => φ (axis σ)) '' Icc (-(1 / 2)) (1 / 2)) :=
    (isCompact_Icc.image (hS.isOpenEmbedding.continuous.comp
      (continuous_iff_continuousAt.2 fun σ => (LineKink.hasDerivAt_axis σ).continuousAt))).isClosed
  have hnot : L.curve i p.2 ∉ (fun σ => φ (axis σ)) '' Icc (-(1 / 2)) (1 / 2) := fun hm => h
    (image_mono (Icc_subset_Ioo (by norm_num) (by norm_num)) hm)
  filter_upwards [(continuous_snd.tendsto p).eventually
    ((L.contMDiff_curve i).continuous.continuousAt.preimage_mem_nhds
      (hK.isOpen_compl.mem_nhds hnot))] with q hq
  by_cases hm : L.curve i q.2 ∈ segment φ
  · obtain ⟨σ, hσ, e⟩ := hm
    have hfar : 1 / 2 ≤ |σ| := by
      by_contra hlt
      exact hq ⟨σ, abs_le.1 (not_le.1 hlt).le, e⟩
    rw [strandMap_of_eq hS.isOpenEmbedding.injective (abs_lt.2 hσ) e.symm,
      hβ.standard _ _ hfar, hS.band_eq (abs_lt.2 hσ) e.symm]
  · exact strandMap_of_notMem hm _

lemma contMDiff_strandFamily (hβ : IsLocalFamily β) (i : Fin L.numComponents) :
    ContMDiff 𝓘(ℝ, ℝ × ℝ) I.tangent ∞ fun p : ℝ × ℝ => strandMap I φ β p.1 (L.band i p.2) := by
  intro p
  by_cases h : L.curve i p.2 ∈ segment φ
  · obtain ⟨σ, hσ, e⟩ := h
    have hσ' := abs_lt.2 hσ
    have hc : ContDiffAt ℝ ∞ (fun q : ℝ × ℝ => (q.1, invFun φ (L.curve i q.2) 1)) p :=
      contDiffAt_fst.prodMk ((hS.contDiffAt_height e.symm).comp p contDiffAt_snd)
    refine (((LineKink.contMDiff_framed hS.smooth).comp hβ.smooth.contMDiff).contMDiffAt.comp p
      hc.contMDiffAt).congr_of_eventuallyEq ?_
    filter_upwards [(continuous_snd.tendsto p).eventually (hS.eventually_axis hσ' e.symm)]
      with q hq
    exact strandMap_of_eq hS.isOpenEmbedding.injective hq.1 hq.2 _
  · exact ((L.isFramedLinkBand.smooth i).comp contDiff_snd.contMDiff p).congr_of_eventuallyEq
      (hS.eventually_eq_band hβ h)

lemma isFramedLinkBand_strandFamily (hβ : IsLocalFamily β)
    (hav : ∀ s σ, |σ| < 1 → (β (s, σ)).1 ∉ Prod.fst '' Q) (s : ℝ) :
    IsFramedLinkBand fun i t => strandMap I φ β s (L.band i t) := by
  have hinj := hS.isOpenEmbedding.injective
  refine ⟨fun i => (hS.contMDiff_strandFamily hβ i).comp
    (contDiff_const.prodMk contDiff_id).contMDiff, fun i t => ?_, fun i j a b e => ?_,
    fun i t => ?_⟩
  · simp only [L.isFramedLinkBand.periodic i t]
  · have out : ∀ σ, |σ| < 1 → ∀ j b, L.curve j b ∉ segment φ →
        φ (β (s, σ)).1 ≠ L.curve j b := fun σ hσ j b hn e' => by
      obtain ⟨σ', hσ', e''⟩ := hS.eq_axis (L.proj_band_mem_image j b)
        ((hβ.mem_box_iff s σ).2 hσ) (hav s σ hσ) e'.symm
      exact hn ⟨σ', abs_lt.1 hσ', (congrArg φ e'').symm.trans e'⟩
    by_cases ha : L.curve i a ∈ segment φ <;> by_cases hb : L.curve j b ∈ segment φ
    · obtain ⟨σ, hσ, ea⟩ := ha
      obtain ⟨τ, hτ, eb⟩ := hb
      rw [strandMap_of_eq hinj (abs_lt.2 hσ) ea.symm,
        strandMap_of_eq hinj (abs_lt.2 hτ) eb.symm] at e
      obtain rfl := hβ.injective s σ τ (hinj e)
      exact L.isFramedLinkBand.injective i j a b (ea.symm.trans eb)
    · obtain ⟨σ, hσ, ea⟩ := ha
      rw [strandMap_of_eq hinj (abs_lt.2 hσ) ea.symm, strandMap_of_notMem hb] at e
      exact absurd e (out σ (abs_lt.2 hσ) j b hb)
    · obtain ⟨τ, hτ, eb⟩ := hb
      rw [strandMap_of_notMem ha, strandMap_of_eq hinj (abs_lt.2 hτ) eb.symm] at e
      exact absurd e.symm (out τ (abs_lt.2 hτ) i a ha)
    · rw [strandMap_of_notMem ha, strandMap_of_notMem hb] at e
      exact L.isFramedLinkBand.injective i j a b e
  · by_cases h : L.curve i t ∈ segment φ
    · obtain ⟨σ, hσ, e⟩ := h
      have hσ' := abs_lt.2 hσ
      set c : ℝ → ℝ := fun u => invFun φ (L.curve i u) 1 with hc
      have hct : c t = σ := by
        simp only [hc]; rw [← e, leftInverse_invFun hinj (axis σ)]; simp [axis]
      have hcd : DifferentiableAt ℝ c t :=
        (hS.contDiffAt_height e.symm).differentiableAt (by simp)
      have hcurve : L.curve i =ᶠ[𝓝 t] φ ∘ (axis ∘ c) :=
        (hS.eventually_axis hσ' e.symm).mono fun u hu => hu.2
      have hne : deriv c t ≠ 0 := fun h0 => by
        apply L.curveVelocity_ne_zero i t
        have hax := hasDerivAt_axis_comp hcd
        rw [h0, zero_smul] at hax
        rw [curveVelocity, hcurve.mfderiv_eq, mfderiv_comp t (hS.smooth.mdifferentiableAt (by simp))
          hax.differentiableAt.mdifferentiableAt, mfderiv_eq_fderiv]
        show mfderiv (𝓡 3) I φ ((axis ∘ c) t) (fderiv ℝ (axis ∘ c) t 1) = 0
        rw [← deriv, hax.deriv]
        exact map_zero _
      have hev : (fun u => (strandMap I φ β s (L.band i u)).proj) =ᶠ[𝓝 t]
          φ ∘ fun u => (β (s, c u)).1 :=
        (hS.eventually_axis hσ' e.symm).mono fun u hu =>
          congrArg TotalSpace.proj (strandMap_of_eq hinj hu.1 hu.2 s)
      have hin : HasDerivAt (fun u => (β (s, u)).1) (deriv (fun u => (β (s, u)).1) σ) σ :=
        ((contDiff_fst.comp (hβ.smooth.comp (contDiff_const.prodMk contDiff_id))).differentiable
          (by simp) σ).hasDerivAt
      clear_value c
      subst hct
      have hd : HasDerivAt (fun u => (β (s, c u)).1)
          (deriv c t • deriv (fun u => (β (s, u)).1) (c t)) t :=
        hin.scomp t hcd.hasDerivAt
      rw [show curveVelocity I (fun u => (strandMap I φ β s (L.band i u)).proj) t =
        curveVelocity I (φ ∘ fun u => (β (s, c u)).1) t from
          DFunLike.congr_fun hev.mfderiv_eq (1 : ℝ), strandMap_of_eq hinj hσ' e.symm]
      have hli := LinearIndependent.pair_iff.1 (hβ.independent s (c t))
      exact LineKink.linearIndependent_framed hS.smooth
        (fun p => (hS.bijective_mfderiv p).injective) hd (v := (β (s, c t)).2) (by
          rw [LinearIndependent.pair_iff]
          intro x y hxy
          obtain ⟨h1, h2⟩ := hli (x * deriv c t) y (by rwa [mul_smul])
          exact ⟨(mul_eq_zero.1 h1).resolve_right hne, h2⟩)
    · have hev : (fun u => (strandMap I φ β s (L.band i u)).proj) =ᶠ[𝓝 t] L.curve i :=
        ((Continuous.tendsto (f := fun u : ℝ => (s, u)) (by fun_prop) t).eventually
          (hS.eventually_eq_band hβ (p := (s, t)) h)).mono fun u hu =>
            congrArg TotalSpace.proj hu
      rw [show curveVelocity I (fun u => (strandMap I φ β s (L.band i u)).proj) t =
        curveVelocity I (L.curve i) t from DFunLike.congr_fun hev.mfderiv_eq (1 : ℝ),
        strandMap_of_notMem h]
      exact L.isFramedLinkBand.independent i t

lemma isSmoothFamily_strandFamily (hβ : IsLocalFamily β)
    (hav : ∀ s σ, |σ| < 1 → (β (s, σ)).1 ∉ Prod.fst '' Q) :
    FramedLink.IsSmoothFamily fun i (p : ℝ × ℝ) => strandMap I φ β p.1 (L.band i p.2) :=
  ⟨hS.contMDiff_strandFamily hβ, hS.isFramedLinkBand_strandFamily hβ hav⟩

/-- The link with the strand replaced by a member holds that member in its place. -/
lemma holds_member (hβ : IsLocalFamily β) (hav : ∀ s σ, |σ| < 1 → (β (s, σ)).1 ∉ Prod.fst '' Q)
    (s : ℝ) : HoldsInBox φ C (memberSet β s ∪ Q)
      ((hS.isSmoothFamily_strandFamily hβ hav).member s) := by
  have hinj := hS.isOpenEmbedding.injective
  have hout : ∀ q ∈ inBox Q, φ q.1 ∉ segment φ := fun q hq => by
    rintro ⟨σ, -, e⟩
    exact hS.axis_notMem σ (hinj e ▸ mem_image_of_mem Prod.fst hq.1)
  refine ⟨hS.holds.1, ?_⟩
  ext z
  constructor
  · intro hz
    obtain ⟨i, t, rfl⟩ : ∃ i t, strandMap I φ β s (L.band i t) = z := by
      simpa [FramedLink.support, FramedLink.IsSmoothFamily.member] using hz
    by_cases h : L.curve i t ∈ segment φ
    · obtain ⟨σ, hσ, e⟩ := h
      rw [strandMap_of_eq hinj (abs_lt.2 hσ) e.symm]
      exact .inr ⟨_, ⟨.inl ⟨σ, rfl⟩, (hβ.mem_box_iff s σ).2 (abs_lt.2 hσ)⟩, rfl⟩
    · rw [strandMap_of_notMem h]
      rcases hS.holds.2.subset (mem_iUnion.2 ⟨i, t, rfl⟩) with hC | ⟨q, ⟨hq | hq, hb⟩, e⟩
      · exact .inl hC
      · obtain ⟨σ, rfl⟩ := hq
        exact absurd ⟨σ, abs_lt.1 (axis_mem_modelBox.1 hb), congrArg TotalSpace.proj e⟩ h
      · exact .inr ⟨q, ⟨.inr hq, hb⟩, e⟩
  · have keep : ∀ z ∈ L.support, z.proj ∉ segment φ →
        z ∈ ((hS.isSmoothFamily_strandFamily hβ hav).member s).support := fun z hz hn => by
      obtain ⟨i, t, rfl⟩ : ∃ i t, L.band i t = z := by simpa [FramedLink.support] using hz
      exact mem_iUnion.2 ⟨i, t, strandMap_of_notMem hn s⟩
    rintro (hC | ⟨q, ⟨⟨σ, rfl⟩ | hq, hb⟩, rfl⟩)
    · refine keep z (hS.holds.2.symm.subset (.inl hC)) fun ⟨σ, hσ, e⟩ => ?_
      exact hS.holds.1.notMem_of_mem_left (mem_image_of_mem _ hC)
        ⟨axis σ, axis_mem_modelBox.2 (abs_lt.2 hσ), e⟩
    · have hσ := (hβ.mem_box_iff s σ).1 hb
      obtain ⟨i, t, e⟩ : ∃ i t, L.band i t = framed I φ (axis σ, vertical) := by
        simpa [FramedLink.support] using
          hS.holds.framed_mem (.inl ⟨σ, rfl⟩) (axis_mem_modelBox.2 hσ)
      exact mem_iUnion.2 ⟨i, t, strandMap_of_eq hinj hσ (congrArg TotalSpace.proj e) s⟩
    · exact keep _ (hS.holds.framed_mem (.inr hq) hb) (hout q ⟨hq, hb⟩)

/-- Some link holds a given member in place of the strand. -/
lemma exists_holds_member (hβ : IsLocalFamily β)
    (hav : ∀ s σ, |σ| < 1 → (β (s, σ)).1 ∉ Prod.fst '' Q) (s : ℝ) :
    ∃ L', HoldsInBox φ C (memberSet β s ∪ Q) L' :=
  ⟨_, hS.holds_member hβ hav s⟩

/-- Links that hold the first and the last member of a family in place of the strand are
isotopic. -/
lemma isIsotopic (hβ : IsLocalFamily β) (hav : ∀ s σ, |σ| < 1 → (β (s, σ)).1 ∉ Prod.fst '' Q)
    (h₀ : HoldsInBox φ C (memberSet β 0 ∪ Q) L₀) (h₁ : HoldsInBox φ C (memberSet β 1 ∪ Q) L₁) :
    L₀.IsIsotopic L₁ :=
  (h₀.isIsotopic (hS.holds_member hβ hav 0) rfl).trans _ _ _
    ((hS.isSmoothFamily_strandFamily hβ hav).isIsotopic.trans _ _ _
      ((hS.holds_member hβ hav 1).isIsotopic h₁ rfl))

end IsStrand

end Canon.Skein.Encircling
