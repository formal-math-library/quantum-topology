import Canon.Other.Proofs.Lemmas.Skein.Homotopy.FramingChange
import Canon.Other.Proofs.Lemmas.Skein.ParallelCopies.Evaluation
import Canon.Other.Proofs.Skein.VerticalFraming

/-!
# Changing the heights of a vertically framed link

A vertically framed link may be moved to any smooth heights given as a function of its points,
as long as the order of the points over each point of the surface is kept: it stays isotopic to
itself and vertically framed.
-/

noncomputable section

open Set Filter Function Bundle
open scoped Manifold ContDiff Topology

namespace Canon

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {F : Type*} [TopologicalSpace F] [ChartedSpace H F] [IsManifold I ∞ F]

namespace FramedLink

variable {L : FramedLink (I.prod 𝓘(ℝ)) (F × openUnitInterval)}

/-- The projection of a vertically framed link is immersed. -/
lemma IsVerticallyFramed.curveVelocity_fst_ne_zero (hL : L.IsVerticallyFramed)
    (i : Fin L.numComponents) (t : ℝ) : curveVelocity I (fun u => (L.curve i u).1) t ≠ 0 := by
  intro h0
  obtain ⟨c, hc, hv⟩ := hL i t
  have hd : MDifferentiableAt 𝓘(ℝ) (I.prod 𝓘(ℝ)) (L.curve i) t :=
    ((Bundle.contMDiff_proj (IB := I.prod 𝓘(ℝ))
      (TangentSpace (I.prod 𝓘(ℝ)) : F × openUnitInterval → Type _)).comp
        (L.isFramedLinkBand.smooth i)).mdifferentiableAt (by simp)
  set V : E × ℝ := curveVelocity (I.prod 𝓘(ℝ)) (L.curve i) t
  have h1 : V.1 = 0 := by
    refine Eq.trans ?_ h0
    show _ = mfderiv 𝓘(ℝ) I (Prod.fst ∘ L.curve i) t (1 : ℝ)
    rw [mfderiv_comp t mdifferentiableAt_fst hd, mfderiv_fst]
    rfl
  have hli := LinearIndependent.pair_iff.1
    (show LinearIndependent ℝ (M := E × ℝ) ![V, ((0, c) : E × ℝ)] from hv ▸
      L.isFramedLinkBand.independent i t) c (-V.2) (by
        refine Prod.ext ?_ ?_
        · simp [h1]
        · simp [mul_comm])
  exact hc.ne' hli.1

/-- The lengths of the vertical framing vectors may be made equal by an isotopy. -/
lemma IsVerticallyFramed.exists_isIsotopic_const
    [FiniteDimensional ℝ E] (hL : L.IsVerticallyFramed) {μ : ℝ}
    (hμ : 0 < μ) :
    ∃ L' : FramedLink (I.prod 𝓘(ℝ)) (F × openUnitInterval), L.IsIsotopic L' ∧
      L'.image = L.image ∧ ∀ p ∈ L'.support, p.2 = ((0, μ) : E × ℝ) := by
  choose c hc hcv using hL
  have hsm : ∀ i, ContDiff ℝ ∞ (c i) := fun i => by
    have h := (contMDiff_snd_tangentBundle_modelSpace ℝ 𝓘(ℝ) (n := ∞)).comp
      (((contMDiff_subtype_val (n := ∞)).comp
        (contMDiff_snd : ContMDiff (I.prod 𝓘(ℝ)) 𝓘(ℝ) ∞
          (Prod.snd : F × openUnitInterval → openUnitInterval))).contMDiff_tangentMap
        (m := ∞) (by simp) |>.comp (L.isFramedLinkBand.smooth i))
    refine contMDiff_iff_contDiff.1 (h.congr fun t => ?_)
    show c i t = mfderiv (I.prod 𝓘(ℝ)) 𝓘(ℝ)
      (Subtype.val ∘ (Prod.snd : F × openUnitInterval → openUnitInterval)) (L.band i t).proj
      (L.band i t).2
    rw [mfderiv_comp _ ((contMDiff_subtype_val (n := ∞)).mdifferentiableAt (by simp))
      mdifferentiableAt_snd, mfderiv_opens_val, mfderiv_snd, hcv i t]
    rfl
  have hper : ∀ i, Periodic (c i) 1 := fun i t => by
    have h := congrArg (fun p : TangentBundle (I.prod 𝓘(ℝ)) (F × openUnitInterval) =>
      (Prod.snd : E × ℝ → ℝ) p.2) (L.isFramedLinkBand.periodic i t)
    simp only [hcv] at h
    exact h
  obtain ⟨L', hiso, e, he⟩ := L.exists_isIsotopic_rescale (ρ := fun i t => μ / c i t)
    (fun i => contDiff_const.div (hsm i) fun t => (hc i t).ne')
    (fun i t => by simp only [hper i t]) fun i t => div_pos hμ (hc i t)
  refine ⟨L', hiso, Set.ext fun x => ?_, fun p hp => ?_⟩
  · simp only [mem_image]
    constructor
    · rintro ⟨j, t, rfl⟩
      obtain ⟨i, rfl⟩ := e.surjective j
      exact ⟨i, t, by rw [he]⟩
    · rintro ⟨i, t, rfl⟩
      exact ⟨e i, t, by rw [he]⟩
  · obtain ⟨j, t, rfl⟩ := mem_iUnion.1 hp
    obtain ⟨i, rfl⟩ := e.surjective j
    rw [he]
    show (μ / c i t) • (L.band i t).2 = _
    rw [hcv]
    exact Prod.ext (smul_zero _) (div_mul_cancel₀ μ (hc i t).ne')

/-- Vertically framed links with the same points are isotopic. -/
theorem IsVerticallyFramed.isIsotopic_of_image_eq [FiniteDimensional ℝ E] [T2Space F]
    {L' : FramedLink (I.prod 𝓘(ℝ)) (F × openUnitInterval)} (hL : L.IsVerticallyFramed)
    (hL' : L'.IsVerticallyFramed) (h : L.image = L'.image) : L.IsIsotopic L' := by
  obtain ⟨K, hK, hKimg, hKfr⟩ := hL.exists_isIsotopic_const one_pos
  obtain ⟨K', hK', hKimg', hKfr'⟩ := hL'.exists_isIsotopic_const one_pos
  refine hK.trans _ _ _ (.trans _ _ _ (isIsotopic_of_support_eq ?_) (.symm _ _ hK'))
  have key : ∀ {J J' : FramedLink (I.prod 𝓘(ℝ)) (F × openUnitInterval)},
      (∀ p ∈ J.support, p.2 = ((0, 1) : E × ℝ)) → (∀ p ∈ J'.support, p.2 = ((0, 1) : E × ℝ)) →
      J.image = J'.image → J.support ⊆ J'.support := by
    intro J J' hJ hJ' he p hp
    obtain ⟨q, hq, hqp⟩ := he.subset (mem_image_of_mem TotalSpace.proj hp)
    rwa [show p = q from TotalSpace.ext hqp.symm (heq_of_eq ((hJ p hp).trans (hJ' q hq).symm))]
  have he : K.image = K'.image := hKimg.trans (h.trans hKimg'.symm)
  exact (key hKfr hKfr' he).antisymm (key hKfr' hKfr he.symm)

/-- A vertically framed link is isotopic to the vertically framed link over the same curves at
heights given by a smooth function of the point that keeps the order over each point of the
surface. -/
theorem IsVerticallyFramed.exists_isIsotopic_heights [FiniteDimensional ℝ E]
    (hL : L.IsVerticallyFramed) {η : F × openUnitInterval → openUnitInterval}
    (hη : ∀ x ∈ L.image, ContMDiffAt (I.prod 𝓘(ℝ)) 𝓘(ℝ) ∞ η x)
    (horder : ∀ x ∈ L.image, ∀ y ∈ L.image, x.1 = y.1 → x.2 < y.2 → η x < η y) :
    ∃ L' : FramedLink (I.prod 𝓘(ℝ)) (F × openUnitInterval), L.IsIsotopic L' ∧
      L'.IsVerticallyFramed ∧ L'.image = (fun x => (x.1, η x)) '' L.image := by
  obtain ⟨K, hK, hKimg, hKfr⟩ := hL.exists_isIsotopic_const one_pos
  rw [← hKimg] at hη horder ⊢
  have hKv : K.IsVerticallyFramed := fun i t =>
    ⟨1, one_pos, hKfr _ (mem_iUnion.2 ⟨i, t, rfl⟩)⟩
  suffices h : ∃ L' : FramedLink (I.prod 𝓘(ℝ)) (F × openUnitInterval), K.IsIsotopic L' ∧
      L'.IsVerticallyFramed ∧ L'.image = (fun x => (x.1, η x)) '' K.image from
    h.imp fun L' h' => ⟨hK.trans _ _ _ h'.1, h'.2⟩
  rename' L => L₀', K => L
  clear hKimg hK hL
  have hγ : ∀ i, ContMDiff 𝓘(ℝ) (I.prod 𝓘(ℝ)) ∞ (L.curve i) := fun i =>
    (Bundle.contMDiff_proj (IB := I.prod 𝓘(ℝ))
      (TangentSpace (I.prod 𝓘(ℝ)) : F × openUnitInterval → Type _)).comp
        (L.isFramedLinkBand.smooth i)
  let w : Fin L.numComponents → ℝ × ℝ → ℝ := fun i p =>
    (1 - Real.smoothTransition p.1) * (L.curve i p.2).2 +
      Real.smoothTransition p.1 * η (L.curve i p.2)
  have hwmem : ∀ i p, w i p ∈ Ioo (0 : ℝ) 1 := fun i p =>
    (convex_Ioo (0 : ℝ) 1) (L.curve i p.2).2.2 (η (L.curve i p.2)).2
      (sub_nonneg.2 (Real.smoothTransition.le_one _)) (Real.smoothTransition.nonneg _) (by ring)
  have hw : ∀ i, ContDiff ℝ ∞ (w i) := fun i => by
    have h1 : ContDiff ℝ ∞ fun u => ((L.curve i u).2 : ℝ) :=
      (contMDiff_subtype_val.comp (contMDiff_snd.comp (hγ i))).contDiff
    have h2 : ContDiff ℝ ∞ fun u => (η (L.curve i u) : ℝ) :=
      (contMDiff_subtype_val.comp fun u =>
        (hη _ (L.proj_band_mem_image i u)).comp u (hγ i u)).contDiff
    have hs : ContDiff ℝ ∞ fun p : ℝ × ℝ => Real.smoothTransition p.1 :=
      Real.smoothTransition.contDiff.comp contDiff_fst
    exact ((contDiff_const.sub hs).mul (h1.comp contDiff_snd)).add
      (hs.mul (h2.comp contDiff_snd))
  have hper : ∀ i (u : ℝ), L.curve i (u + 1) = L.curve i u := fun i u =>
    congrArg (fun p : TangentBundle (I.prod 𝓘(ℝ)) (F × openUnitInterval) => p.proj)
      (L.isFramedLinkBand.periodic i u)
  let Φ : Fin L.numComponents → ℝ × ℝ → TangentBundle (I.prod 𝓘(ℝ)) (F × openUnitInterval) :=
    fun i p => (equivTangentBundleProd I F 𝓘(ℝ) openUnitInterval).symm
      (⟨(L.curve i p.2).1, 0⟩, ⟨⟨w i p, hwmem i p⟩, (1 : ℝ)⟩)
  have hΦ : ∀ i, ContMDiff 𝓘(ℝ, ℝ × ℝ) (I.prod 𝓘(ℝ)).tangent ∞ (Φ i) := fun i =>
    contMDiff_equivTangentBundleProd_symm.comp
      (((Bundle.contMDiff_zeroSection ℝ (TangentSpace I : F → Type _)).comp
        ((contMDiff_fst.comp (hγ i)).comp
          (contDiff_snd.contMDiff : ContMDiff 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ) ∞ (Prod.snd : ℝ × ℝ → ℝ)))).prodMk
        (contMDiff_height_tangent (hw i) contDiff_const (hwmem i)))
  have hband : ∀ s, IsFramedLinkBand fun i t => Φ i (s, t) := fun s => by
    refine ⟨fun i => (hΦ i).comp (contDiff_prodMk_right s).contMDiff, fun i t => ?_,
      fun i j a b hab => ?_, fun i t => ?_⟩
    · have he : (⟨w i (s, t + 1), hwmem i (s, t + 1)⟩ : openUnitInterval) = ⟨w i (s, t), hwmem i _⟩
          :=
        Subtype.ext (by simp [w, hper])
      let g : F → openUnitInterval → TangentBundle (I.prod 𝓘(ℝ)) (F × openUnitInterval) :=
        fun x z => (equivTangentBundleProd I F 𝓘(ℝ) openUnitInterval).symm (⟨x, 0⟩, ⟨z, (1 : ℝ)⟩)
      show g _ _ = g _ _
      rw [hper, he]
    · have hp : (L.curve i a).1 = (L.curve j b).1 := (congrArg Prod.fst hab :)
      have hs : w i (s, a) = w j (s, b) :=
        congrArg (fun x => ((x : F × openUnitInterval).2 : ℝ)) hab
      have key : ∀ i j a b, (L.curve i a).1 = (L.curve j b).1 →
          (L.curve i a).2 < (L.curve j b).2 → w i (s, a) < w j (s, b) := by
        intro i j a b hp hlt
        have h2 : (η (L.curve i a) : ℝ) < η (L.curve j b) :=
          horder _ (L.proj_band_mem_image i a) _ (L.proj_band_mem_image j b) hp hlt
        have h0 := Real.smoothTransition.nonneg s
        have h1 := Real.smoothTransition.le_one s
        have hlt' : ((L.curve i a).2 : ℝ) < (L.curve j b).2 := hlt
        simp only [w]
        rcases h0.eq_or_lt with e | e
        · rw [← e]; linarith
        · nlinarith
      rcases lt_trichotomy (L.curve i a).2 (L.curve j b).2 with h | h | h
      · exact absurd hs (key i j a b hp h).ne
      · exact L.isFramedLinkBand.injective i j a b (Prod.ext hp h)
      · exact absurd hs (key j i b a hp.symm h).ne'
    · have hη' : ContMDiff 𝓘(ℝ) 𝓘(ℝ) ∞ fun u => (⟨w i (s, u), hwmem i (s, u)⟩ : openUnitInterval) :=
        Skein.contMDiff_iff_val.2 ((hw i).comp (contDiff_prodMk_right s)).contMDiff
      set W : ℝ := mfderiv 𝓘(ℝ) 𝓘(ℝ)
        (fun u => (⟨w i (s, u), hwmem i (s, u)⟩ : openUnitInterval)) t (1 : ℝ)
      have hv : curveVelocity (I.prod 𝓘(ℝ)) (fun u => (Φ i (s, u)).proj) t =
          ((curveVelocity I (fun u => (L.curve i u).1) t, W) : E × ℝ) := by
        show mfderiv 𝓘(ℝ) (I.prod 𝓘(ℝ))
          (fun u => ((L.curve i u).1, (⟨w i (s, u), hwmem i (s, u)⟩ : openUnitInterval))) t
            (1 : ℝ) = _
        exact (DFunLike.congr_fun (mfderiv_prodMk (f := fun u => (L.curve i u).1)
          (g := fun u => (⟨w i (s, u), hwmem i (s, u)⟩ : openUnitInterval))
          ((contMDiff_fst.comp (hγ i)).mdifferentiableAt (x := t) (by simp))
          (hη'.mdifferentiableAt (by simp))) (1 : ℝ)).trans rfl
      rw [hv]
      show LinearIndependent ℝ (M := E × ℝ) ![_, ((0 : E), (1 : ℝ))]
      rw [LinearIndependent.pair_iff]
      intro α β hαβ
      have h1 := congrArg Prod.fst hαβ
      have h2 := congrArg Prod.snd hαβ
      simp only [Prod.fst_add, Prod.smul_fst, smul_zero, add_zero] at h1
      simp only [Prod.snd_add, Prod.smul_snd, smul_eq_mul, Prod.snd_zero] at h2
      obtain rfl : α = 0 := (smul_eq_zero.1 h1).resolve_right
        (hKv.curveVelocity_fst_ne_zero i t)
      exact ⟨rfl, by simpa using h2⟩
  let L₀ : FramedLink (I.prod 𝓘(ℝ)) (F × openUnitInterval) := ⟨L.numComponents, _, hband 0⟩
  let L₁ : FramedLink (I.prod 𝓘(ℝ)) (F × openUnitInterval) := ⟨L.numComponents, _, hband 1⟩
  have h01 : L₀.IsIsotopic L₁ :=
    .rel _ _ ⟨Equiv.refl _, fun _ => false, Φ, hΦ, hband, fun _ _ => rfl, fun _ _ => rfl⟩
  refine ⟨L₁, .trans _ _ _ ?_ h01, fun i t => ⟨1, one_pos, rfl⟩, Set.ext fun x => ?_⟩
  · refine FramedLink.isIsotopic_of_band_eq (Equiv.refl _) fun i => funext fun t => ?_
    show (equivTangentBundleProd I F 𝓘(ℝ) openUnitInterval).symm _ = _
    have hw0 : (⟨w i (0, t), hwmem i (0, t)⟩ : openUnitInterval) = (L.curve i t).2 :=
      Subtype.ext (by simp [w])
    exact TotalSpace.ext (Prod.ext rfl hw0)
      (heq_of_eq (hKfr _ (mem_iUnion.2 ⟨i, t, rfl⟩)).symm)
  · have h1 : ∀ i t, (L₁.band i t).proj = ((L.curve i t).1, η (L.curve i t)) := fun i t =>
      Prod.ext rfl (Subtype.ext (show w i (1, t) = _ by simp [w]))
    simp only [Set.mem_image, mem_image]
    constructor
    · rintro ⟨i, t, rfl⟩
      exact ⟨_, ⟨i, t, rfl⟩, (h1 i t).symm⟩
    · rintro ⟨_, ⟨i, t, rfl⟩, rfl⟩
      exact ⟨i, t, h1 i t⟩

end FramedLink

end Canon
