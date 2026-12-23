import Canon.Other.Proofs.Lemmas.Analysis.SmallDisplacement
import Canon.Other.Proofs.Lemmas.Manifold.Circle.Classification
import Canon.Other.Proofs.Lemmas.Manifold.Orientation.Family
import Canon.Other.Proofs.Lemmas.Manifold.Orientation.Local
import Canon.Other.Proofs.Lemmas.Manifold.Surface.Twists.PushForward
import Canon.Other.Proofs.Lemmas.Skein.MapIsotopy
import Canon.Other.Proofs.Lemmas.Skein.FramedLinkSupport
import Canon.Other.Proofs.Manifold.LensSpace.Orientation
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# Shifting the core of an embedded solid torus to a parallel

In an embedded solid torus every parallel close to the core is carried to the core by the end of an
isotopy of the manifold supported in a smaller closed solid torus. The end of such an isotopy
preserves orientations and moves every framed link to an isotopic one, by an isotopy that stays in
any given set containing the link and the support.
-/

noncomputable section

open Set Function Metric
open scoped Manifold ContDiff NNReal

namespace Canon

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] {U : Set M}
  {h : M → M}

namespace IsIsotopicToIdIn

omit [FiniteDimensional ℝ E] [IsManifold I ∞ M] in
/-- The end of an isotopy is injective. -/
lemma injective (hh : IsIsotopicToIdIn I U h) : Injective h := by
  obtain ⟨Φ, -, -, -, rfl, -⟩ := hh
  exact (Φ 1).injective

omit [FiniteDimensional ℝ E] [IsManifold I ∞ M] in
/-- Nothing outside the set is moved. -/
lemma apply_eq_self (hh : IsIsotopicToIdIn I U h) {x : M} (hx : x ∉ U) : h x = x := by
  obtain ⟨Φ, -, -, -, rfl, K, -, hK, hfix⟩ := hh
  exact hfix 1 x fun h => hx (hK h)

/-- The end of an isotopy preserves every orientation. -/
lemma isOrientationPreserving (hh : IsIsotopicToIdIn I U h) (o : ManifoldOrientation I M) :
    IsOrientationPreserving o o h := by
  obtain ⟨Φ, hΦ, -, h0, rfl, -⟩ := hh
  intro x
  have : IsManifold I 1 M := IsManifold.of_le (n := ∞) (by simp)
  refine preservesOrientation_family (f := fun p : ℝ × M => Φ p.1 p.2)
    (fun t => (hΦ.of_le (by simp)).contMDiffAt)
    (fun t => ((Φ t).mfderivToContinuousLinearEquiv (by simp) x).bijective) _ o ?_
  rw [show (fun z => Φ 0 z) = id from funext h0, h0]
  exact isOrientationPreserving_id o x

omit [FiniteDimensional ℝ E] in
/-- A link is moved to an isotopic one through links which lie in every set that contains the link
and the support. -/
lemma exists_family (hh : IsIsotopicToIdIn I U h) (L : FramedLink I M) {W : Set M} (hU : U ⊆ W)
    (hL : L.image ⊆ W) :
    ∃ Φ : Fin L.numComponents → ℝ × ℝ → TangentBundle I M,
      (∀ i, ContMDiff 𝓘(ℝ, ℝ × ℝ) I.tangent ∞ (Φ i)) ∧
      (∀ s, IsFramedLinkBand fun i t => Φ i (s, t)) ∧ (∀ i q, (Φ i q).proj ∈ W) ∧
      (∀ i t, Φ i (0, t) = L.band i t) ∧ ∀ i t, Φ i (1, t) = tangentMap I I h (L.band i t) := by
  obtain ⟨g, hg, -, h0, rfl, K, -, hK, hfix⟩ := hh
  refine ⟨fun i q => tangentMap I I (g q.1) (L.band i q.2), fun i => ?_, fun s =>
    L.isFramedLinkBand.map (g s).contMDiff (g s).injective
      (fun x => ((g s).mfderivToContinuousLinearEquiv (by simp) x).injective), fun i q => ?_,
    fun i t => ?_, fun i t => rfl⟩
  · exact (contMDiff_tangentMap_family (g := fun s => ⇑(g s)) hg).comp
      ((contDiff_fst.contMDiff).prodMk ((L.isFramedLinkBand.smooth i).comp contDiff_snd.contMDiff))
  · by_contra hne
    have e : g q.1 (g q.1 (L.band i q.2).proj) = g q.1 (L.band i q.2).proj :=
      hfix q.1 _ fun hk => hne (hU (hK hk))
    refine hne ?_
    show g q.1 (L.band i q.2).proj ∈ W
    rw [(g q.1).injective e]
    exact hL (L.proj_band_mem_image i q.2)
  · show tangentMap I I (⇑(g 0)) (L.band i t) = L.band i t
    rw [show (⇑(g 0) : M → M) = id from funext h0, tangentMap_id]
    rfl

omit [FiniteDimensional ℝ E] in
/-- A link is moved to an isotopic one. -/
lemma isIsotopic_map (hh : IsIsotopicToIdIn I U h) (L : FramedLink I M)
    (hm : ∀ x, Injective (mfderiv I I h x)) :
    L.IsIsotopic (L.map hh.contMDiff hh.injective hm) := by
  obtain ⟨Φ, h₁, h₂, -, h₄, h₅⟩ := hh.exists_family L (subset_univ U) (subset_univ _)
  exact .rel _ _ ⟨Equiv.refl _, fun _ => false, Φ, h₁, h₂, h₄, fun i t => by simp [h₅]; rfl⟩

end IsIsotopicToIdIn

namespace SolidTorus

variable [I.Boundaryless] [T2Space M] {e : Circle × ℂ → M}

omit [FiniteDimensional ℝ E] [IsManifold I ∞ M] in
/-- The parallels near the core of an embedded solid torus are carried to the core by isotopies
supported in a closed solid torus inside it. -/
theorem exists_coreShift (he : ContMDiff ((𝓡 1).prod 𝓘(ℝ, ℂ)) I ∞ e) (hei : Injective e)
    (hb : ∀ x, Bijective (mfderiv ((𝓡 1).prod 𝓘(ℝ, ℂ)) I e x)) :
    ∃ δ > (0 : ℝ), δ ≤ 1 / 8 ∧ ∀ c : ℂ, ‖c‖ < δ → ∃ g,
      IsIsotopicToIdIn I (e '' (univ ×ˢ closedBall 0 (1 / 4))) g ∧
        ∀ u, g (e (u, c)) = e (u, 0) := by
  let χ : ContDiffBump (0 : ℂ) := ⟨1 / 8, 1 / 4, by norm_num, by norm_num⟩
  obtain ⟨C₀, hC₀⟩ := ((χ.contDiff (n := ⊤)).continuous_fderiv
    (by simp)).bounded_above_of_compact_support (χ.hasCompactSupport.fderiv ℝ)
  have hC : 0 ≤ C₀ := (norm_nonneg _).trans (hC₀ 0)
  refine ⟨min (1 / 8) (1 / (2 * (C₀ + 1))), by positivity, min_le_left _ _, fun c hc => ?_⟩
  obtain ⟨hc1, hc2⟩ := lt_min_iff.1 hc
  set X : ℂ → ℂ := fun z => χ z • (-c)
  have hX : ContDiff ℝ ∞ X := χ.contDiff.smul contDiff_const
  have hsmall : ∀ z, ‖fderiv ℝ X z‖₊ ≤ 1 / 2 := fun z => by
    have h := ((χ.contDiff (n := ⊤)).differentiable (by simp) z).hasFDerivAt.smul_const (-c)
    rw [show fderiv ℝ X z = _ from h.fderiv]
    refine NNReal.coe_le_coe.1 ?_
    rw [coe_nnnorm]
    push_cast
    rw [ContinuousLinearMap.norm_smulRight_apply, norm_neg]
    calc ‖fderiv ℝ χ z‖ * ‖c‖ ≤ (C₀ + 1) * (1 / (2 * (C₀ + 1))) := by
          gcongr
          exact (hC₀ z).trans (le_add_of_nonneg_right zero_le_one)
      _ = 1 / 2 := by field_simp
  obtain ⟨T, V, hT, hV, hVT, hTV, h0, h1, hfix⟩ := exists_isotopy_of_small hX hsmall
  let P : ℝ × ℂ → M := e ∘ cover
  have hd : ∀ q, Bijective (mfderiv 𝓘(ℝ, ℝ × ℂ) I P q) := fun q => by
    rw [mfderiv_comp q (he.mdifferentiableAt (by simp))
      (contMDiff_cover.mdifferentiableAt (by simp))]
    exact (hb _).comp (bijective_differential_cover q)
  have hP : IsLocalDiffeomorph 𝓘(ℝ, ℝ × ℂ) I ∞ P :=
    isLocalDiffeomorph_of_bijective_mfderiv (he.comp contMDiff_cover) hd
  have himage : P '' (univ ×ˢ closedBall (0 : ℂ) (1 / 4)) =
      e '' (univ ×ˢ closedBall 0 (1 / 4)) := by
    rw [show P = e ∘ cover from rfl, image_comp,
      show cover = Prod.map Circle.exp id from rfl, prodMap_image_prod, image_id,
      image_univ, Circle.exp_surjective.range_eq]
  have hcompact : IsCompact (P '' (univ ×ˢ closedBall (0 : ℂ) (1 / 4))) := himage ▸
    (isCompact_univ.prod (isCompact_closedBall _ _)).image he.continuous
  have hlift : ∀ {S : ℝ → ℂ → ℂ} (t : ℝ) (a b : ℝ × ℂ), P a = P b →
      P (a.1, S t a.2) = P (b.1, S t b.2) := fun {S} t a b hab => by
    have h := hei hab
    simp only [cover, Prod.mk.injEq] at h
    simp [P, cover, h.1, h.2]
  refine ⟨_, (isIsotopicToIdIn_extendById hP hcompact (φ := fun t q => (q.1, T t q.2))
    (ψ := fun t q => (q.1, V t q.2))
    ((contDiff_fst.comp contDiff_snd).prodMk
      (hT.comp (contDiff_fst.prodMk (contDiff_snd.comp contDiff_snd))))
    ((contDiff_fst.comp contDiff_snd).prodMk
      (hV.comp (contDiff_fst.prodMk (contDiff_snd.comp contDiff_snd))))
    (fun t q => by simp [hVT]) (fun t q => by simp [hTV]) (fun q => by simp [h0])
    (hlift (S := T)) (hlift (S := V)) (fun t q hq => Prod.ext rfl (hfix t q.2 ?_))
    (U := e '' (univ ×ˢ closedBall 0 (1 / 4))) himage.le), fun u => ?_⟩
  · have hq2 : q.2 ∉ closedBall (0 : ℂ) (1 / 4) := fun h => hq ⟨mem_univ _, h⟩
    rw [mem_closedBall, not_le] at hq2
    simp [X, χ.zero_of_le_dist hq2.le]
  · obtain ⟨x, rfl⟩ := Circle.exp_surjective u
    rw [show e (Circle.exp x, c) = P (x, c) from rfl,
      extendById_apply_of_compatible (hlift (S := T))]
    show e (Circle.exp x, T 1 c) = _
    rw [h1, show X c = -c by
      simp [X, χ.one_of_mem_closedBall (mem_closedBall_zero_iff.2 hc1.le)], add_neg_cancel]

end SolidTorus

end Canon
