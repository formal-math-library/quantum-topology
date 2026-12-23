import Canon.Other.Proofs.Lemmas.KnotPolynomial.ExteriorPairing.CoreExterior
import Canon.Other.Proofs.Lemmas.Skein.IsotopyFamily
import Canon.Other.Proofs.Lemmas.Skein.SkeinModule.OpenPieceLift
import Canon.Other.Proofs.Lemmas.Skein.RootOfUnity.StandardMoves

/-!
# Similarities of a thin tube

Near the core any turn along it combined with any similarity of the disc is the end of an isotopy
of the manifold that keeps the core, so links off the core are moved along by isotopies off it.
-/

noncomputable section

open Set Function Metric Filter Bundle
open scoped Manifold ContDiff Topology

namespace Canon.SolidTorus

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [T2Space M] [ChartedSpace H M] [IsManifold I ∞ M]
  {τ : Circle × ℂ → M}
  (hτ : ContMDiff ((𝓡 1).prod 𝓘(ℝ, ℂ)) I ∞ τ) (hi : Injective τ)
  (hb : ∀ p, Bijective (mfderiv ((𝓡 1).prod 𝓘(ℝ, ℂ)) I τ p)) (o : ManifoldOrientation I M)

include hτ hi hb o in
/-- Turning by `θ` along the core and multiplying by `c` across it carries links off the core to
isotopic ones, and the only points it carries into the scaled tube are those of the tube. -/
theorem exists_core_similarity (θ : ℝ) {c : ℂ} (hc : c ≠ 0) {R₀ : ℝ} (hR : 0 < R₀) :
    ∃ g : M → M,
      (∀ q v : ℝ × ℂ, ‖q.2‖ ≤ R₀ →
        tangentMap I I g (tangentMap ((𝓡 1).prod 𝓘(ℝ, ℂ)) I τ (coverPoint q v)) =
          tangentMap ((𝓡 1).prod 𝓘(ℝ, ℂ)) I τ
            (coverPoint (q.1 + θ, c * q.2) (v.1, c * v.2))) ∧
      (∀ x, g x ∈ τ '' (univ ×ˢ ball 0 (‖c‖ * R₀)) → x ∈ τ '' (univ ×ˢ ball 0 R₀)) ∧
      ∀ L : FramedLink I (coreComplement τ), ∃ L' : FramedLink I (coreComplement τ),
        L.IsIsotopic L' ∧
        tangentMap I I Subtype.val '' L'.support =
          tangentMap I I g '' (tangentMap I I Subtype.val '' L.support) := by
  obtain ⟨G, hG, hG0, hGe⟩ := exists_tubeMove_similarity θ (Complex.log c) (R₀ + 1)
  have hG1 : ∀ q : ℝ × ℂ, ‖q.2‖ ≤ R₀ + 1 → G 1 q = (q.1 + θ, c * q.2) := fun q hq => by
    rw [hGe 1 q hq]
    simp [Real.smoothTransition.one, Complex.exp_log hc]
  set g := fun s => tubeMove τ (G s) with hg
  refine ⟨g 1, fun q v hq => ?_, fun x hx => ?_, fun L => ?_⟩
  · rw [hg, tangentMap_tubeMove hτ hi hb hG, hG1 q (by linarith)]
    have he : G 1 =ᶠ[𝓝 q] fun p => (p.1 + θ, c * p.2) := by
      filter_upwards [(isOpen_lt (continuous_snd (X := ℝ) (Y := ℂ)).norm continuous_const).mem_nhds
        (show ‖q.2‖ < R₀ + 1 by linarith)] with p hp
      exact hG1 p (le_of_lt hp)
    have hd : HasFDerivAt (fun p : ℝ × ℂ => (p.1 + θ, c * p.2))
        ((ContinuousLinearMap.fst ℝ ℝ ℂ).prod (c • ContinuousLinearMap.snd ℝ ℝ ℂ)) q :=
      (hasFDerivAt_fst.add_const θ).prodMk (hasFDerivAt_snd.const_mul c)
    rw [he.fderiv_eq, hd.fderiv]
    rfl
  · obtain ⟨p, ⟨-, hp⟩, e⟩ := hx
    obtain ⟨q, rfl⟩ := surjective_cover p
    rw [mem_ball_zero_iff] at hp
    have hn : ‖q.2 / c‖ < R₀ := by
      rw [norm_div, div_lt_iff₀' (norm_pos_iff.2 hc)]
      exact hp
    refine ⟨cover (q.1 - θ, q.2 / c), ⟨mem_univ _, mem_ball_zero_iff.2 hn⟩,
      tubeMove_injective hi hG 1 ?_⟩
    refine (tubeMove_apply hi hG 1 _).trans (Eq.trans ?_ e)
    rw [hG1 _ (show ‖q.2 / c‖ ≤ R₀ + 1 by linarith)]
    simp [mul_div_cancel₀ _ hc]
  · have : Nonempty (coreComplement τ) :=
      ⟨⟨τ (1, 1), apply_mem_coreComplement hτ.continuous hi one_ne_zero⟩⟩
    have hd := fun p => ((o.isOrientationPreserving_restrict (coreComplement τ)) p).bijective
    set L₀ := L.map (contMDiff_subtype_val (n := ∞)) Subtype.val_injective
      (o.isOrientationPreserving_restrict (coreComplement τ)).injective_mfderiv
    have hfam := FramedLink.isSmoothFamily_map L₀ (g := g) (contMDiff_tubeMove hτ hi hb hG)
      (fun s => tubeMove_injective hi hG s) (fun s => injective_mfderiv_tubeMove hτ hi hb hG s)
    have hoff : ∀ s x, x ∈ coreComplement τ → g s x ∈ coreComplement τ := fun s x hx => by
      rw [mem_coreComplement hτ.continuous] at hx ⊢
      rintro ⟨u, hu⟩
      obtain ⟨t, rfl⟩ := Circle.exp_surjective u
      refine hx ⟨Circle.exp (t - Real.smoothTransition s * θ), tubeMove_injective hi hG s ?_⟩
      refine Eq.trans ?_ hu
      have h := tubeMove_apply hi hG s (t - Real.smoothTransition s * θ, (0 : ℂ))
      rw [hGe s _ (by simpa using by linarith)] at h
      simpa [cover] using h
    have hrange : ∀ i (q : ℝ × ℝ), (tangentMap I I (g q.1) (L₀.band i q.2)).proj ∈
        range (Subtype.val : coreComplement τ → M) := fun i q => by
      rw [Subtype.range_coe]
      exact hoff q.1 _ (L.band i q.2).proj.2
    obtain ⟨L', hL'⟩ := FramedLink.exists_map_eq_of_image_subset
      (j := (Subtype.val : coreComplement τ → M)) contMDiff_subtype_val Subtype.val_injective hd
      (hfam.member 1) fun x hx => by
        obtain ⟨i, t, rfl⟩ := FramedLink.mem_image.1 hx
        exact hrange i (1, t)
    have hsupp : ∀ s, (hfam.member s).support = tangentMap I I (g s) '' L₀.support := fun s => by
      simp only [FramedLink.support, FramedLink.IsSmoothFamily.member, image_iUnion, ← range_comp,
        comp_def]
    refine ⟨L', FramedLink.isIsotopic_of_family_in_range contMDiff_subtype_val
      Subtype.val_injective hd hfam hrange ?_ ?_, ?_⟩
    · rw [hsupp, show g 0 = id from tubeMove_eq_id hi hG hG0, tangentMap_id, image_id]
      exact (FramedLink.support_map _ _ _ _).symm
    · rw [← hL', FramedLink.support_map]
    · rw [← FramedLink.support_map L contMDiff_subtype_val Subtype.val_injective
        (o.isOrientationPreserving_restrict (coreComplement τ)).injective_mfderiv,
        ← FramedLink.support_map L' contMDiff_subtype_val Subtype.val_injective
        (o.isOrientationPreserving_restrict (coreComplement τ)).injective_mfderiv, hL', hsupp]

end Canon.SolidTorus

end
