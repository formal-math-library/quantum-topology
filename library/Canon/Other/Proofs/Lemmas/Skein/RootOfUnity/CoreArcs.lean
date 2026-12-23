import Canon.Other.Proofs.Lemmas.KnotPolynomial.ExteriorPairing.CoreExterior
import Canon.Other.Proofs.Lemmas.Skein.FramedLink.ArcReplacement
import Canon.Other.Proofs.Lemmas.Skein.SkeinModule.OpenPieceLift
import Canon.Other.Proofs.Lemmas.Skein.RootOfUnity.TubeMoves

/-!
# Moving an arc of a link off the core

A smooth family of arcs that stays off the core of a tube and starts at the arc of a link off the
core gives an isotopy of links off the core. Arcs in a tube are given by curves and framings in
the cover of the open solid torus.
-/

noncomputable section

open Set Function Bundle
open scoped Manifold ContDiff

namespace Canon.SolidTorus

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [T2Space M] [ChartedSpace H M] [IsManifold I ∞ M]
  {o : ManifoldOrientation I M} {τ : Circle × ℂ → M}

variable (hτ : ContMDiff ((𝓡 1).prod 𝓘(ℝ, ℂ)) I ∞ τ)

omit [FiniteDimensional ℝ E] [I.Boundaryless] [T2Space M] in
include hτ in
/-- Smooth points and vectors of the cover give smooth framed points of the tube. -/
lemma contMDiffAt_tubePoint {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
    {X W : P → ℝ × ℂ} {p : P} (hX : ContDiffAt ℝ ∞ X p) (hW : ContDiffAt ℝ ∞ W p) :
    ContMDiffAt 𝓘(ℝ, P) I.tangent ∞
      (fun p => tangentMap ((𝓡 1).prod 𝓘(ℝ, ℂ)) I τ (coverPoint (X p) (W p))) p := by
  have h : ContMDiffAt 𝓘(ℝ, P) (𝓘(ℝ, ℝ × ℂ).prod 𝓘(ℝ, ℝ × ℂ)) ∞
      (fun p => ((X p, W p) : ModelProd (ℝ × ℂ) (ℝ × ℂ))) p :=
    hX.contMDiffAt.prodMk hW.contMDiffAt
  erw [chartedSpaceSelf_prod] at h
  exact ((hτ.contMDiff_tangentMap (by simp)).comp
    ((contMDiff_cover.contMDiff_tangentMap (by simp)).comp
      contMDiff_tangentBundleModelSpaceHomeomorph_symm)).contMDiffAt.comp p h

omit [FiniteDimensional ℝ E] [I.Boundaryless] [T2Space M] in
include hτ in
/-- A curve and an independent framing in the cover give a band in the tube. -/
lemma isBandAt_tubePoint (hb : ∀ p, Injective (mfderiv ((𝓡 1).prod 𝓘(ℝ, ℂ)) I τ p))
    {X W : ℝ → ℝ × ℂ} {t : ℝ} (hX : ContDiffAt ℝ ∞ X t) (hW : ContDiffAt ℝ ∞ W t)
    (h : LinearIndependent ℝ ![deriv X t, W t]) :
    IsBandAt (fun t => tangentMap ((𝓡 1).prod 𝓘(ℝ, ℂ)) I τ (coverPoint (X t) (W t))) t := by
  refine ⟨contMDiffAt_tubePoint hτ hX hW, ?_⟩
  set D := mfderiv 𝓘(ℝ, ℝ × ℂ) I (τ ∘ cover) (X t)
  have hD : Injective D := by
    show Injective (mfderiv 𝓘(ℝ, ℝ × ℂ) I (τ ∘ cover) (X t))
    rw [mfderiv_comp (X t) (hτ.mdifferentiableAt (by simp))
      (contMDiff_cover.mdifferentiableAt (by simp))]
    exact (hb _).comp (bijective_differential_cover _).injective
  have hv : curveVelocity I (fun u => τ (cover (X u))) t = D (deriv X t) := by
    show mfderiv 𝓘(ℝ, ℝ) I ((τ ∘ cover) ∘ X) t (1 : ℝ) = _
    rw [mfderiv_comp t ((hτ.comp contMDiff_cover).mdifferentiableAt (by simp))
      (hX.differentiableAt (by simp)).mdifferentiableAt, mfderiv_eq_fderiv]
    exact congrArg D (fderiv_apply_one_eq_deriv (𝕜 := ℝ) (f := X) (x := t))
  have hw : (tangentMap ((𝓡 1).prod 𝓘(ℝ, ℂ)) I τ (coverPoint (X t) (W t))).2 = D (W t) :=
    eq_of_heq (TotalSpace.mk.inj (tangentMap_coverPoint hτ (X t) (W t))).2
  show LinearIndependent ℝ (M := TangentSpace I (τ (cover (X t))))
    ![curveVelocity I (fun u => τ (cover (X u))) t,
      (tangentMap ((𝓡 1).prod 𝓘(ℝ, ℂ)) I τ (coverPoint (X t) (W t))).2]
  rw [hv, hw]
  have := h.map' D.toLinearMap (LinearMap.ker_eq_bot.2 hD)
  rwa [show (![D (deriv X t), D (W t)] : Fin 2 → TangentSpace I (τ (cover (X t)))) =
    D.toLinearMap ∘ ![deriv X t, W t] by funext j; fin_cases j <;> rfl]

/-- The last arc of a family off the core is held by a link off the core isotopic there to one
that holds the first. -/
theorem exists_isIsotopic_of_arcFamily [Nonempty (coreComplement τ)] {U : Set M}
    {C : Set (TangentBundle I M)} {R : ℝ} {P : ℝ × ℝ → TangentBundle I M}
    (hP : IsArcFamily U R P) (hoff : ∀ s, ∀ σ ∈ Ioo (-R) R, (P (s, σ)).proj ∈ coreComplement τ)
    {L : FramedLink I (coreComplement τ)}
    (hL : HoldsArc U C R (fun σ => P (0, σ)) (L.map contMDiff_subtype_val Subtype.val_injective
      (o.isOrientationPreserving_restrict (coreComplement τ)).injective_mfderiv)) :
    ∃ L' : FramedLink I (coreComplement τ), L.IsIsotopic L' ∧
      HoldsArc U C R (fun σ => P (1, σ)) (L'.map contMDiff_subtype_val Subtype.val_injective
        (o.isOrientationPreserving_restrict (coreComplement τ)).injective_mfderiv) := by
  have hd := fun p => ((o.isOrientationPreserving_restrict (coreComplement τ)) p).bijective
  have hinj := injective_tangentMap (I := I) (J := I) Subtype.val_injective
    (o.isOrientationPreserving_restrict (coreComplement τ)).injective_mfderiv
  obtain ⟨Φ, hΦ, hholds⟩ := hP.exists_isSmoothFamily hL
  have hrange : ∀ i q, (Φ i q).proj ∈ range (Subtype.val : coreComplement τ → M) := by
    intro i q
    rw [Subtype.range_coe]
    rcases (hholds q.1).2.subset (mem_iUnion.2 ⟨i, q.2, rfl⟩) with hC | ⟨σ, hσ, e⟩
    · obtain ⟨w, -, e⟩ := (FramedLink.support_map L contMDiff_subtype_val Subtype.val_injective
        (o.isOrientationPreserving_restrict (coreComplement τ)).injective_mfderiv).subset
          (hL.2.symm.subset (Or.inl hC))
      exact (congrArg TotalSpace.proj e) ▸ w.proj.2
    · exact (congrArg TotalSpace.proj e) ▸ hoff q.1 σ hσ
  obtain ⟨L', hL'⟩ := FramedLink.exists_map_eq_of_image_subset
    (j := (Subtype.val : coreComplement τ → M)) contMDiff_subtype_val Subtype.val_injective hd
    (hΦ.member 1) fun x hx => by
      obtain ⟨i, t, rfl⟩ := FramedLink.mem_image.1 hx
      exact hrange i (1, t)
  refine ⟨L', FramedLink.isIsotopic_of_family_in_range contMDiff_subtype_val
    Subtype.val_injective hd hΦ hrange ?_ ?_, hL' ▸ hholds 1⟩
  · rw [(hholds 0).2, ← hL.2, FramedLink.support_map]
  · rw [← hL', FramedLink.support_map]

end Canon.SolidTorus

end
