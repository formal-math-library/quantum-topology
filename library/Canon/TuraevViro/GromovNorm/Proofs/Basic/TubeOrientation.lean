/-
Orienting smooth tubes without changing the framed cores.
-/
import Canon.Bridge.Proofs.TuraevViro.CoreOrientation
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.SeifertTubeExists
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.DehnFilling
import Canon.Other.Proofs.Lemmas.TQFT.TubeExterior.StraightCores

/-!
# Framed tubes with given framed cores

Conjugating the disc of a tube where the orientation needs it keeps the straight framing of its
core.

## Main results

* `Canon.contMDiff_linkTubeCover`
* `Canon.exists_isFramedLinkTubes_band_eq`
-/

noncomputable section

open Set Function Topology
open scoped Manifold ContDiff

namespace Canon

/-- The cover of the open solid torus with period one is smooth. -/
theorem contMDiff_linkTubeCover :
    ContMDiff 𝓘(ℝ, ℝ × ℂ) ((𝓡 1).prod 𝓘(ℝ, ℂ)) ∞ Link.tubeCover :=
  (contMDiff_circleExp.comp (contDiff_const.mul contDiff_fst).contMDiff).prodMk
    contDiff_snd.contMDiff

variable {X : Type*} [TopologicalSpace X] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) X]
  [IsManifold (𝓡 3) ∞ X] {k : ℕ} {τ : Fin k → Circle × ℂ → X}

/-- Disjoint smooth tubes become framed tubes of an oriented 3-manifold with the same images of
all discs about zero and the same straight framed cores. -/
theorem exists_isFramedLinkTubes_band_eq (o : ManifoldOrientation (𝓡 3) X)
    (he : ∀ i, IsOpenEmbedding (τ i))
    (hl : ∀ i, IsLocalDiffeomorph ((𝓡 1).prod 𝓘(ℝ, ℂ)) (𝓡 3) ∞ (τ i))
    (hd : Pairwise fun i j => Disjoint (range (τ i)) (range (τ j))) :
    ∃ t : Fin k → Circle × ℂ → X, IsFramedLinkTubes o t ∧
      (∀ i (P : ℝ → Prop), t i '' {p | P ‖p.2‖} = τ i '' {p | P ‖p.2‖}) ∧
      ∀ i u, tangentMap 𝓘(ℝ, ℝ × ℂ) (𝓡 3) (t i ∘ Link.tubeCover) ⟨(u, 0), ((0 : ℝ), (1 : ℂ))⟩ =
        tangentMap 𝓘(ℝ, ℝ × ℂ) (𝓡 3) (τ i ∘ Link.tubeCover) ⟨(u, 0), ((0 : ℝ), (1 : ℂ))⟩ := by
  classical
  let conj? : Fin k → Prop := fun i => ¬IsOrientedTube o (coreCircle (τ i)) (τ i)
  let t : Fin k → Circle × ℂ → X := fun i => if conj? i then τ i ∘ discConj else τ i
  have hr : ∀ i, range (t i) = range (τ i) := fun i => by
    by_cases h : conj? i
    · simp [t, h]
    · simp [t, h]
  refine ⟨t, ⟨fun i => ?_, fun i j hij => ?_, inferInstance⟩, fun i P => ?_, fun i u => ?_⟩
  · by_cases h : conj? i
    · simp only [t, if_pos h]
      rw [show coreCircle (τ i ∘ discConj) = coreCircle (τ i) from
        congrArg range (funext fun z => congrArg (τ i) (Prod.ext rfl (map_zero Complex.conjCLE)))]
      exact (isOrientedTube_or_discConj (he i) (hl i) rfl).resolve_left h
    · simp only [t, if_neg h]
      exact not_not.1 h
  · show Disjoint (range (t i)) (range (t j))
    rw [hr, hr]
    exact hd hij
  · by_cases h : conj? i
    · simp only [t, if_pos h]
      rw [image_comp]
      refine congrArg (τ i '' ·) (Set.ext fun p => ⟨?_, fun hp => ?_⟩)
      · rintro ⟨p', hp', rfl⟩
        show P ‖Complex.conjCLE p'.2‖
        simpa using hp'
      · exact ⟨discConj p, show P ‖Complex.conjCLE p.2‖ by simpa using hp, discConj.left_inv p⟩
    · simp only [t, if_neg h]
  · by_cases h : conj? i
    · simp only [t, if_pos h]
      let c : ℝ × ℂ →L[ℝ] ℝ × ℂ :=
        (ContinuousLinearMap.id ℝ ℝ).prodMap (Complex.conjCLE : ℂ →L[ℝ] ℂ)
      have hd : MDifferentiable 𝓘(ℝ, ℝ × ℂ) (𝓡 3) (τ i ∘ Link.tubeCover) := fun q =>
        ((hl i).contMDiff.mdifferentiableAt (by simp)).comp q
          (contMDiff_linkTubeCover.mdifferentiableAt (by simp))
      rw [show (τ i ∘ discConj) ∘ Link.tubeCover = (τ i ∘ Link.tubeCover) ∘ c from rfl,
        tangentMap_comp_at _ (hd _) c.differentiableAt.mdifferentiableAt]
      refine congrArg (tangentMap 𝓘(ℝ, ℝ × ℂ) (𝓡 3) (τ i ∘ Link.tubeCover))
        (Bundle.TotalSpace.ext (by simp [tangentMap, c]) (heq_of_eq ?_))
      show mfderiv 𝓘(ℝ, ℝ × ℂ) 𝓘(ℝ, ℝ × ℂ) c (u, 0) ((0 : ℝ), (1 : ℂ)) = _
      rw [mfderiv_eq_fderiv, c.fderiv]
      exact Prod.ext rfl (show Complex.conjCLE (1 : ℂ) = 1 from map_one (starRingEnd ℂ))
    · simp only [t, if_neg h]

end Canon

end
