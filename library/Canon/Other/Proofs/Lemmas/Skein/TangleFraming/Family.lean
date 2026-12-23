import Canon.Other.Proofs.Lemmas.Skein.GoodPosition.AdmissibleStep
import Canon.Other.Proofs.Lemmas.Skein.TangleResolution.BandWithin

/-!
# Tangles given by bands along strands

Strands whose framed points vary smoothly, nowhere tangent, without double points and inside the
thickening, and which near the ends of the arcs run on the curves of a given tangle with vertical
framing at the ends, form a tangle. A smooth family of such strands is an isotopy of stated
tangles.
-/

noncomputable section

open Set Filter
open scoped Manifold ContDiff Topology

namespace Canon.Skein

variable {F : Type*} [TopologicalSpace F] [ChartedSpace (EuclideanHalfSpace 2) F]
  [IsManifold (𝓡∂ 2) ∞ F] {n m : ℕ} {γ δ : Strands F n m}

/-- Strands that are bands at all times, meet themselves only in equal parameters, stay in the
thickening, over the interior away from the ends, and leave the ends on the curves of a tangle
with vertical framing, are a tangle. -/
theorem IsTangle.of_band (hT : IsTangle γ)
    (hband : ∀ c, ∀ s ∈ times c, IsBandWithinAt (δ c) (times c) s)
    (hper : ∀ i s, δ (.inl i) (s + 1) = δ (.inl i) s)
    (hinj : ∀ c c', ∀ s ∈ times c, ∀ s' ∈ times c', (δ c s).proj = (δ c' s').proj →
      SameTime c s c' s')
    (hheight : ∀ c, ∀ s ∈ times c, (δ c s).height ∈ Ioo (0 : ℝ) 1)
    (hint : ∀ c, ∀ s ∈ innerTimes c, (𝓡∂ 2).IsInteriorPoint (δ c s).proj.1)
    (hnear : ∀ i b, (fun u => (δ (.inr i) u).proj) =ᶠ[𝓝[Icc 0 1] endTime b]
      fun u => (γ (.inr i) u).proj)
    (hvert : ∀ i b, ∃ l > (0 : ℝ), (δ (.inr i) (endTime b)).vector = (0, l)) :
    IsTangle δ := by
  have hend : ∀ i b, (δ (.inr i) (endTime b)).proj = (γ (.inr i) (endTime b)).proj := fun i b =>
    (hnear i b).eq_of_nhdsWithin (endTime_mem b)
  have hloop : IsFramedLinkBand fun i => δ (.inl i) :=
    ⟨fun i s => by
        simpa [contMDiffWithinAt_univ, times] using (hband (.inl i) s trivial).1,
      hper, fun i j s s' e => by
        obtain ⟨h, k, hk, -⟩ := hinj (.inl i) (.inl j) s trivial s' trivial e
        exact ⟨Sum.inl_injective h, k, hk⟩,
      fun i s => by
        obtain ⟨v, hv, hi⟩ := (hband (.inl i) s trivial).2
        have hv' : HasMFDerivAt 𝓘(ℝ) thickeningModel (fun u => (δ (.inl i) u).proj) s v :=
          hasMFDerivWithinAt_univ.1 hv
        rw [curveVelocity, hv'.mfderiv]
        exact hi⟩
  refine ⟨hloop, fun i s hs => (hband (.inr i) s hs).1, fun i j s hs s' hs' e => ?_,
    fun i j s s' hs' e => ?_, fun i s => hheight (.inl i) s trivial,
    fun i s hs => hheight (.inr i) s hs, fun i s => hint (.inl i) s trivial,
    fun i s hs => hint (.inr i) s hs, fun i b => ?_, fun i b => ?_, fun i s hs => ?_, hvert,
    fun p q hpq he => ?_⟩
  · obtain ⟨h, k, hk, hk0⟩ := hinj (.inr i) (.inr j) s hs s' hs' e
    exact ⟨Sum.inr_injective h, by rw [hk, hk0 rfl, Int.cast_zero, add_zero]⟩
  · exact Sum.inl_ne_inr (hinj (.inl i) (.inr j) s trivial s' hs' e).1
  · rw [hend]
    exact hT.end_boundary i b
  · have h := (hnear i b).mfderivWithin_eq (I := 𝓘(ℝ)) (I' := thickeningModel) (hend i b)
    rw [arcVelocity, h]
    exact hT.transverse i b
  · obtain ⟨v, hv, hi⟩ := (hband (.inr i) s hs).2
    rw [arcVelocity]
    erw [hv.mfderivWithin
      (uniqueMDiffWithinAt_iff_uniqueDiffWithinAt.2 (uniqueDiffOn_Icc zero_lt_one s hs))]
    exact hi
  · simp only [FramedPoint.height, hend] at he ⊢
    exact hT.heights_ne p q hpq he

/-- A stated tangle is isotopic to the last stage of a smooth family of strands that starts at
it. -/
theorem StatedTangle.isIsotopic_ofStrands (α : StatedTangle F)
    (G : Fin α.numLoops ⊕ Fin α.numArcs → ℝ × ℝ → FramedPoint F)
    (hG : ∀ c, ContMDiffOn 𝓘(ℝ, ℝ × ℝ) thickeningModel.tangent ∞ (G c) (univ ×ˢ times c))
    (hT : ∀ x, IsTangle fun c s => G c (x, s))
    (h₀ : ∀ c, ∀ s ∈ times c, G c (0, s) = α.strands c s) :
    α.IsIsotopic (.ofStrands (fun c s => G c (1, s)) (hT 1) α.state) :=
  .rel _ _ (IsAdmissibleStep.isotopyStep (ι := Empty) (b := nofun) (r := nofun)
    ⟨Equiv.refl _, Equiv.refl _, fun _ => false, G, hG, hT, fun _ e => e.elim, h₀,
      by rw [strands_ofStrands]; exact IsRenumbering.of_eqOn fun _ _ _ => rfl,
      fun i e => congrArg (fun b => α.state (i, b)) (Bool.false_xor e)⟩)

/-- The stages of a smooth family of strands are isotopic. -/
theorem StatedTangle.isIsotopic_ofStrands_stages (σ : Fin m × Bool → ℤˣ)
    (G : Fin n ⊕ Fin m → ℝ × ℝ → FramedPoint F)
    (hG : ∀ c, ContMDiffOn 𝓘(ℝ, ℝ × ℝ) thickeningModel.tangent ∞ (G c) (univ ×ˢ times c))
    (hT : ∀ x, IsTangle fun c s => G c (x, s)) :
    (StatedTangle.ofStrands (fun c s => G c (0, s)) (hT 0) σ).IsIsotopic
      (.ofStrands (fun c s => G c (1, s)) (hT 1) σ) :=
  isIsotopic_ofStrands (.ofStrands (fun c s => G c (0, s)) (hT 0) σ) G hG hT fun c s _ =>
    (congrFun (congrFun (strands_ofStrands _ _ _) c) s).symm

end Canon.Skein

end
