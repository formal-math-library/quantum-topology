import Canon.Other.Proofs.Lemmas.Skein.TraceMap.SurfaceAlgebraEquiv
import Canon.Other.Proofs.Skein.SkeinModule.Map

/-!
# Traces of images and detection by representations

The trace of the image of a skein under an embedding is the trace for the pulled back
representation. When the character ring of a compact surface is reduced, a non-zero skein at
`A = -1` has a non-zero trace for some representation in `SL(2, ℂ)`.
-/

noncomputable section

open scoped Manifold ContDiff MatrixGroups

namespace Canon

open CharacterVariety Skein

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}

namespace Skein

variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
  [PathConnectedSpace M] {x₀ : M} {o : ManifoldOrientation I M}
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  {H' : Type*} [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'}
  {N : Type*} [TopologicalSpace N] [ChartedSpace H' N] [IsManifold J ∞ N] [T2Space N]
  [PathConnectedSpace N] {y₀ : N} {o' : ManifoldOrientation J N}
  {R : Type*} [CommRing R] [Algebra ℂ R]

/-- The trace of the image of a skein is its trace for the pulled back representation. -/
theorem traceForm_map (σ : FundamentalGroup N y₀ →* SL(2, R)) {f : M → N}
    (hf : ContMDiff I J ∞ f) (hinj : Function.Injective f)
    (ho : IsOrientationPreserving o o' f) (hx : f x₀ = y₀) (u : SkeinModule o ℂ (-1)) :
    traceForm σ o' (SkeinModule.map ℂ (-1) hf hinj ho u) =
      traceForm (σ.comp (FundamentalGroup.mapOfEq ⟨f, hf.continuous⟩ hx)) o u := by
  induction u using SkeinModule.induction_on with
  | h0 => simp
  | hadd a b ha hb => simp only [map_add, ha, hb]
  | hmk r L =>
    rw [map_smul, map_smul, map_smul, SkeinModule.map_mk, traceForm_mk, traceForm_mk,
      linkTrace_comp σ ⟨f, hf.continuous⟩ hx L]
    rfl

end Skein

namespace SkeinAlgebra

variable {F : Type*} [TopologicalSpace F] [ChartedSpace H F] [IsManifold I ∞ F] [T2Space F]
  [CompactSpace F] [ConnectedSpace F] [PathConnectedSpace F]

/-- Over a compact surface with reduced character ring a non-zero skein at `A = -1` has a
non-zero trace for some representation. -/
theorem exists_traceHom_ne_zero (hE : Module.finrank ℝ E = 2) (o : ManifoldOrientation I F) (x : F)
    [IsReduced (characterRing (FundamentalGroup F x))] {u : SkeinAlgebra o ℂ (-1)} (hu : u ≠ 0) :
    ∃ ρ : FundamentalGroup F x →* SL(2, ℂ), traceHom ρ o u ≠ 0 := by
  obtain ⟨φ, hφ⟩ := exists_algEquiv_coordinateRing_of_isReduced hE o x
  obtain ⟨χ, hχ⟩ : ∃ χ, (φ u).1 χ ≠ 0 := by
    by_contra! h
    exact hu (φ.injective (by rw [map_zero]; exact Subtype.ext (funext h)))
  obtain ⟨ρ, hρ⟩ := χ.2
  refine ⟨ρ, ?_⟩
  suffices h : ∀ v, traceHom ρ o v = (φ v).1 χ from (h u).trans_ne hχ
  intro v
  induction v using induction_on with
  | h0 => simp
  | hadd a b ha hb => rw [map_add, map_add, ha, hb]; rfl
  | hmk c L =>
    have hg : ∀ i, ∃ g : FundamentalGroup F x, LoopRepresents (fun t => (L.curve i t).1) g :=
      fun i => exists_loopRepresents ((thickeningProjection F).comp (curveMap L i))
        ((isCircuit_curveMap L i).periodic.comp Prod.fst) x
    choose g hg using hg
    rw [map_smul, map_smul, traceHom_mk ρ o L g hg, SetLike.val_smul, Pi.smul_apply, hφ L g hg χ]
    rw [Finset.prod_neg, Finset.card_univ, Fintype.card_fin]
    exact congrArg (c • ·) (congrArg _ (Finset.prod_congr rfl fun i _ => congrFun hρ (g i)))

end SkeinAlgebra

end Canon

end
