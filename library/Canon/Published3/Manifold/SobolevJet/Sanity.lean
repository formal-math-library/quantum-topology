/-
Tests for the Sobolev element of a continuously differentiable function.
-/
import Canon.Published3.Manifold.SobolevJet
import Canon.Lemmas.Manifold.TorusFrame
import Canon.Manifold.SobolevJets.Sanity
import Canon.SeibergWitten.Linearization

/-!
# Tests for `Published3.toSobolevJets`

* `coeFn_toSobolevJets`, `eq_toSobolevJets_iff`: the element of the Sobolev space is the function
  with its derivatives, and it is determined by the function.
* `toSobolevJets_injective`: functions of class `C¹` with the same element are equal.
* `coeFn_toSobolevJets_torus`, `coeFn_toSobolevJets_torusPhase`: on the flat torus the derivatives
  are the partial derivatives; the characters.
* `linearization_toSobolevJets`: the linearised Seiberg-Witten operator, defined on the Sobolev
  space, acts on functions of class `C¹` by its pointwise formula.
-/

namespace Published3.SobolevJetSanity

open Manifold MeasureTheory Set Filter Quaternion
open scoped ContDiff

section General

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [MeasurableSpace M]
  [BorelSpace M] [BoundarylessManifold I M] [T2Space M] [CompactSpace M]

section Frame

variable {ι : Type*} [Fintype ι] {e : ι → (x : M) → TangentSpace I x}
  (he : IsLocalFrameOn I E ∞ e univ)
  {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V]

/-- The element of the Sobolev space is the function with its derivatives along the frame. -/
theorem coeFn_toSobolevJets (f : C^1⟮I, M; 𝓘(ℝ, V), V⟯) :
    ∀ᵐ x ∂frameVolume e, (toSobolevJets V he f).1 x = (f x, fun i => frameDeriv e i f x) :=
  (memLp_firstJet he f.contMDiff).coeFn_toLp

/-- It is the only element of the Sobolev space that is `f` as a function: the weak derivatives
are determined. -/
theorem eq_toSobolevJets_iff (f : C^1⟮I, M; 𝓘(ℝ, V), V⟯) (J : frameSobolevJets V he) :
    J = toSobolevJets V he f ↔ (fun x => (J.1 x).1) =ᵐ[frameVolume e] f := by
  have h : (fun x => ((toSobolevJets V he f).1 x).1) =ᵐ[frameVolume e] f :=
    (coeFn_toSobolevJets he f).mono fun x hx => congrArg Prod.fst hx
  refine ⟨fun hJ => hJ ▸ h, fun hJ => Subtype.ext ?_⟩
  exact eq_of_mem_frameSobolevJets_of_fst_ae_eq J.2 (toSobolevJets V he f).2 (hJ.trans h.symm)

/-- Two functions of class `C¹` with the same element of the Sobolev space are equal. -/
theorem toSobolevJets_injective : Function.Injective (toSobolevJets V he) := by
  intro f g h
  have := isOpenPosMeasure_frameVolume he
  have h1 := ((eq_toSobolevJets_iff he f _).1 rfl).symm.trans ((eq_toSobolevJets_iff he g _).1 h)
  exact DFunLike.coe_injective (Measure.eq_of_ae_eq h1 f.contMDiff.continuous
    g.contMDiff.continuous)

end Frame

/-- The linearised Seiberg-Witten operator is defined on the Sobolev space; its value at a triple
of class `C¹` is given by the pointwise formula in the triple and its derivatives. -/
theorem linearization_toSobolevJets {e : Fin 3 → (x : M) → TangentSpace I x}
    (he : IsLocalFrameOn I E ∞ e univ) (u : (x : M) → TangentSpace I x) (ψ : M → ℍ[ℝ])
    (a : M → Fin 3 → ℝ)
    (f : C^1⟮I, M; 𝓘(ℝ, ℍ[ℝ] × (Fin 3 → ℝ) × ℝ), ℍ[ℝ] × (Fin 3 → ℝ) × ℝ⟯) :
    SeibergWitten.linearization he u ψ a (toSobolevJets _ he f) =
      ((fun x => SeibergWitten.linearizationSymbol he u x (ψ x) (a x)
        (f x, fun i => frameDeriv e i f x) : M → ℍ[ℝ] × (Fin 3 → ℝ) × ℝ) :
          (ae (frameVolume e)).Germ (ℍ[ℝ] × (Fin 3 → ℝ) × ℝ)) := by
  refine Germ.coe_eq.2 ((coeFn_toSobolevJets he f).mono fun x hx => ?_)
  exact congrArg (SeibergWitten.linearizationSymbol he u x (ψ x) (a x)) hx

end General

section Torus

open FlatTorus

variable {d : ℕ} {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V]

/-- A function on the flat torus `ℝᵈ / ℤᵈ` is a periodic function on `ℝᵈ`. For the coordinate
fields the derivatives are its partial derivatives. -/
theorem coeFn_toSobolevJets_torus (f : C^1⟮𝓡 d, FlatTorus d; 𝓘(ℝ, V), V⟯) :
    ∀ᵐ q ∂frameVolume (torusFrame (d := d)), ∀ x, proj x = q →
      (toSobolevJets V isLocalFrameOn_torusFrame f).1 q =
        (f q, fun i => fderiv ℝ (f ∘ proj) x (EuclideanSpace.single i 1)) := by
  filter_upwards [coeFn_toSobolevJets isLocalFrameOn_torusFrame f] with q hq
  rintro x rfl
  rw [hq]
  exact Prod.ext rfl (funext fun i => frameDeriv_torusFrame_proj i f x)

/-- The character `exp (2 π i ⟨n, x⟩)` has the derivatives `2 π i (n j) exp (2 π i ⟨n, x⟩)`. -/
theorem coeFn_toSobolevJets_torusPhase (n : Fin d → ℤ) (f : C^1⟮𝓡 d, FlatTorus d; 𝓘(ℝ, ℂ), ℂ⟯)
    (hf : ∀ q, f q = torusPhase n q) :
    ∀ᵐ q ∂frameVolume (torusFrame (d := d)),
      (toSobolevJets ℂ isLocalFrameOn_torusFrame f).1 q =
        (torusPhase n q, fun i => 2 * Real.pi * n i * Complex.I * torusPhase n q) := by
  filter_upwards [coeFn_toSobolevJets isLocalFrameOn_torusFrame f] with q hq
  rw [hq, show ⇑f = torusPhase n from funext hf]
  exact Prod.ext rfl (funext fun i => frameDeriv_torusPhase n i q)

end Torus

end Published3.SobolevJetSanity
