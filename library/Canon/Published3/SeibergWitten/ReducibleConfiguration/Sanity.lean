import Canon.Published3.SeibergWitten.ReducibleConfiguration
import Canon.Published3.SeibergWitten.FrameSobolevMap.Sanity
import Canon.Manifold.FrameSobolev.Sanity
import Canon.SeibergWitten.Gauge
import Mathlib.Tactic

/-!
# Tests for the reducible configurations
-/

namespace Published3

open scoped Manifold ContDiff
open MeasureTheory Set Manifold SeibergWitten Quaternion

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [MeasurableSpace M]
  [BorelSpace M] [BoundarylessManifold I M]
  {e : Fin 3 → (x : M) → TangentSpace I x}

/-- Property.  Almost everywhere the configuration of the one-form `a` has the spinor `0` and the
one-form `a`, with their weak derivatives. -/
theorem reducibleConfiguration_ae_eq (he : IsLocalFrameOn I E ∞ e univ)
    (a : ↥(frameSobolevJets (Fin 3 → ℝ) he)) :
    ∀ᵐ x ∂frameVolume e, (reducibleConfiguration he a).1 x =
      ((0, (a.1 x).1), fun i => (0, (a.1 x).2 i)) :=
  frameSobolevMap_ae_eq he (.inr ℝ (Quaternion ℝ) (Fin 3 → ℝ)) a

/-- Property.  On a Hausdorff, σ-compact manifold the configurations with the zero spinor are the
reducible configurations of one-forms. -/
theorem exists_reducibleConfiguration_eq [T2Space M] [SigmaCompactSpace M]
    (he : IsLocalFrameOn I E ∞ e univ) (c : Configuration he) :
    (∃ a, reducibleConfiguration he a = c) ↔ ∀ᵐ x ∂frameVolume e, (c.1 x).1.1 = 0 := by
  constructor
  · rintro ⟨a, rfl⟩
    filter_upwards [reducibleConfiguration_ae_eq he a] with x hx
    rw [hx]
  · intro h
    refine ⟨frameSobolevMap he (.snd ℝ (Quaternion ℝ) (Fin 3 → ℝ)) c, ?_⟩
    refine (eq_frameSobolevMap ?_).symm
    filter_upwards [h, frameSobolevMap_ae_eq he (.snd ℝ (Quaternion ℝ) (Fin 3 → ℝ)) c] with x h1 h2
    rw [h2]
    exact Prod.ext h1 rfl

/-- Property.  On a closed manifold these configurations are reducible for the action of the gauge
group: the constant `-1` fixes them. -/
theorem not_isIrreducible_reducibleConfiguration [T2Space M] [CompactSpace M]
    (hM : frameVolume e ≠ 0) (he : IsLocalFrameOn I E ∞ e univ) (u : (x : M) → TangentSpace I x)
    (a : ↥(frameSobolevJets (Fin 3 → ℝ) he)) :
    ¬ IsIrreducible he u (reducibleConfiguration he a) := by
  rintro ⟨-, hu, h⟩
  have h1 := h (fun _ => -1) ⟨⟨memFrameL2Sobolev_of_contMDiff he 2 contMDiff_const, by simp⟩, hu,
    fun _ _ => 0, fun i => isWeakFrameDeriv_const_zero he i (-1), by
      filter_upwards [reducibleConfiguration_ae_eq he a] with x hx
      simp [hx, spinorSMul]⟩
  have : (ae (frameVolume e)).NeBot := ae_neBot.2 hM
  obtain ⟨x, hx⟩ := h1.exists
  norm_num at hx

/-- Property.  The reducible configuration of `a` is a monopole if and only if its connection has
the curvature `-i η`. -/
theorem isMonopole_reducibleConfiguration_iff (he : IsLocalFrameOn I E ∞ e univ)
    (u : (x : M) → TangentSpace I x) (η : (x : M) → TangentSpace I x [⋀^Fin 2]→L[ℝ] ℝ)
    (a : ↥(frameSobolevJets (Fin 3 → ℝ) he)) :
    IsMonopole he u η (reducibleConfiguration he a) ↔ ∀ᵐ x ∂frameVolume e, ∀ k,
      curvature he u x (a.1 x).1 (a.1 x).2 (k + 1) (k + 2) =
        -η x ![e (k + 1) x, e (k + 2) x] := by
  refine Filter.eventually_congr ?_
  filter_upwards [reducibleConfiguration_ae_eq he a] with x hx
  have h0 : dirac he u x (a.1 x).1 0 (fun _ => 0) = 0 := by simp [dirac, spinorDeriv, clifford]
  have h1 : ∀ k : Fin 3, quadratic (direction he u x) 0 (Pi.single k 1) = 0 := fun k => by
    simp [quadratic, spinorInner, clifford, Complex.ext_iff]
  rw [hx]
  simp only [seibergWittenAt, h0, h1, Prod.ext_iff, funext_iff, Complex.zero_im, mul_zero, zero_sub]
  refine ⟨fun h k => ?_, fun h => ⟨rfl, fun k => ?_⟩⟩
  · linarith [show -(_ + _) = (0 : ℝ) from h.2 k]
  · exact neg_eq_zero.2 (add_eq_zero_iff_eq_neg.2 (h k))

open FlatTorus in
/-- Example.  On the flat three-torus the constant one-form `dx₀` goes to the configuration with the
zero spinor and the constant components `(1, 0, 0)`, all derivatives being zero. -/
theorem reducibleConfiguration_torusFrame :
    ∃ a : ↥(frameSobolevJets (Fin 3 → ℝ) (isLocalFrameOn_torusFrame (d := 3))),
      (∀ᵐ q ∂frameVolume torusFrame, a.1 q = (Pi.single 0 1, 0)) ∧
      ∀ᵐ q ∂frameVolume torusFrame,
        (reducibleConfiguration isLocalFrameOn_torusFrame a).1 q = ((0, Pi.single 0 1), 0) := by
  have := isProbabilityMeasure_frameVolume_torusFrame (d := 3)
  let v : (Fin 3 → ℝ) × (Fin 3 → Fin 3 → ℝ) := (Pi.single 0 1, 0)
  have hm : MemLp (fun _ => v) 2 (frameVolume (torusFrame (d := 3))) := memLp_const v
  have h := hm.coeFn_toLp
  let a : ↥(frameSobolevJets (Fin 3 → ℝ) (isLocalFrameOn_torusFrame (d := 3))) :=
    ⟨hm.toLp _, fun i => (isWeakFrameDeriv_const_zero isLocalFrameOn_torusFrame i _).congr
      (h.mono fun q hq => (congrArg Prod.fst hq).symm)
      (h.mono fun q hq => (congrArg (fun y => y.2 i) hq).symm)⟩
  refine ⟨a, h, ?_⟩
  filter_upwards [h, reducibleConfiguration_ae_eq isLocalFrameOn_torusFrame a] with q h1 h2
  rw [h2, show a.1 q = _ from h1]
  rfl

end Published3
