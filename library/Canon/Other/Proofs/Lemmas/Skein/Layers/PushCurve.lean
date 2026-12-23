import Canon.Other.Proofs.Lemmas.Skein.Layers.SupportedPush
import Canon.Other.Proofs.Skein.Curves

/-!
# Pushing a simple closed curve through a point

In a connected surface every simple closed curve is isotopic to one through a given point.
-/

noncomputable section

open Set Module
open scoped Manifold ContDiff

namespace Canon.SimpleClosedCurve

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {F : Type*} [TopologicalSpace F] [ChartedSpace H F] [IsManifold I ∞ F] [T2Space F]

/-- In a connected surface a simple closed curve is isotopic to one that starts at a given
point. -/
theorem exists_isIsotopic_apply_eq [PreconnectedSpace F] (hE : finrank ℝ E = 2)
    (γ : SimpleClosedCurve I F) (p : F) : ∃ δ, γ.IsIsotopic δ ∧ δ 0 = p := by
  obtain ⟨Φ, hΦ, hΦ0, -, hΦ1⟩ := Skein.isPushedWithin_of_isPreconnected (I := I) hE isOpen_univ
    isPreconnected_univ (mem_univ (γ 0)) (mem_univ p)
  let push : (F ≃ₘ⟮I, I⟯ F) → SimpleClosedCurve I F := fun f =>
    { toFun := f ∘ γ
      contMDiff_toFun := f.contMDiff.comp γ.contMDiff_toFun
      periodic := fun t => congrArg f (γ.periodic t)
      injective_mod := fun s t h => γ.injective_mod s t (f.injective h)
      immersion := fun t h => by
        rw [mfderiv_comp t (f.contMDiff.mdifferentiableAt (by simp))
          (γ.contMDiff_toFun.mdifferentiableAt (by simp))] at h
        exact γ.immersion t (((f.mfderivToContinuousLinearEquiv (by simp) (γ t)).injective
          (h.trans (map_zero _).symm))) }
  exact ⟨push (Φ 1), ⟨fun r => push (Φ r), hΦ.comp (contMDiff_fst.prodMk
    (γ.contMDiff_toFun.comp contMDiff_snd)), funext fun t => hΦ0 (γ t), rfl⟩, hΦ1⟩

end Canon.SimpleClosedCurve
