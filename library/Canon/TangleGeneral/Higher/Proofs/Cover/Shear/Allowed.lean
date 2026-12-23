import Canon.TangleGeneral.Higher.Proofs.Cover.Shear.Extension
import Canon.TangleGeneral.Higher.Proofs.Cover.Shear.ShiftData

/-!
# Shifts allowed at a parameter of a marked family

At a parameter of a family of marked tangles the allowed functions of position and parameter have
slope above minus one along the axis, vanish near the intervals and far away, and their
differentials bring the points of the member into slope classes.  A function allowed at every
parameter is a shift of the intervals, and shifts with good differentials are allowed.

## Main definitions

* `TangleGeneral.Higher.IsShearAllowed g j v c σ s W`: the functions allowed at a parameter.

## Main results

* `TangleGeneral.Higher.isShift_iff_isShearAllowed`: they are the shifts with good differentials.
-/

open Filter HigherBord
open TangleGeneral.Continuous
open TangleGeneral.Labels (LabelledSimplex pathStart)
open scoped ContDiff Topology

attribute [local instance] RealGrassmannian.topology

noncomputable section

namespace TangleGeneral.Higher

variable {k n l : ℕ} {X : Type} [TopologicalSpace X] {π : C(X, Plane k (n + 1))}
  {K : Fin (k + (n + 1)) → ℕ}

/-- **A function allowed at a parameter of a family**: a shift near it whose differentials bring
the points of the member into the slope classes. -/
structure IsShearAllowed (g : ℕ → Matrix (Fin (k + n)) (Fin (k + n)) ℝ) (j : ℕ) (v : Finset ℕ)
    (c : Fin (k + n)) (σ : LabelledSimplex (r := 0) (pathStart (markProj π (Mark k n))) K l)
    (s : ExtSimplex l) (W : (Fin (k + (n + 1)) → ℝ) × ExtSimplex l → ℝ) : Prop where
  /-- Its slope along the axis exceeds minus one. -/
  slope : ∀ y, -1 < fderiv ℝ (fun y ↦ W (y, s)) y (Pi.single c.castSucc 1)
  /-- It vanishes near the intervals. -/
  near_wall : ∀ i i' y, (σ.I i).a i' s ≤ y i → y i ≤ (σ.I i).b i' s → W =ᶠ[𝓝 (y, s)] 0
  /-- Near the parameter it vanishes far away. -/
  bounded : ∃ R, ∀ᶠ t in 𝓝 s, ∀ y, R < ‖y‖ → W (y, t) = 0
  /-- Its differentials bring the points of the member into the classes. -/
  good : ∀ e z, (simplexMembers σ s).label e = some z → ∀ i ∈ v,
    IsShearGood (g i) j c (shiftCovector W s e.2) (simplexMembers σ s).base.union e z.1.1.2

variable {g : ℕ → Matrix (Fin (k + n)) (Fin (k + n)) ℝ} {j : ℕ} {v : Finset ℕ} {c : Fin (k + n)}
  {σ : LabelledSimplex (r := 0) (pathStart (markProj π (Mark k n))) K l}
  {W : (Fin (k + (n + 1)) → ℝ) × ExtSimplex l → ℝ}

/-- **Functions allowed at every parameter are shifts with good differentials.** -/
theorem isShift_iff_isShearAllowed :
    (IsSmoothOver W ∧ ∀ s, IsShearAllowed g j v c σ s W) ↔
      IsShift σ.I c.castSucc W ∧ ∀ s e z, (simplexMembers σ s).label e = some z → ∀ i ∈ v,
        IsShearGood (g i) j c (shiftCovector W s e.2) (simplexMembers σ s).base.union e
          z.1.1.2 := by
  refine ⟨fun ⟨hs, h⟩ ↦ ⟨⟨?_, fun y s ↦ (h s).slope y, fun i i' y s ↦ (h s).near_wall i i' y,
    fun s ↦ (h s).bounded⟩, fun s ↦ (h s).good⟩, fun ⟨hW, h⟩ ↦ ⟨?_, fun s ↦
      ⟨fun y ↦ hW.slope y s, fun i i' y ↦ hW.near_wall i i' y s, hW.bounded s, h s⟩⟩⟩
  · refine ⟨fun p ↦ W (p.1, (ExtSimplex.chart l).symm fun i ↦ p.2 i.succ),
      (show ContDiff ℝ ∞ fun q : (Fin (k + (n + 1)) → ℝ) × (Fin l → ℝ) ↦
        W (q.1, (ExtSimplex.chart l).symm q.2) from hs).comp (contDiff_fst.prodMk
          (contDiff_pi.2 fun i ↦ (contDiff_apply ℝ ℝ i.succ).comp contDiff_snd)), fun y s ↦ ?_⟩
    exact congrArg (fun t ↦ W (y, t)) ((ExtSimplex.chart l).symm_apply_apply s)
  · obtain ⟨G, hG, hGW⟩ := hW.smooth
    show ContDiff ℝ ∞ fun q : (Fin (k + (n + 1)) → ℝ) × (Fin l → ℝ) ↦
      W (q.1, (ExtSimplex.chart l).symm q.2)
    simp only [← hGW]
    exact hG.comp (contDiff_fst.prodMk (ExtSimplex.contDiff_chart_symm.comp contDiff_snd))

end TangleGeneral.Higher
