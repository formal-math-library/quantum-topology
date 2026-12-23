import Canon.TangleGeneral.Higher.Proofs.Birth.MovedKeep
import Canon.TangleGeneral.Higher.Proofs.Birth.ScaledData

/-!
# Data of members moved in the last coordinate alone

Let an isotopy keep all coordinates but the last at a parameter, and let the height of the moved
chart have the Hessian of the old one magnified across the axis and the same second and third
derivatives along it.  Then the data along the axis of the pulled back member stay in the class of
births, with no margin.

## Main results

* `TangleGeneral.Higher.hasMemberAxisData_moveLabelled_scaled`: the data of the moved member.
-/

open Set Canon.Bordism HigherBord
open CobordismGeneral (axisRestriction)
open TangleGeneral.Continuous
open TangleGeneral.Generation (AmbientMove)
open TangleGeneral.Labels (LabelledSimplex pathStart)
open scoped ContDiff Matrix

attribute [local instance] RealGrassmannian.topology

noncomputable section

-- The third derivative is valued in a space of iterated linear maps, as in Mathlib's default.
set_option maxSynthPendingDepth 3

namespace TangleGeneral.Higher

variable {k n l j : ℕ} {p : Fin (n + 1)} {ι : Type*}
  {g : ι → Matrix (Fin (k + n)) (Fin (k + n)) ℝ} {X : Type} [TopologicalSpace X]
  {π : C(X, Plane k (n + 1))} {K K' : Fin (k + (n + 1)) → ℕ}
  (Φ : AmbientMove 0 (k + (n + 1)) l)
  (ρ : LabelledSimplex (r := 0) (e := k) (n := n + 1) (pathStart (markProj π (Mark k n))) K l)
  (J : ∀ i, IntSimplex (K' i) l)
  (hJ : ∀ x : Total 0 (k + (n + 1)) l, x.2 ∈ boxFamily J → (Φ.pullback x).2 ∈ boxFamily ρ.I)
  (hcut : Φ.IsCutInto ρ.toPBordSimplex J) {s : ExtSimplex l}
  {dom : Set ((Fin (n + 1) → ℝ) × (Fin 1 → ℝ))}
  {φ : (Fin (n + 1) → ℝ) × (Fin 1 → ℝ) → Fin (k + (n + 1)) → ℝ}
  {F F' : (Fin (n + 1) → ℝ) × (Fin 1 → ℝ) → ℝ} {sh : ℝ × (Fin 1 → ℝ) → Fin (n + 1) → ℝ}

/-- **The data of a member moved in the last coordinate alone**, its chart read at the parameter. -/
theorem hasMemberAxisData_moveLabelled_scaled
    (h : IsBirthChart (l := 0) p (memberOverPoint ρ.M s) dom φ F sh)
    (hdata : HasMemberAxisData p (IsPairClass g j) (simplexMembers ρ s) dom φ F)
    (hkeep : ∀ y i, i ≠ Fin.last (k + n) → Φ.invTimesAt s y i = y i) {a : ℝ} (ha : 0 ≤ a)
    (hH : let o := (ExtSimplex.vertex 0 : ExtSimplex 0).1
      ∀ Y u v, fderiv ℝ (fderiv ℝ fun x ↦ F' (x, o)) (Pi.single p Y) u v =
        (1 + a) * fderiv ℝ (fderiv ℝ fun x ↦ F (x, o)) (Pi.single p Y) u v -
          a * deriv (deriv (axisRestriction (fun x ↦ F (x, o)) p)) Y * (u p * v p))
    (h₂ : let o := (ExtSimplex.vertex 0 : ExtSimplex 0).1
      ∀ Y, deriv (deriv (axisRestriction (fun x ↦ F' (x, o)) p)) Y =
        deriv (deriv (axisRestriction (fun x ↦ F (x, o)) p)) Y)
    (h₃ : let o := (ExtSimplex.vertex 0 : ExtSimplex 0).1
      ∀ Y, iteratedDeriv 3 (axisRestriction (fun x ↦ F' (x, o)) p) Y =
        iteratedDeriv 3 (axisRestriction (fun x ↦ F (x, o)) p) Y) :
    HasMemberAxisData p (IsPairClass g j)
      (simplexMembers (Φ.moveLabelled ρ J hJ hcut Φ.followMark) s)
      (movedDomain Φ J s {q | (q.1, (ExtSimplex.vertex 0 : ExtSimplex 0).1) ∈ dom}
        fun q ↦ φ (q.1, (ExtSimplex.vertex 0 : ExtSimplex 0).1))
      (fun q ↦ Φ.invTimesAt s (φ (q.1, (ExtSimplex.vertex 0 : ExtSimplex 0).1))) F' := by
  intro Y hY z hz
  set o := (ExtSimplex.vertex 0 : ExtSimplex 0).1
  obtain ⟨z₀, hz₀, hmark⟩ := Φ.exists_label_moveLabelled ρ J hJ hcut hz
  simp only [Φ.timesAt_invTimesAt] at hz₀
  set y₀ := φ (Pi.single p Y, o)
  have hdiff : DifferentiableAt ℝ φ (Pi.single p Y, o) :=
    (h.contDiffOn.contDiffAt (h.isOpen.mem_nhds hY.1)).differentiableAt (by simp)
  have hvel : sheetVelocity (fun q ↦ Φ.invTimesAt s (φ (q.1, o))) (Pi.single p Y, o) =
      (fderiv ℝ (Φ.invTimesAt s) y₀).comp (sheetVelocity φ (Pi.single p Y, o)) := by
    have hi : HasFDerivAt (fun q : (Fin (n + 1) → ℝ) × (Fin 1 → ℝ) ↦ (q.1, o))
        ((ContinuousLinearMap.fst ℝ _ _).prod 0) ((Pi.single p Y : Fin (n + 1) → ℝ), o) :=
      hasFDerivAt_fst.prodMk (hasFDerivAt_const o _)
    have h₁ : HasFDerivAt (fun q : (Fin (n + 1) → ℝ) × (Fin 1 → ℝ) ↦
        Φ.invTimesAt s (φ (q.1, o)))
        ((fderiv ℝ (Φ.invTimesAt s) y₀).comp ((fderiv ℝ φ (Pi.single p Y, o)).comp
          ((ContinuousLinearMap.fst ℝ _ _).prod 0))) ((Pi.single p Y : Fin (n + 1) → ℝ), o) :=
      HasFDerivAt.comp (g := Φ.invTimesAt s) _
        ((Φ.contDiff_invTimesAt s).differentiable (by simp) y₀).hasFDerivAt
        (HasFDerivAt.comp (g := φ) _ hdiff.hasFDerivAt hi)
    refine (congrArg (fun L ↦ ContinuousLinearMap.comp L _) h₁.fderiv).trans ?_
    ext u i
    simp [sheetVelocity]
  rw [hmark, hvel]
  refine (hdata Y hY.1 z₀ hz₀).of_scaled ha (isUnit_timesMatrix (Φ.isUnit_backMaps_zero _ _))
    (fun u i hi ↦ ?_) (fun u ↦ ?_) (hH Y) (h₂ Y) (h₃ Y)
  · rw [Φ.timesMatrix_backMaps_mulVec, Φ.timesAt_invTimesAt]
    have hd := HasFDerivAt.comp y₀
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin (k + (n + 1)) ↦ ℝ) i).hasFDerivAt
      ((Φ.contDiff_invTimesAt s).differentiable (by simp) y₀).hasFDerivAt
    rw [show (⇑(ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin (k + (n + 1)) ↦ ℝ) i) ∘
        Φ.invTimesAt s) =
        ⇑(ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin (k + (n + 1)) ↦ ℝ) i) from
      funext fun y ↦ hkeep y i hi] at hd
    exact (DFunLike.congr_fun ((ContinuousLinearMap.hasFDerivAt _).unique hd) u).symm
  · rw [Φ.timesMatrix_backMaps_mulVec, Φ.timesAt_invTimesAt]
    rfl

end TangleGeneral.Higher
