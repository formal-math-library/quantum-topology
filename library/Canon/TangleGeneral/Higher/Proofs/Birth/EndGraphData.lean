import Canon.TangleGeneral.Higher.Proofs.Birth.GraphAxisData
import Canon.TangleGeneral.Higher.Proofs.Birth.StandardBoxes.InNewPart

/-!
# The data along the axes at the end of a straight move

The graph of a straight move at the time one is that of the frame of its end at the time zero, and
along the axis of this frame the axis stays the lifted dual vector of the last row.  So where the
source marks read the lifts of the plane and the second derivatives of the model at the points of
the axis in the box are allowed for this frame, a chart at each parameter has the data.

## Main results

* `TangleGeneral.Higher.IsStraightFrame.exists_hasMemberAxisData_endGraph`: **the data at the
  end.**
-/

open Matrix Set HigherBord HigherTangle
open TangleGeneral.Continuous
open TangleGeneral.Labels (LabelledSimplex pathStart)
open scoped ContDiff

attribute [local instance] RealGrassmannian.topology

noncomputable section

-- The forms are valued in spaces of linear maps, as in Mathlib's default.
set_option maxSynthPendingDepth 3

namespace TangleGeneral.Higher

variable {k n i : ℕ} {p : Fin (n + 1)} {ι : Type} [Fintype ι]
  {X : Type} [TopologicalSpace X] {π : C(X, Plane k (n + 1))}
  {L : SimplexCategoryᵒᵖ} {d : (Fin (k + (n + 1)) → SimplexCategory)ᵒᵖ}
  {R : (Fin (L.unop.len + 1) → ℝ) → ι → Matrix (Fin (i + 1)) (Fin (k + n)) ℝ}
  {F : StraightFrame k n i L.unop.len} {ax : Fin (k + n)}
  {g : ι → Matrix (Fin (k + n)) (Fin (k + n)) ℝ}
  {ℓ : ExtSimplex L.unop.len → Fin (n + 1) → Fin (k + n) → ℝ}
  {t : ExtSimplex L.unop.len → Fin (k + (n + 1)) → ℝ}
  {J : ∀ a, IntSimplex (d.unop a).len L.unop.len} {kk' : Fin (k + (n + 1)) → ℕ}
  {ρ : LabelledSimplex (r := 0) (e := k) (n := n + 1) (pathStart (markProj π (Mark k n))) kk'
    L.unop.len}

/-- **The data along the axes at the end**: where the source plane is the lift of the plane along a
slope, on which the source mark reads the coordinates with the covectors and weights, and the
second derivatives of the model over a factor are allowed for the frame of the end. -/
theorem IsStraightFrame.exists_hasMemberAxisData_endGraph (h : IsStraightFrame R F)
    (hp : (p : ℕ) = i) (hn : 0 < n) (hax : (ax : ℕ) + 1 = k + n) (a₀ : ι)
    {s : ExtSimplex L.unop.len}
    (hR : ∀ (a : Fin (i + 1)) (r : Fin (k + n)), i + 1 ≤ n + a → (r : ℕ) = k + n + a - (i + 1) →
      ∀ x, (R s.1 a₀ *ᵥ x) a = F.lift s.1 x r)
    (hJ : IsPlanePlaced F.centre F.plane (F.timedHeight ax fun _ ↦ 1) J)
    (hJ' : IsPlanePlaced F.endFrame.centre F.endFrame.plane
      (F.endFrame.timedHeight ax fun _ ↦ 0) J)
    (o : C(ExtSimplex L.unop.len, EuclideanSpace ℝ (Fin 0 ⊕ Fin (k + (n + 1)))))
    (ho : ∀ u, o u ∈ fibre ρ.M u)
    (hU : ∀ u : ExtSimplex L.unop.len, IsSourcePlane (F.plane u.1) ax
      (pathStart (markProj π (Mark k n)) (ρ.label ⟨(o u, u), ho u⟩)))
    {a : ℝ}
    (hsrc : ∀ v, (pathStart (markProj π (Mark k n)) (ρ.label ⟨(o s, s), ho s⟩)).1 v = 0 ↔
      ∃ x, F.plane s.1 x = x ∧ euclidVectorL (k + (n + 1)) (slopeLift ax a *ᵥ x) = v)
    (hprod : ∀ x x', F.plane s.1 x = x → F.plane s.1 x' = x' →
      weightedDot (ρ.label ⟨(o s, s), ho s⟩).1.1.2.2.1 (slopeLift ax a *ᵥ x)
        (slopeLift ax a *ᵥ x') = F.read s.1 x ⬝ᵥ F.read s.1 x')
    (hcov : ∀ b x, F.plane s.1 x = x →
      (ρ.label ⟨(o s, s), ho s⟩).1.1.2.1 b ⬝ᵥ (slopeLift ax a *ᵥ x) = ℓ s b ⬝ᵥ F.read s.1 x)
    (hwt : (ρ.label ⟨(o s, s), ho s⟩).1.1.2.2.2 = t s)
    (hbd : ∀ Y, (F.axisPoint ax 1 Y s.1, s) ∈ boxFamily J →
      ∀ c ∈ uIcc 0 (deriv (deriv fun X ↦ F.model (X, s.1)) Y),
        (s, c) ∈ F.endFrame.boundSet ax g ℓ t) :
    ∃ dom φ G sh, IsBirthChart (l := 0) p
        (memberOverPoint (frameGraph h hJ (markTwistAction k n) ρ o ho hU).M s) dom φ G sh ∧
      HasMemberAxisData p (IsPairClass g i)
        (simplexMembers (frameGraph h hJ (markTwistAction k n) ρ o ho hU) s) dom φ G := by
  rw [← h.frameGraph_endFrame (α := markTwistAction k n) (o := o) (ho := ho) (hU := hU) hJ hJ']
  refine h.endFrame.exists_hasMemberAxisData_frameGraph h.endFrame hp hn hax a₀ hR one_pos rfl rfl
    rfl (one_smul _ _).symm hJ' o ho hU hsrc hprod hcov hwt fun Y hY c hc ↦ ?_
  have hτ : StraightFrame.moveTime (fun _ ↦ (0 : ℝ)) s.1 = 0 := by
    simp [StraightFrame.moveTime, acrossScale_zero]
  have hP : F.endFrame.axisPoint ax 0 Y s.1 = F.axisPoint ax 1 Y s.1 := by
    simp [StraightFrame.axisPoint, StraightFrame.profileAt, StraightFrame.endFrame,
      pieceClock_zero, pieceClock_one (show 1 ≤ 2 by norm_num), pieceClock_one (le_refl 2),
      straightPathAxis]
  rw [hτ] at hY hc
  rw [hP] at hY
  rw [div_one]
  refine hbd Y hY c ?_
  simpa [StraightFrame.profileAt, StraightFrame.endFrame, pieceClock_zero] using hc

end TangleGeneral.Higher
