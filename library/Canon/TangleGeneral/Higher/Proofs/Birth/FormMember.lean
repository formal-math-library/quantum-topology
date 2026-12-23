import Canon.TangleGeneral.Higher.Proofs.Birth.MemberForm
import Canon.TangleGeneral.Higher.Proofs.Birth.SmoothFormNear

/-!
# The chart of a member with the form

A member of a marked tangle with the form of a birth has an aligned birth chart of all its points
whose data along the axis, read in the positions, lie in the condition of the form.

## Main results

* `TangleGeneral.Higher.exists_memberChart_of_hasBirthForm`: the chart with its data.
-/

open Set HigherBord HigherTangle CobordismGeneral
open TangleGeneral.Labels (LabelledSimplex pathStart)
open TangleGeneral.Continuous

attribute [local instance] RealGrassmannian.topology

noncomputable section

namespace TangleGeneral.Higher

variable {k n l : ℕ} {X : Type} [TopologicalSpace X] {π : C(X, Plane k (n + 1))}
  {K : Fin (k + (n + 1)) → ℕ} {p : Fin (n + 1)}
  {Q : CriticalData (n + 1) (FramedLabel (k + n) n) → Prop}

/-- **A member with the form has a chart of its points with the data along the axis.** -/
theorem exists_memberChart_of_hasBirthForm
    (σ : LabelledSimplex (r := 0) (pathStart (markProj π (Mark k n))) K l) {s : ExtSimplex l}
    (h : HasBirthForm p Q (simplexMembers σ s)) :
    ∃ dom φ F sh, IsBirthChart (l := 0) p (memberOverPoint σ.M s) dom φ F sh ∧
      HasMemberAxisData p Q (simplexMembers σ s) dom φ F := by
  obtain ⟨N, dom, φ, F, sh, hdata, hdom, hφ, hmem, hc⟩ := exists_isBirthChart_of_hasBirthForm h
    (M := σ.toPBordSimplex.M) (s := s) (W₀ := univ) fun e ↦ by
      rw [mem_part_simplexMembers_iff, and_iff_left (mem_univ e.2)]
  refine ⟨_, _, _, _, by simpa using hc, fun Y hY z hz ↦ ?_⟩
  have := hdata.hasAxisDataAt hmem (fun e he ↦ ((mem_part_simplexMembers_iff σ s e).1 he).1) hdom
    hφ (x := Pi.single p Y) hY (by simp) _ (z := z) hz
  simpa using this

end TangleGeneral.Higher
