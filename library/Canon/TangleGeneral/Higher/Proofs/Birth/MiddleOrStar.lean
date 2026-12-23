import Canon.TangleGeneral.Higher.Proofs.Birth.StarMarks
import Canon.TangleGeneral.Higher.Proofs.Birth.StarMember
import Canon.TangleGeneral.Higher.Proofs.Birth.TrimStage

/-!
# A formed tangle which is not middle is a family of stars

Trimmed by the chosen rates the members of a formed tangle all have the form, hence charts, and
trimming loses no horizontal point and keeps the marks there.  So a formed tangle allowed at the
end of the step is in the middle, or has a birth on the fold of the trimmed tangle; then all
members of the trimmed tangle are stars, and stars are read at the members whatever the trimming.

## Main results

* `TangleGeneral.Higher.markedSub_trimTangle_iff`: trimming keeps a class of data.
* `TangleGeneral.Higher.exists_trimTangle_hasMemberCharts`: a formed tangle has charts trimmed.
* `TangleGeneral.Higher.mem_middle_or_isStarMember`: middle, or all members stars.
-/

open CategoryTheory Simplicial Opposite Set Canon.Bordism HigherBord HigherTangle
open CobordismGeneral
open TangleGeneral.Labels (LabelledSimplex pathStart)
open TangleGeneral.Local (Sub)
open TangleGeneral.Continuous
open TangleGeneral.Excision (le_trimLo trimHi_le)

attribute [local instance] RealGrassmannian.topology

noncomputable section

-- The forms are valued in a space of linear maps, as in Mathlib's default.
set_option maxSynthPendingDepth 3

namespace TangleGeneral.Higher

variable {k n : ℕ} {X : Type} [TopologicalSpace X] {π : C(X, Plane k (n + 1))}
  {d : (Fin (k + (n + 1)) → SimplexCategory)ᵒᵖ} {L : SimplexCategoryᵒᵖ}

/-- **Trimming keeps the marks of a class of data**: they ask nothing off the horizontal points,
and trimming loses none of these. -/
theorem markedSub_trimTangle_iff {G₀ : MarkCondition k (n + 1) (Mark k n)}
    (h₀ : IsGoodOffHorizontal π G₀) (z : ((markedTangles π (Mark k n)).obj d).obj L)
    (r : ExtSimplex L.unop.len → ℝ) (hr : ExtSimplex.IsSmooth r)
    (hr' : ∀ s, r s ∈ Ioc (0 : ℝ) 1) :
    (markedSub G₀ π).Mem (K := d) (l := L) (trimTangle
        (z : LabelledSimplex (r := 0) (pathStart (markProj π (Mark k n)))
          (fun i ↦ (d.unop i).len) L.unop.len) r hr hr') ↔ (markedSub G₀ π).Mem z := by
  rw [← unmarked_newMarking h₀]
  exact forall_congr' fun y ↦ forall_congr' fun s ↦
    not_congr (isPoint_trimTangle_iff z r hr hr' y s)

variable {p : Fin (n + 1)} {Q : CriticalData (n + 1) (FramedLabel (k + n) n) → Prop}

/-- **A formed tangle has charts after trimming**, by a smooth rate. -/
theorem exists_trimTangle_hasMemberCharts
    (hπ : ∀ x, (π x).toSubmodule = basePlane 0 k (n + 1)) (hQ : IsOpenCondition Q)
    (z : ((markedTangles π (Mark k n)).obj d).obj L)
    (hform : ∀ s, HasBirthFormNear p Q (simplexMembers (z : LabelledSimplex _ _ _) s)) :
    ∃ (r : ExtSimplex L.unop.len → ℝ) (hr : ExtSimplex.IsSmooth r)
      (hr' : ∀ s, r s ∈ Ioc (0 : ℝ) 1),
      HasMemberCharts (trimTangle (z : LabelledSimplex (r := 0)
        (pathStart (markProj π (Mark k n))) (fun i ↦ (d.unop i).len) L.unop.len)
          r hr hr').toPBordSimplex p := by
  let Z := memberwisePart (π := π) (V := Mark k n) (HasBirthFormNear p Q) d
  let u : (Z : SSet).obj L := ⟨z, hform⟩
  exact ⟨_, _, _, hasMemberCharts_of_hasBirthForm _
    (hasBirthForm_trimmedAt_one hπ hQ (Z := Z) (fun w s ↦ w.2 s) u)⟩

/-- **Middle or stars**: a formed tangle allowed at the end of the step of an axis is in the middle
of the step, or all its members are stars. -/
theorem mem_middle_or_isStarMember (hn : 1 ≤ n)
    (hπ : ∀ x, (π x).toSubmodule = basePlane 0 k (n + 1)) (hQ : IsOpenCondition Q)
    (z : ((markedTangles π (Mark k n)).obj d).obj L)
    (hform : ∀ s, HasBirthFormNear p Q (simplexMembers (z : LabelledSimplex _ _ _) s))
    (hall : (markedSub (filtrationCondition k n ((p : ℕ) + 2)) π).Mem z) :
    (markedSub (middleCondition k n ((p : ℕ) + 1)) π).Mem z ∨
      z ∈ (memberwisePart (π := π) (V := Mark k n) IsStarMember d).obj L := by
  obtain ⟨r, hr, hr', hc⟩ := exists_trimTangle_hasMemberCharts hπ hQ z hform
  let σ : LabelledSimplex (r := 0) (pathStart (markProj π (Mark k n))) (fun i ↦ (d.unop i).len)
    L.unop.len := z
  let σ' := trimTangle σ r hr hr'
  have hall' : ∀ s, IsMarkedAt (filtrationCondition k n ((p : ℕ) + 2)) (simplexMembers σ' s) :=
    (markedSub_trimTangle_iff (isGoodOffHorizontal_classCondition _ _) z r hr hr').2 hall
  by_cases hb : ∃ s₀ X₀, X₀ ∈ foldSet σ'.toPBordSimplex s₀ ∧
      deriv (fun Y ↦ foldValue σ'.toPBordSimplex (Y, s₀)) X₀ = 0 ∧
      iteratedDeriv 2 (fun Y ↦ foldValue σ'.toPBordSimplex (Y, s₀)) X₀ = 0
  · obtain ⟨s₀, X₀, hX₀, h₁, h₂⟩ := hb
    refine Or.inr fun s ↦ (isStarMember_simplexMembers_iff σ σ'.toPBordSimplex rfl
      (fun i j t ↦ (le_trimLo (hr' t).2 ((σ.I i).lt j t).le).trans_eq
        (rateTimes_eq r hr hr' σ.I i j t).1.symm)
      (fun i j t ↦ (rateTimes_eq r hr hr' σ.I i j t).2.trans_le
        (trimHi_le (hr' t).2 ((σ.I i).lt j t).le)) (fun j t ↦ ?_) hn hc s).2
        (hc.isStarAt_of_birth hn hX₀ h₁ h₂ s)
    show (rateTimes r hr hr' σ.I _).a j t + (rateTimes r hr hr' σ.I _).b j t = _
    simp only [rateTimes, trimTimes]
    ring
  · push Not at hb
    exact Or.inl ((markedSub_trimTangle_iff (isGoodOffHorizontal_classCondition _ _) z r hr hr').1
      ((forall_isMarkedAt_middle_iff σ' hn hc hall').2 hb))

end TangleGeneral.Higher
