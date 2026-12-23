import Canon.TangleGeneral.Higher.Proofs.Classes.Slope.Condition
import Canon.TangleGeneral.Higher.Proofs.CoveredSteps

/-!
# The steps of the filtration by the index covered by slope classes

One sequence of matrices of positive determinant gives slope classes which cover every step of
the filtration by the index.  So the maps into a target extend along a step as soon as each finite
meet of slope classes of such matrices attaches pairs over their unit data, and the later steps
change no maps when these pairs are forced.

## Main results

* `TangleGeneral.Higher.exists_slopeClasses`: the covering sequences.
* `TangleGeneral.Higher.good_joinMeet_slopeCondition_iff`: the meets of slope classes.
* `TangleGeneral.Higher.extendsOver_of_slopeStep`: extensions along a step.
* `TangleGeneral.Higher.isWeakEquivalence_precomp_of_slopeSteps`: **the later steps.**
-/

open CategoryTheory Simplicial Opposite HigherCat
open TangleGeneral.Local (Diagram Sub ExtendsOver)
open TangleGeneral.Continuous (MarkCondition markedSub_le_joinMeet)
open TangleGeneral.Labels (baseMap)
open Canon (mapSpace)

noncomputable section

namespace TangleGeneral.Higher

variable {k n j : ℕ}

/-- **One sequence of slope classes covers every step**: the matrices have positive
determinants. -/
theorem exists_slopeClasses (k n : ℕ) :
    ∃ g : ℕ → Matrix (Fin (k + n)) (Fin (k + n)) ℝ, (∀ i, 0 < (g i).det) ∧
      ∀ j, (filtrationCondition k n (j + 1)).IsCoveredBy fun i ↦ slopeCondition k n (g i) j := by
  obtain ⟨D, hD, hne, hdet, hcov⟩ := exists_countable_isCoveredBy_slopeCondition k n
  obtain ⟨g, rfl⟩ := hD.exists_eq_range hne
  refine ⟨g, fun i ↦ hdet _ ⟨i, rfl⟩, fun j P _ S hS p x hx ↦ ?_⟩
  obtain ⟨⟨_, i, rfl⟩, hi⟩ := hcov j P S hS p x hx
  exact ⟨i, hi⟩

/-- A meet of slope classes asks each of them. -/
theorem good_joinMeet_slopeCondition_iff {g : ℕ → Matrix (Fin (k + n)) (Fin (k + n)) ℝ}
    {v : Finset ℕ} {U : Set (Canon.Bordism.Ambient (k + (n + 1)))}
    {e : Canon.Bordism.Ambient (k + (n + 1))} {w : Mark k n} :
    (MarkCondition.joinMeet (filtrationCondition k n j) (fun i ↦ slopeCondition k n (g i) j)
      (fun _ ↦ rfl) {v}).Good U e w ↔ ∀ i ∈ v, (slopeCondition k n (g i) j).Good U e w :=
  ⟨fun h i hi ↦ h.elim filtrationCondition_le_slopeCondition fun ⟨_, hu, hg⟩ ↦
    hg i (Finset.mem_singleton.1 hu ▸ hi), fun h ↦ .inr ⟨v, Finset.mem_singleton_self v, h⟩⟩

variable {m : ℕ} {C : Diagram (k + (m + 2))} (hC : IsTangleTarget k C)

/-- **Maps over unit data extend along a step** when each finite meet of slope classes of matrices
of positive determinant attaches pairs over these data. -/
theorem extendsOver_of_slopeStep (l : ℕ)
    {T : Set (SSet.π₀ (mapSpace (markedPart k (m + 1) l).toDiagram
      (Canon.InjectiveReplacement.obj C)))}
    (h : ∀ g : ℕ → Matrix (Fin (k + (m + 1))) (Fin (k + (m + 1))) ℝ, (∀ i, 0 < (g i).det) →
      ∀ v : Finset ℕ, v.Nonempty → HasPairs (j := k + m) hC (Nat.le_add_right k (m + 1)) T
        (markedSub_le_joinMeet (G₀ := filtrationCondition k (m + 1) l)
          (Gs := fun i ↦ slopeCondition k (m + 1) (g i) l) (baseMap 0 k (m + 2))
          (fun _ ↦ rfl) {v})) :
    ExtendsOver (Canon.InjectiveReplacement.obj C) T
      (Sub.homOfLE (monotone_markedPart (k := k) (n := m + 1) l.le_succ)) :=
  have ⟨g, hg, hcov⟩ := exists_slopeClasses k (m + 1)
  extendsOver_of_coveredStep hC l (fun i ↦ slopeCondition k (m + 1) (g i) l) (fun _ ↦ rfl)
    (fun i ↦ isOpenCondition_slopeCondition (g i) l)
    (fun _ _ _ _ ↦ slopeCondition_le_filtrationCondition) (hcov l) (h g hg)

/-- **The later steps do not change the maps into a target** when the meets of slope classes
attach pairs with forced members. -/
theorem isWeakEquivalence_precomp_of_slopeSteps
    (h : ∀ l, 2 ≤ l → l < m + 3 →
      ∀ g : ℕ → Matrix (Fin (k + (m + 1))) (Fin (k + (m + 1))) ℝ, (∀ i, 0 < (g i).det) →
        ∀ v : Finset ℕ, v.Nonempty → HasPairs (j := k + m) hC (Nat.le_add_right k (m + 1)) Set.univ
          (markedSub_le_joinMeet (G₀ := filtrationCondition k (m + 1) l)
            (Gs := fun i ↦ slopeCondition k (m + 1) (g i) l) (baseMap 0 k (m + 2))
            (fun _ ↦ rfl) {v}))
    (l : ℕ) (h₂ : 2 ≤ l) (hl : l < m + 3) :
    Canon.IsWeakEquivalence (mapSpace.precomp
      (Sub.homOfLE (monotone_markedPart (k := k) (n := m + 1) l.le_succ))
      (Canon.InjectiveReplacement.obj C)) :=
  (extendsOver_of_slopeStep hC l (h l h₂ hl)).isWeakEquivalence_precomp
    (Canon.InjectiveReplacement.isInjectivelyFibrant fun K ↦ hC.kanComplex K.unop)

end TangleGeneral.Higher
