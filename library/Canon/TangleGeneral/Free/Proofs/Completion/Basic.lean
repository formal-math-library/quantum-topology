import Canon.TangleGeneral.Free.Proofs.Completion.Adjoints
import Canon.TangleGeneral.Free.Proofs.Completion.Contractible
import Canon.TangleGeneral.Free.Proofs.Completion.DwyerKan
import Canon.TangleGeneral.Free.Proofs.Completion.Inner

/-!
# A completion with duals

A connected `(k + n)`-fold Segal space of Kan complexes whose cells have adjoints in every
injectively fibrant space under it is Dwyer–Kan equivalent to a `k`-monoidal complete `n`-fold
Segal space with adjoints.

## Main results

* `TangleGeneral.Free.exists_isDwyerKanEquivalence_isKMonoidal_hasAdjoints`
-/

open CategoryTheory Simplicial Opposite HigherCat

namespace TangleGeneral.Free

/-- **A connected Segal space whose cells acquire adjoints has a monoidal completion with
duals.** -/
theorem exists_isDwyerKanEquivalence_isKMonoidal_hasAdjoints {k n : ℕ}
    {T₀ : NUpleSimplicialSpace.{0} (k + n)} (hS : IsNFoldSegal T₀)
    (hK : ∀ K, SSet.KanComplex (T₀.obj K)) (hJ : ∀ j, j + 1 = k → IsJConnected j T₀)
    (hcell : ∀ (R : NUpleSimplicialSpace.{0} (k + n)) (Φ : T₀ ⟶ R),
      Canon.IsInjectivelyFibrant R → ∀ j, 1 ≤ j → j < k + n → ∀ x,
        Canon.MultiSimplicialSpace.HasAdjointsAt j R
          ((Φ.app (op (Canon.MultiSimplex.cell j (k + n)))).app _ x)) :
    ∃ (T : NUpleSimplicialSpace.{0} (k + n)) (c : T₀ ⟶ T),
      IsDwyerKanEquivalence c ∧ IsKMonoidal k 0 T ∧ HasAdjoints T := by
  obtain ⟨T, c, hc, hT⟩ := exists_innerCompletion hS hK fun L i hi hLi =>
    isWeakEquivalence_toUnit_of_zero hS hJ (Nat.le_add_right k n) L hi hLi
  refine ⟨T, c, isDwyerKanEquivalence_of_isInnerCompletion hc hK (fun K => hT.1.2.1 K.unop)
    (fun L i hi hLi => isWeakEquivalence_toUnit_of_zero hS hJ (Nat.le_add_right k n) L hi hLi)
    (fun L i hi hLi =>
      isWeakEquivalence_toUnit_of_zero hT.1.1 hT.2 (Nat.le_add_right k n) L hi hLi), hT,
    hasAdjoints_of_innerCompletion hc hT hcell⟩

end TangleGeneral.Free
