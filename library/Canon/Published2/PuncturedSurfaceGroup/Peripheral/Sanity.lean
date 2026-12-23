/-
Tests for the peripheral loops of a punctured surface in a free basis.
-/
import Canon.Published2.PuncturedSurfaceGroup.Peripheral
import Canon.Published2.PuncturedSurfaceGroup.Sanity

/-!
# Tests for the peripheral loops in a free basis

An isomorphism of the group of the surface with the free group takes the loops round the punctures
to the words, and the values for the sphere with two and the torus with one puncture.
-/

namespace Published2.PuncturedSurfaceGroup.PeripheralSanity

open FreeGroup
open scoped commutatorElement

/-- The group of the surface is free on the loops of the handles and the first punctures, and the
loops round all its punctures are the given words. -/
theorem exists_mulEquiv (g n : ℕ) :
    ∃ e : PuncturedSurfaceGroup g (n + 1) ≃* FreeGroup (Generator g n),
      (∀ i, e (.of (.a i)) = .of (.a i)) ∧ (∀ i, e (.of (.b i)) = .of (.b i)) ∧
        ∀ j, e (.of (.p j)) = peripheral g n j := by
  obtain ⟨e, ha, hb, hp, hl⟩ := PuncturedSurfaceGroupSanity.exists_mulEquiv_freeGroup g n
  refine ⟨e, ha, hb, fun j => ?_⟩
  cases j using Fin.lastCases with
  | last => rw [hl, peripheral, Fin.snoc_last]
  | cast j => rw [hp, peripheral, Fin.snoc_castSucc]

/-- In the surface the product of the commutators and of all the peripheral loops is trivial. -/
theorem prod_mul_prod (g n : ℕ) :
    (List.ofFn fun i : Fin g => ⁅(of (.a i) : FreeGroup (Generator g n)), of (.b i)⁆).prod *
      (List.ofFn (peripheral g n)).prod = 1 := by
  have h : List.ofFn (peripheral g n) =
      (List.ofFn fun j => (of (.p j) : FreeGroup (Generator g n))) ++ [(relator of)⁻¹] := by
    rw [List.ofFn_succ', List.concat_eq_append]
    simp [peripheral]
  rw [h, List.prod_append, ← mul_assoc, List.prod_singleton]
  exact mul_inv_cancel _

/-- The sphere with two punctures: the two loops are inverse to each other. -/
theorem peripheral_annulus :
    peripheral 0 1 0 = of (.p 0) ∧ peripheral 0 1 1 = (of (.p 0))⁻¹ := by
  refine ⟨rfl, ?_⟩
  change (relator of)⁻¹ = _
  simp [relator]

/-- The torus with one puncture: the loop round it is `b a b⁻¹ a⁻¹`. -/
theorem peripheral_torus :
    peripheral 1 0 0 = of (.b 0) * of (.a 0) * (of (.b 0))⁻¹ * (of (.a 0))⁻¹ := by
  change (relator of)⁻¹ = _
  simp [relator, commutatorElement_def, mul_assoc]

end Published2.PuncturedSurfaceGroup.PeripheralSanity
