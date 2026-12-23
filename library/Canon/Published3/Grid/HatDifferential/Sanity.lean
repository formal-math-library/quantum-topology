import Canon.Published3.Grid.HatDifferential
import Canon.Grid.HatTau.Sanity

/-!
# Tests for the differential of the hat grid complex

* The formula of the source on the grid states; the square is zero.
* The diagram of the unknot of grid number two: one state goes to the other times the remaining
  variable, and the other one goes to zero.
-/

namespace Published3.Grid.HatDifferentialTest

open _root_.Grid Grid.Diagram MvPolynomial

variable {n : ℕ}

/-- The differential of a grid state counts the empty rectangles without the `O` of the column
`i`. -/
theorem apply_state (G : Grid.Diagram n) (i : Fin n) (x : Equiv.Perm (Fin n)) :
    hatDifferential G i ((IsHatTau.varMultiples n i).mkQ (Finsupp.single x 1)) =
      ∑ r ∈ Finset.univ.filter (fun r : EmptyRectB n => r.src = x ∧ r.rect.chain (i, G.O i) = 0),
        (IsHatTau.varMultiples n i).mkQ (Finsupp.single r.tgt
          (∏ j ∈ Finset.univ.erase i, (X j : MvPolynomial (Fin n) (ZMod 2)) ^
            (r.rect.chain (j, G.O j)).toNat)) := by
  have h := HatTauSanity.differential_mkQ_single G i x 1
  simp only [one_mul] at h
  exact h

/-- The square of the differential is zero. -/
theorem comp_self (G : Grid.Diagram n) (i : Fin n) :
    hatDifferential G i ∘ₗ hatDifferential G i = 0 :=
  HatTauSanity.differential_comp_self G i

/-- The diagram of the unknot of grid number two with its `O`s on the diagonal, without the variable
of the first column: the state on the diagonal goes to the other one times the variable of the
second column. -/
theorem unknot_one : hatDifferential unknotTwo 0
    ((IsHatTau.varMultiples 2 0).mkQ (Finsupp.single 1 1)) =
      (IsHatTau.varMultiples 2 0).mkQ (Finsupp.single (Equiv.swap 0 1) (X 1)) := by
  rw [hatDifferential, HatTauSanity.differential_mk, unknotTwo_differential_single_one, mul_one,
    Finsupp.single_add, map_add, add_eq_right]
  exact (Submodule.Quotient.mk_eq_zero _).2 ((HatTauSanity.single_mem_varMultiples_iff 0 _ _).2
    dvd_rfl)

/-- The other state is a cycle. -/
theorem unknot_swap : hatDifferential unknotTwo 0
    ((IsHatTau.varMultiples 2 0).mkQ (Finsupp.single (Equiv.swap 0 1) 1)) = 0 := by
  rw [hatDifferential, HatTauSanity.differential_mk, unknotTwo_differential_single_swap, map_zero]

end Published3.Grid.HatDifferentialTest
