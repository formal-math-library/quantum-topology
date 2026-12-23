/-
Tests for the weeds `C` and `F`.
-/
import Canon.Lemmas.Links2.PrincipalGraphPair.Basic
import Canon.Published2.PrincipalGraphPair.Weeds
import Mathlib.Tactic.IntervalCases

/-!
# Tests for the weeds `C` and `F`

Up to depth seven the weeds are like the pair of principal graphs of a subfactor: away from the last
depth the associativity constraint holds, and the two graphs have equally many loops of length up to
fourteen at their base vertices. At the last depth the constraint fails, so the weeds have to be
continued.
-/

namespace Published2.PrincipalGraphPair.WeedsSanity

/-- Property. Away from the last depth the weed `C` satisfies the associativity constraint. -/
theorem assoc_weedC (x y : Fin 11 ⊕ Fin 13)
    (hx : x ∉ ({.inl 9, .inl 10, .inr 11, .inr 12} : Finset (Fin 11 ⊕ Fin 13)))
    (hy : y ∉ ({.inl 9, .inl 10, .inr 11, .inr 12} : Finset (Fin 11 ⊕ Fin 13))) :
    ∑ z, weedC.adj x z * weedC.adj (weedC.dual z) (weedC.dual y) =
      ∑ z, weedC.adj (weedC.dual x) (weedC.dual z) * weedC.adj z y := by
  revert x y
  decide

/-- Property. Away from the last depth the weed `F` satisfies the associativity constraint. -/
theorem assoc_weedF (x y : Fin 15 ⊕ Fin 13)
    (hx : x ∉ ({.inl 12, .inl 13, .inl 14, .inr 10, .inr 11, .inr 12} : Finset (Fin 15 ⊕ Fin 13)))
    (hy : y ∉ ({.inl 12, .inl 13, .inl 14, .inr 10, .inr 11, .inr 12} : Finset (Fin 15 ⊕ Fin 13))) :
    ∑ z, weedF.adj x z * weedF.adj (weedF.dual z) (weedF.dual y) =
      ∑ z, weedF.adj (weedF.dual x) (weedF.dual z) * weedF.adj z y := by
  revert x y
  decide

/-- Not an example. The weed `C` itself does not satisfy the associativity constraint. -/
theorem not_isAssociative_weedC : ¬ weedC.IsAssociative := by
  rw [isAssociative_iff]
  decide

/-- Not an example. The weed `F` itself does not satisfy the associativity constraint. -/
theorem not_isAssociative_weedF : ¬ weedF.IsAssociative := by
  rw [isAssociative_iff]
  decide

/-- Property. The two graphs of the weed `C` have equally many loops of length at most fourteen at
their base vertices. -/
theorem loops_weedC (n : ℕ) (hn : n ≤ 7) :
    ((Matrix.of weedC.principal.adj) ^ (2 * n)) 0 0 =
      ((Matrix.of weedC.dualPrincipal.adj) ^ (2 * n)) 0 0 := by
  interval_cases n <;> decide +kernel

/-- Property. The two graphs of the weed `F` have equally many loops of length at most fourteen at
their base vertices. -/
theorem loops_weedF (n : ℕ) (hn : n ≤ 7) :
    ((Matrix.of weedF.principal.adj) ^ (2 * n)) 0 0 =
      ((Matrix.of weedF.dualPrincipal.adj) ^ (2 * n)) 0 0 := by
  interval_cases n <;> decide +kernel

end Published2.PrincipalGraphPair.WeedsSanity
