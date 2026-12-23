import Mathlib.GroupTheory.FreeGroup.Reduce
import Canon.Lemmas.Soergel.Invariance

/-!
# The Rouquier complex of a braid

Words of one braid have homotopy equivalent Rouquier complexes, so a braid has a Rouquier complex
up to homotopy equivalence.
-/

noncomputable section

namespace Published3

open Soergel Soergel.BimoduleComplex

variable (k : Type) [CommRing k] (n : ℕ)

/-- Homotopy equivalence as an equivalence relation on complexes of graded bimodules. -/
def bimoduleHomotopySetoid : Setoid (BimoduleComplex k n) where
  r := HomotopyEquivalent
  iseqv :=
    { refl := fun M => (HtpyEquiv.refl M).homotopyEquivalent
      symm := fun h => (htpyEquiv_iff_homotopyEquivalent.2 h).symm.homotopyEquivalent
      trans := fun h h' => ((htpyEquiv_iff_homotopyEquivalent.2 h).trans
        (htpyEquiv_iff_homotopyEquivalent.2 h')).homotopyEquivalent }

variable {n}

/-- The Rouquier complex of a braid, as a complex of graded bimodules up to homotopy equivalence:
the class of the tensor product of the complexes `B_i → R(1)` and `R(-1) → B_i` of the letters of
any word of the braid.

See more: elias-hogancamp-torus-link-homology p.17 -/
def rouquierClass (β : Braid.BraidGroup n) : Quotient (bimoduleHomotopySetoid k n) :=
  Quotient.liftOn' β (fun g => Quotient.mk _ (rouquierEH k n (FreeGroup.toWord g))) fun g g' h =>
    Quotient.sound <| homotopyEquivalent_rouquierEH_of_mk_eq k n _ _ <| by
      rw [FreeGroup.mk_toWord, FreeGroup.mk_toWord]
      exact Quotient.sound' h

/-- The class of a braid contains the complex of each of its words. -/
theorem rouquierClass_mk (w : List (Fin (n - 1) × Bool)) :
    rouquierClass k (Braid.BraidGroup.mk n (FreeGroup.mk w)) =
      Quotient.mk (bimoduleHomotopySetoid k n) (rouquierEH k n w) :=
  Quotient.sound <| homotopyEquivalent_rouquierEH_of_mk_eq k n _ _ <| by rw [FreeGroup.mk_toWord]

end Published3
