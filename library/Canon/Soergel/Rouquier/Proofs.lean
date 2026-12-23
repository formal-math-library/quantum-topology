import Canon.Soergel.Rouquier.Statements
import Canon.Lemmas.Soergel.Invariance
import Canon.Lemmas.Soergel.Hochschild

/-!
# Triply graded homology of Rouquier complexes: proofs

The Rouquier complexes of two words of the same braid are homotopy equivalent, and their triply
graded homologies have the same dimensions.
-/

namespace Soergel

/-- **Rouquier; Khovanov, Proposition 1.** If two words in the Artin generators and their inverses
represent the same braid on `n ≥ 1` strands, then their Rouquier complexes over `ℚ` are homotopy
equivalent as complexes of graded bimodules, and in every tridegree the triply graded homologies
of the two complexes have the same dimension over `ℚ`.

Route: Khovanov and Elias–Hogancamp cite Rouquier for the homotopy equivalence; here Rouquier's
relations are proved directly, over any commutative ring:
`Soergel.htpyEquiv_positiveEH_tensor_negativeEH` and
`Soergel.htpyEquiv_negativeEH_tensor_positiveEH` (the complexes of a generator and of its inverse
are inverse to each other), `Soergel.htpyEquiv_positiveEH_tensor_comm` (far commutation) and
`Soergel.htpyEquiv_positiveEH_tensor_braid` (braid relation); `Braid.BraidGroup.foldr_rel_of_mk_eq`
passes from the relations of Artin's presentation to all words, giving
`Soergel.homotopyEquivalent_rouquierEH_of_mk_eq`. Departure: instead of Rouquier's argument through
the decompositions of tensor products of the bimodules B_i, tensoring with the complex of a crossing
is identified with an explicit functor on three copies of the underlying module
(`Soergel.positiveEH_tensor`, `Soergel.negativeEH_tensor`), for which the four homotopy equivalences
are written down and checked (`Soergel.BimoduleComplex.htpyEquiv_Fp_Fm_regular`,
`Soergel.BimoduleComplex.htpyEquiv_Fm_Fp_regular`, `Soergel.BimoduleComplex.htpyEquiv_Fp_Fp_far`,
`Soergel.BimoduleComplex.htpyEquiv_Fp_braid`). The equality of dimensions then is the homotopy
invariance of Hochschild cohomology followed by homology,
`Soergel.BimoduleComplex.HomotopyEquivalent.rank_HHH_eq`. Khovanov's Theorem 1, which compares this
homology with the reduced homology of Khovanov and Rozansky, is not used, nor is the hypothesis that
n is at least 1. -/
theorem rouquierEH_homotopyEquivalent_of_mk_eq_proved (n : ℕ) (hn : 1 ≤ n)
    (w w' : List (Fin (n - 1) × Bool))
    (h : Braid.BraidGroup.mk n (FreeGroup.mk w) = Braid.BraidGroup.mk n (FreeGroup.mk w')) :
    (rouquierEH ℚ n w).HomotopyEquivalent (rouquierEH ℚ n w') ∧
      ∀ a j b : ℤ, Module.rank ℚ (HHH (rouquierEH ℚ n w) a j b) =
        Module.rank ℚ (HHH (rouquierEH ℚ n w') a j b) :=
  have e := homotopyEquivalent_rouquierEH_of_mk_eq ℚ n w w' h
  ⟨e, fun a j b => e.rank_HHH_eq a j b⟩

end Soergel
