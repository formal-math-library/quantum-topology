/-
Proof of the first part of Costello's Theorem A.
-/
import Canon.Lemmas.ChainFactorization.OpenPresentation.HomotopyInverse
import Canon.Lemmas.StatementNotions.OpenModuli.ModuliChains.Proofs.CellularModel
import Canon.StatementNotions.OpenModuli.ModuliChains.Statements

/-!
# Open TCFTs and Calabi–Yau categories

The proof of the first part of Theorem A of Costello's paper on topological conformal field
theories and Calabi–Yau categories.
-/

universe u

namespace ChainFactorization

open StatementNotions.OpenModuli

/-- The chains on the moduli spaces of open surfaces are compared with the cellular category of
open surfaces, whose theories are the extended Calabi–Yau categories.

Route: Lemma 7.3.4 of the source, with the results that it cites. Theorem 4.4.3 (quasi-isomorphic
categories have the same theories) is `isHomotopyEquivalent_of_isQuasiFullyFaithful`. Theorem 6.2.3
(generators and relations of the cellular category) enters through
`areHomotopyInverse_extendedCategory`. For Lemma 6.1.7 (the cellular category is quasi-isomorphic
to the chains on moduli spaces), here `isHomotopyEquivalent_open`, we depart from the source, which
takes cells of a moduli space of surfaces with nodes: a cell becomes a chain of systems of arcs that
cut a surface into discs (`isQuasiFullyFaithful_discSystem`). Such systems on a given surface form a
contractible space (`isQuasiFullyFaithful_flaggedSurfacesToSurfaces`), as do the complex structures
on a surface with such a system (`isQuasiFullyFaithful_flaggedSurfacesToFlags`);
`ModuliChains.isHomotopyEquivalent_orientationTheory` passes to coefficients in powers of the
determinant lines. -/
theorem openTCFT_isHomotopyEquivalent_calabiYau_proved (K : Type u) [Field K] [CharZero K] (d : ℤ)
    (L : Type u) :
    IsHomotopyEquivalent (C := FieldTheory.{u, u, u, u} K (ModuliChains K d L))
      (D := UnitalExtendedCalabiYau.{u, u, u} K L d) (theoryQuasiIso K (ModuliChains K d L))
      UnitalExtendedCalabiYau.quasiIso :=
  IsHomotopyEquivalent.trans (isHomotopyEquivalent_open K d L)
    ⟨_, _, areHomotopyInverse_extendedCategory K d L⟩

end ChainFactorization
