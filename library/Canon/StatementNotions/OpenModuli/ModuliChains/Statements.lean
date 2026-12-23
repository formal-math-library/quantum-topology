/-
Statement of the first part of Costello's Theorem A.
-/
import Canon.ChainFactorization.CalabiYau.Extended
import Canon.ChainFactorization.FieldTheory
import Canon.ChainFactorization.HomotopyEquivalence
import Canon.StatementNotions.OpenModuli.ModuliUnion

/-!
# Open TCFTs and Calabi–Yau categories

The statement of the first part of Theorem A of Costello's paper on topological conformal field
theories and Calabi–Yau categories.
-/

universe u

noncomputable section

namespace ChainFactorization

open StatementNotions.OpenModuli (ModuliChains)

/-- Open TCFTs of dimension `d` with branes in `Λ`, which are the symmetric monoidal functors to
complexes from the category of chains on the moduli spaces of open surfaces, and unital extended
Calabi–Yau A∞ categories of dimension `d` with objects `Λ` are homotopy equivalent.

Convention: neither side asks anything at ∅ (p. 21); units are strict: the unit law of discs (7.3.3) is an equation between maps of values.

Catalogue: qt-thm-w-costello-s-theorem-a-1-open-tcfts-correspond-to
First proved or stated (we believe): Costello (2007), Topological conformal field theories and Calabi-Yau categories. -/
theorem openTCFT_isHomotopyEquivalent_calabiYau (K : Type u) [Field K] [CharZero K] (d : ℤ)
    (L : Type u) :
    IsHomotopyEquivalent (C := FieldTheory.{u, u, u, u} K (ModuliChains K d L))
      (D := UnitalExtendedCalabiYau.{u, u, u} K L d) (theoryQuasiIso K (ModuliChains K d L))
      UnitalExtendedCalabiYau.quasiIso := sorry

end ChainFactorization

end
