/-
The q-character of a finite-dimensional module and that of its restriction to the Borel algebra.
-/
import Canon.GarsideBaxter.CategoryO
import Canon.QuantumGroup.QuantumAffineQCharacter
import Canon.QuantumGroup.QuantumAffineQCharacter.BorelComparison
import Canon.QuantumInvariant.WeightForm
import Mathlib.GroupTheory.OrderOfElement

/-!
# The two definitions of the q-character

`QuantumAffine.qCharacter` counts joint generalised eigenspaces of all the `φ^±_{i,±n}` and is a
Laurent polynomial in the `Y_{i,a}`.  `GarsideBaxter.Borel.qCharacter` counts the ℓ-weight spaces of
a module over the Borel algebra, which has the `φ^+_{i,n}` alone.
-/

namespace ComparisonTheorems.QCharacter

open Module QuantumGroup QuantumGroup.QuantumAffine
open scoped ModuleCat

/-- **The q-character of a finite-dimensional module is that of its restriction to the Borel
algebra.** Let `C` belong to a simple Lie algebra and let `q` be no root of unity.  The Borel
algebra contains every `φ^+_{i,n}`, `n ≥ 0`, and different monomials `m` have different ℓ-weights
`m(φ(z))`.

A finite-dimensional type 1 module `V` over the quantum affine algebra restricts to an object of
category `O`.  The ℓ-weight space of `m(φ(z))` in it has the dimension of the joint generalised
eigenspace `V_m` of all `φ^±_{i,±n}`, and every other ℓ-weight space is zero.  So the q-character
`∑ dim V_Ψ [Ψ]` of the restriction is the image of `∑ dim V_m m` under `m ↦ [m(φ(z))]`, and of no
other Laurent polynomial in the `Y_{i,a}`.

Catalogue: qt-thm-w-std-bridge-1-6-q-character
First proved or stated (we believe): Frenkel, Reshetikhin (1999), The q-characters of representations of quantum affine algebras; Hernandez, Jimbo (2012), Asymptotic representations and Drinfeld rational fractions.
See more: frenkel-hernandez-baxter-s-relations p.11
Convention: the symmetrisers are coprime, as in the source; the Frenkel–Reshetikhin q-character is the source's `χ_q(V)`, and written in the `Y_{i,a}` it is the Laurent polynomial with that image. -/
theorem qCharacter_restrict {I : Type} [Fintype I] [DecidableEq I] (C : CartanDatum I) (q : ℂˣ)
    (hC : C.IsSimple) (hq : ¬ IsOfFinOrder q) :
    (∀ (i : I) (n : ℕ), toLoop C q (phi C q 1 i n) ∈ borel C q) ∧
    Function.Injective (evalPhi C q) ∧
    ∀ V : TypeOneModule C q,
      QuantumAffine.Borel.IsCategoryO C q (QuantumAffine.Borel.restrict C q V) ∧
      (∀ m : I × ℂˣ →₀ ℤ,
        finrank ℂ (GarsideBaxter.Borel.lWeightSpace C q (QuantumAffine.Borel.restrict C q V)
          (evalPhi C q m)) = finrank ℂ (lWeightSpace C q V m)) ∧
      (∀ Ψ ∉ Set.range (evalPhi C q),
        GarsideBaxter.Borel.lWeightSpace C q (QuantumAffine.Borel.restrict C q V) Ψ = ⊥) ∧
      GarsideBaxter.Borel.qCharacter C q (QuantumAffine.Borel.restrict C q V) =
        (qCharacter C q V).coeff.sum
          (fun m c => c • GarsideBaxter.Borel.lClass (evalPhi C q m)) ∧
      ∀ χ : QCharacterRing I,
        GarsideBaxter.Borel.qCharacter C q (QuantumAffine.Borel.restrict C q V) =
            χ.coeff.sum (fun m c => c • GarsideBaxter.Borel.lClass (evalPhi C q m)) →
          χ = qCharacter C q V :=
  sorry

end ComparisonTheorems.QCharacter
