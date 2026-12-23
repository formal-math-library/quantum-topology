import Mathlib.Analysis.Complex.Basic
import Canon.Cluster.CartanCounterpart
import Canon.GroupTheory.Coxeter.Basic
import Canon.RootSystem.CoxeterMatrix
import Canon.Soergel.CartanRouquier
import Canon.Soergel.Homotopy
import Canon.Soergel.RootRealization

/-!
# Faithfulness of Rouquier's braid group action in finite type

For a Cartan datum of finite type, on its Cartan realization, the Rouquier complexes define a
homomorphism from the Artin group of the Weyl group to the isomorphism classes of invertible
objects in the bounded homotopy category of Soergel bimodules, and this homomorphism is
injective.

A word `w` is a list of pairs `(i, e)`, `(i, true)` for the generator `σ_i` and `(i, false)` for
its inverse; its braid is the class of `FreeGroup.mk w` in `C.coxeterMatrix.BraidGroup`.
-/

namespace Soergel

open QuantumGroup BimoduleComplex

/-- Faithfulness of the 2-braid group for a Cartan datum of finite simply-laced type (the types
`A_n`, `D_n`, `E_6`, `E_7`, `E_8` and their products) in its Cartan realization over the complex
numbers, which in finite type is the reflection representation. With `B_s` in
homological degree zero in both elementary complexes, the complex of every word is a bounded
complex of Soergel bimodules, concatenation of words is the tensor product over `R` up to
homotopy equivalence, and two words have homotopy equivalent complexes exactly when they
represent the same braid: so `σ_s ↦ [F_s]`, `σ_s⁻¹ ↦ [F_s⁻¹]` is a well-defined homomorphism to
isomorphism classes of invertible objects with trivial kernel. Hence also braids with
isomorphic actions by tensoring are equal.

Catalogue: qt-thm-w-injectivity-of-rouquier-s-braid-group-homomorphi
First proved or stated (we believe): Rouquier (2004), Categorification of the braid groups [complexes, braid relations, faithfulness conjecture]; Khovanov, Seidel (2002), Quivers, Floer cohomology, and braid group actions [faithfulness, type A]; Brav, Thomas (2011), Braid groups and Kleinian singularities [faithfulness, simply-laced finite type]. -/
theorem rouquierCartan_faithful_simplyLaced {n : ℕ} (C : CartanDatum (Fin n))
    (hfin : C.cartan.IsFiniteTypeCartan)
    (hlaced : ∀ i j, i ≠ j → C.cartan i j = 0 ∨ C.cartan i j = -1) :
    (∀ w, IsSoergelComplex ℂ (C.rootRealization ℂ)
      (rouquierCartan ℂ (C.rootRealization ℂ) w)) ∧
    (∀ w w', (rouquierCartan ℂ (C.rootRealization ℂ) (w ++ w')).HomotopyEquivalent
      ((rouquierCartan ℂ (C.rootRealization ℂ) w).tensor
        (rouquierCartan ℂ (C.rootRealization ℂ) w'))) ∧
    (∀ w w', (rouquierCartan ℂ (C.rootRealization ℂ) w).HomotopyEquivalent
        (rouquierCartan ℂ (C.rootRealization ℂ) w') ↔
      PresentedGroup.mk C.coxeterMatrix.braidRelationsSet (FreeGroup.mk w) =
        PresentedGroup.mk C.coxeterMatrix.braidRelationsSet (FreeGroup.mk w')) ∧
    (∀ w, (rouquierCartan ℂ (C.rootRealization ℂ) w).HomotopyEquivalent (regular ℂ n) →
      PresentedGroup.mk C.coxeterMatrix.braidRelationsSet (FreeGroup.mk w) = 1) ∧
    (∀ w w', (∀ M, IsSoergelComplex ℂ (C.rootRealization ℂ) M →
        ((rouquierCartan ℂ (C.rootRealization ℂ) w).tensor M).HomotopyEquivalent
          ((rouquierCartan ℂ (C.rootRealization ℂ) w').tensor M)) →
      PresentedGroup.mk C.coxeterMatrix.braidRelationsSet (FreeGroup.mk w) =
        PresentedGroup.mk C.coxeterMatrix.braidRelationsSet (FreeGroup.mk w')) := sorry

/-- Faithfulness of Rouquier's braid group action for finite Weyl groups over a field of
characteristic zero, in the Cartan realization, which in finite type is the reflection
representation. Here `Φ w` is the Rouquier complex of the word `w`, which has `B_s` in homological
degree zero for every letter, moved so that `R(±1)` is there instead: a positive letter gives
`B_s → R(1)` in degrees `-1` and `0`, a negative one `R(-1) → B_s` in degrees `0` and `1`, and a
word is moved by minus its exponent sum. The complex of every word is a bounded complex of Soergel
bimodules, concatenation of words is the tensor product over `R` up to homotopy equivalence, two
words have homotopy equivalent complexes exactly when they represent the same braid, a complex
equivalent to `R` comes from the trivial braid only, and the action on bounded complexes of
Soergel bimodules by tensoring is faithful.

Catalogue: qt-thm-w-faithfulness-of-rouquier-s-braid-group-action-fo
First proved or stated (we believe): Rouquier (2004), Categorification of the braid groups [complexes, braid relations, faithfulness conjecture]; Jensen (2015), The 2-braid group and Garside normal form [faithfulness, finite type]. -/
theorem rouquierCartanCentred_faithful (k : Type) [Field k] [CharZero k] {n : ℕ}
    (C : CartanDatum (Fin n)) (hfin : C.cartan.IsFiniteTypeCartan) :
    let Φ : List (Fin n × Bool) → BimoduleComplex k n := fun w =>
      (rouquierCartan k (C.rootRealization k) w).shift 0
        (-(w.map fun x => if x.2 then (1 : ℤ) else -1).sum)
    (∀ w, IsSoergelComplex k (C.rootRealization k) (Φ w)) ∧
    (∀ w w', (Φ (w ++ w')).HomotopyEquivalent ((Φ w).tensor (Φ w'))) ∧
    (∀ w w', (Φ w).HomotopyEquivalent (Φ w') ↔
      PresentedGroup.mk C.coxeterMatrix.braidRelationsSet (FreeGroup.mk w) =
        PresentedGroup.mk C.coxeterMatrix.braidRelationsSet (FreeGroup.mk w')) ∧
    (∀ w, (Φ w).HomotopyEquivalent (regular k n) →
      PresentedGroup.mk C.coxeterMatrix.braidRelationsSet (FreeGroup.mk w) = 1) ∧
    (∀ w w', (∀ M, IsSoergelComplex k (C.rootRealization k) M →
        ((Φ w).tensor M).HomotopyEquivalent ((Φ w').tensor M)) →
      PresentedGroup.mk C.coxeterMatrix.braidRelationsSet (FreeGroup.mk w) =
        PresentedGroup.mk C.coxeterMatrix.braidRelationsSet (FreeGroup.mk w')) := sorry

end Soergel
