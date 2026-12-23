import Canon.Soergel.CartanRouquier.Statements
import Canon.Lemmas.Soergel.Cartan.CellForestModel

/-!
# Faithfulness of Rouquier's braid group action in finite type: proofs

The complexes of words satisfy the braid relations, and for a Cartan datum of finite type the
cells on the forest of its letters detect every non-trivial braid by their anchors.
-/

namespace Soergel

open QuantumGroup BimoduleComplex

/-- **Rouquier; Brav–Thomas; Jensen, Corollary on the faithfulness of the 2-braid group.** For a
Cartan datum of finite simply-laced type, over the complex numbers, two words in the generators
and their inverses have homotopy equivalent Rouquier complexes exactly when they are the same
braid.

Route: Rouquier's homomorphism is proved directly: `Soergel.cartanPositive_tensor_cartanNegative`
and `Soergel.cartanNegative_tensor_cartanPositive` (inverses), and
`Soergel.htpyEquiv_rouquierCartan_braid` (braid relations);
`Soergel.isSoergelComplex_rouquierCartan` gives the Soergel bimodules and
`Soergel.htpyEquiv_rouquierCartan_append` the tensor products. Jensen draws the corollary from the
faithfulness of the action on his cell module, here `Soergel.CellModel.mk_eq_one` with the assembly
`Soergel.rouquierCartan_faithful_of_cellModel`, and that from his theorem on the anchors of a
positive braid, here `Soergel.CellModel.system`. For the fractions of the Artin group
(Brieskorn–Saito, Deligne) that he cites the lemma is
`QuantumGroup.CartanDatum.exists_inv_mul_of_mem_closure`, and his anchors are those of
`CellAction.CellComplex.Anchor`, with the criterion `Anchor.System.eq_one_of_fraction`. Departures:
his categorified cell module, which rests on Soergel's Hom formula, Soergel's conjecture
(Elias–Williamson) and Kazhdan–Lusztig cells, is replaced by explicit cyclic modules over the
polynomial ring, `Soergel.exists_cellModel`, and the perverse filtration of minimal complexes
(Bar-Natan, Krull–Schmidt) by the anchor rules for cones, `Soergel.CellModel.system`; of the Garside
normal form (Michel) only the fractions are used. The simply-laced hypothesis is not used. -/
theorem rouquierCartan_faithful_simplyLaced_proved {n : ℕ} (C : CartanDatum (Fin n))
    (hfin : C.cartan.IsFiniteTypeCartan)
    (_hlaced : ∀ i j, i ≠ j → C.cartan i j = 0 ∨ C.cartan i j = -1) :
    (∀ w, IsSoergelComplex ℂ (C.rootRealization ℂ) (rouquierCartan ℂ (C.rootRealization ℂ) w)) ∧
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
        PresentedGroup.mk C.coxeterMatrix.braidRelationsSet (FreeGroup.mk w')) :=
  rouquierCartan_faithful_of_cellModel (exists_cellModel ℂ hfin).some hfin

/-- **Rouquier; Jensen, Corollary on the faithfulness of the 2-braid group.** For a Cartan datum
of finite type, over a field of characteristic zero, the Rouquier complexes with `R(±1)` in
homological degree zero give a faithful action of the Artin group of the Weyl group.

Route: Rouquier's homomorphism is proved directly: `Soergel.cartanPositive_tensor_cartanNegative`
and `Soergel.cartanNegative_tensor_cartanPositive` (inverses), and
`Soergel.htpyEquiv_rouquierCartan_braid` (braid relations);
`Soergel.htpyEquiv_rouquierCartan_shift_append` moves the tensor products by the exponent sum, which
`Soergel.wordExponent_eq_zero` shows to vanish for a complex equivalent to the unit. Jensen draws
the corollary from the faithfulness of the action on his cell module, here
`Soergel.CellModel.mk_eq_one` with the assembly `Soergel.rouquierCartanShift_faithful_of_cellModel`,
and that from his theorem on the anchors of a positive braid, here `Soergel.CellModel.system`. For
the fractions of the Artin group (Brieskorn–Saito, Deligne) that he cites the lemma is
`QuantumGroup.CartanDatum.exists_inv_mul_of_mem_closure`, and his anchors are those of
`CellAction.CellComplex.Anchor`, with the criterion `Anchor.System.eq_one_of_fraction`. Departures:
his categorified cell module, which rests on Soergel's Hom formula, Soergel's conjecture
(Elias–Williamson) and Kazhdan–Lusztig cells, is replaced by explicit cyclic modules over the
polynomial ring, `Soergel.exists_cellModel`, with the levels of the unique multiple edge of a
component as further vertices, and the perverse filtration of minimal complexes (Bar-Natan,
Krull–Schmidt) by the anchor rules for cones, `Soergel.CellModel.system`; of the Garside normal form
(Michel) only the fractions are used. -/
theorem rouquierCartanCentred_faithful_proved (k : Type) [Field k] [CharZero k] {n : ℕ}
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
        PresentedGroup.mk C.coxeterMatrix.braidRelationsSet (FreeGroup.mk w')) :=
  rouquierCartanShift_faithful_of_cellModel (exists_cellModel k hfin).some hfin

end Soergel
