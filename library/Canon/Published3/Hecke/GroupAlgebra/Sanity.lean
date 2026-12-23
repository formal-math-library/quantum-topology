/-
Tests for the Hecke algebra at q = 1.
-/
import Canon.Hecke.BraidHom
import Canon.Lemmas.Braid.Perm
import Canon.Lemmas.Hecke.Rank
import Canon.Lemmas.Hecke.SkeinDescent
import Canon.Lemmas.Homfly.BraidQuot
import Canon.Published3.Hecke.GroupAlgebra
import Mathlib.Algebra.MonoidAlgebra.Module
import Mathlib.LinearAlgebra.Dimension.OrzechProperty

/-!
# Tests for `Published3.heckeToGroupAlgebra`

* A braid has the same image in the group algebra as its permutation.
* The map is an isomorphism onto the group algebra of the symmetric group.
* On two strands the generator goes to the transposition, and on three strands the product of the
  two generators goes to the permutation `0 ↦ 1 ↦ 2 ↦ 0`.
-/

namespace Published3
namespace HeckeToGroupAlgebraSanity

open HeckeAlgebraB Braid Equiv

variable (R : Type*) [CommRing R]

/-- Property: the image of the class of a braid is the permutation of the braid. -/
theorem heckeToGroupAlgebra_braidHom [Invertible (1 : R)] (n : ℕ) (β : BraidGroup n) :
    heckeToGroupAlgebra R n (braidHom 0 1 n β) =
      MonoidAlgebra.of R (Perm (Fin n)) (BraidGroup.toPerm n β) := by
  have h : (heckeToGroupAlgebra R n : HeckeAlgebraB R 0 1 n →* _).comp (braidHom 0 1 n) =
      (MonoidAlgebra.of R (Perm (Fin n))).comp (BraidGroup.toPerm n) :=
    BraidGroup.monoidHom_ext fun i => by
      rw [MonoidHom.comp_apply, MonoidHom.comp_apply, braidHom_σ, BraidGroup.toPerm,
        BraidGroup.lift_σ]
      exact lift_T 0 1 _ _ _ _ i
  exact congrArg (fun f : BraidGroup n →* _ => f β) h

/-- Value: on two strands the generator goes to the transposition. -/
theorem heckeToGroupAlgebra_two :
    heckeToGroupAlgebra ℤ 2 (T 0 1 (n := 2) (0 : Fin 1)) = MonoidAlgebra.single (swap 0 1) 1 :=
  lift_T 0 1 _ _ _ _ _

/-- Value: on three strands the product of the first and the second generator goes to the
permutation `0 ↦ 1 ↦ 2 ↦ 0`. -/
theorem heckeToGroupAlgebra_three_mul :
    heckeToGroupAlgebra ℤ 3 (T 0 1 (n := 3) (0 : Fin 2) * T 0 1 (n := 3) (1 : Fin 2)) =
      MonoidAlgebra.single (finRotate 3) 1 := by
  have h : finRotate 3 = BraidGroup.adjSwap 3 (0 : Fin 2) * BraidGroup.adjSwap 3 (1 : Fin 2) := by
    decide
  rw [h, map_mul]
  exact (congrArg₂ (· * ·) (lift_T 0 1 _ _ _ _ _) (lift_T 0 1 _ _ _ _ _)).trans
    (map_mul (MonoidAlgebra.of ℤ (Perm (Fin 3))) _ _).symm

/-- Property: the map is an isomorphism onto the group algebra of the symmetric group. -/
theorem bijective_heckeToGroupAlgebra (n : ℕ) :
    Function.Bijective (heckeToGroupAlgebra R n) := by
  have := invertibleOne (α := R)
  have hsurj : Function.Surjective (heckeToGroupAlgebra R n) := fun y => by
    induction y using MonoidAlgebra.induction_on with
    | of g =>
      obtain ⟨β, rfl⟩ := BraidGroup.toPerm_surjective n g
      exact ⟨_, heckeToGroupAlgebra_braidHom R n β⟩
    | add f g hf hg =>
      obtain ⟨x, rfl⟩ := hf
      obtain ⟨y, rfl⟩ := hg
      exact ⟨x + y, map_add _ x y⟩
    | smul r f hf =>
      obtain ⟨x, rfl⟩ := hf
      exact ⟨r • x, map_smul _ r x⟩
  have hfree := free R 0 1 n
  have hfin := finite R 0 1 n
  have hfree' : Module.Free R (MonoidAlgebra R (Perm (Fin n))) :=
    Module.Free.of_basis (MonoidAlgebra.basis (Perm (Fin n)) R)
  have hfin' : Module.Finite R (MonoidAlgebra R (Perm (Fin n))) :=
    Module.Finite.of_basis (MonoidAlgebra.basis (Perm (Fin n)) R)
  rcases subsingleton_or_nontrivial R with h | h
  · have := Module.subsingleton R (HeckeAlgebraB R 0 1 n)
    exact ⟨Function.injective_of_subsingleton _, hsurj⟩
  · refine OrzechProperty.bijective_of_surjective_of_finrank_le
      (heckeToGroupAlgebra R n).toLinearMap hsurj ?_
    rw [finrank_eq_factorial, Module.finrank_eq_card_basis (MonoidAlgebra.basis (Perm (Fin n)) R),
      Fintype.card_perm, Fintype.card_fin]

end HeckeToGroupAlgebraSanity
end Published3
