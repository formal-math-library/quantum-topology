import Canon.RingTheory.ReducedQuotient
import Mathlib.RingTheory.Ideal.Quotient.Nilpotent
import Mathlib.Algebra.DualNumber

/-!
# Tests for the reduced quotient

* The value is reduced, and the natural map is surjective with kernel the nilradical
  (`isReduced_nilradicalReduction`, `toReduction_eq_zero_iff`).
* It is universal among maps to reduced algebras (`exists_unique_factor`).
* A reduced algebra is its own reduction (`bijective_toReduction`); the dual numbers are not
  (`not_bijective_toReduction_dualNumber`).
-/

namespace CommAlgCat.ReducedQuotientSanity

universe u

open CategoryTheory DualNumber

variable (B : Type u) [CommRing B]

theorem isReduced_nilradicalReduction (R : CommAlgCat.{u} B) :
    IsReduced ((nilradicalReduction B).obj R) :=
  (Ideal.isRadical_iff_quotient_reduced _).mp (Ideal.radical_isRadical _)

theorem toReduction_eq_zero_iff (R : CommAlgCat.{u} B) (x : R) :
    ((toReduction B).app R).hom x = 0 ↔ IsNilpotent x :=
  Ideal.Quotient.eq_zero_iff_mem.trans mem_nilradical

theorem surjective_toReduction (R : CommAlgCat.{u} B) :
    Function.Surjective ((toReduction B).app R).hom :=
  Ideal.Quotient.mk_surjective

/-- The natural map is universal among maps to reduced algebras. -/
theorem exists_unique_factor (R S : CommAlgCat.{u} B) [IsReduced S] (f : R ⟶ S) :
    ∃! g : (nilradicalReduction B).obj R ⟶ S, (toReduction B).app R ≫ g = f := by
  refine ⟨ofHom (Ideal.Quotient.liftₐ _ f.hom fun x hx => ((mem_nilradical.mp hx).map f.hom).eq_zero),
    by ext x; rfl, fun g hg => ?_⟩
  ext x
  obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective x
  exact (congrArg (fun h => h.hom y) hg).trans rfl

theorem bijective_toReduction (R : CommAlgCat.{u} B) [IsReduced R] :
    Function.Bijective ((toReduction B).app R).hom :=
  ⟨fun x y h => sub_eq_zero.1 <|
    ((toReduction_eq_zero_iff B R (x - y)).1 (by rw [map_sub, h, sub_self])).eq_zero,
    surjective_toReduction B R⟩

/-- The field `ℚ` is its own reduction. -/
theorem bijective_toReduction_rat :
    Function.Bijective ((toReduction ℚ).app (of ℚ ℚ)).hom :=
  bijective_toReduction ℚ (of ℚ ℚ)

theorem not_bijective_toReduction_dualNumber :
    ¬ Function.Bijective ((toReduction ℚ).app (of ℚ (DualNumber ℚ))).hom := by
  intro h
  have hε : (ε : DualNumber ℚ) = 0 := h.1 <| by
    rw [map_zero]
    exact (toReduction_eq_zero_iff ℚ (of ℚ (DualNumber ℚ)) ε).2 ⟨2, by rw [pow_two]; exact eps_mul_eps⟩
  simpa using congrArg TrivSqZeroExt.snd hε

end CommAlgCat.ReducedQuotientSanity
