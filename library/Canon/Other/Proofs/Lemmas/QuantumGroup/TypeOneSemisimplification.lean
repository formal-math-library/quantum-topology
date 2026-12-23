import Canon.Other.Proofs.Lemmas.HopfAlgebra.IdempotentComplete
import Canon.Other.Proofs.Lemmas.Category.NegligibleQuotient.Semisimple
import Canon.Other.Proofs.Lemmas.QuantumGroup.TypeOneSpherical
import Mathlib.CategoryTheory.ObjectProperty.Retract

/-!
# Semisimplification of categories of modules of type one

The trace given by `K_{2ρ}` of a nilpotent endomorphism vanishes, as `K_{2ρ}` commutes with it. So,
over an algebraically closed field, a class of modules of type one closed under tensor products,
duals and retracts becomes finite semisimple spherical modulo negligible morphisms as soon as its
members with local endomorphism rings and non-zero dimension form finitely many classes.

## Main statements

* `Canon.LusztigSpecialisation.catTrace_eq_zero_of_isNilpotent`
* `Canon.LusztigSpecialisation.isSplittingFamily_typeOneQuotient`
* `Canon.LusztigSpecialisation.isFiniteSemisimpleSpherical_typeOneQuotient`
-/

noncomputable section

open CategoryTheory MonoidalCategory

namespace Canon.LusztigSpecialisation

universe u v i

variable {I : Type v} {D : CartanDatum I} {k : Type u} [Field k] [CharZero k] {ζ : kˣ}
  (P : ObjectProperty (FinDimModule k (LusztigSpecialisation D ζ))) [P.IsMonoidal]
  [IsClosedUnderRightDuals P]

/-- An endomorphism with a vanishing power has trace zero. -/
theorem catTrace_eq_zero_of_isNilpotent (hD : D.IsFiniteType) (X : P.FullSubcategory) (f : X ⟶ X)
    (hf : IsNilpotent (End.of f)) :
    letI := FinDimModule.pivotalCategory (isPivotalElement_pivotalElement (k := k) (ζ := ζ) hD)
    letI := DualClosed.rightRigidCategory P
    letI := DualClosed.pivotalCategory P
    catTrace f = 0 := by
  have hg := isPivotalElement_pivotalElement (k := k) (ζ := ζ) hD
  let := FinDimModule.pivotalCategory hg
  let := DualClosed.rightRigidCategory P
  let := DualClosed.pivotalCategory P
  refine ObjectProperty.hom_ext _ (FinDimModule.hom_ext (FGModuleCat.hom_ext
    (LinearMap.ext_ring ?_)))
  refine (FGModuleCatPivotal.catTrace_eq_trace k X.obj.toFGModuleCat
    (f.hom.hom ≫ FGModuleCat.ofHom (X.obj.action (pivotalElement D ζ)))).trans ?_
  let φ : Module.End k X.obj := f.hom.hom.hom.hom
  have hφ : ∀ n, ((End.of f) ^ n).hom.hom.hom.hom = φ ^ n := fun n => by
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [pow_succ', pow_succ', ← ih]
      rfl
  obtain ⟨n, hn⟩ := hf
  have h0 : φ ^ n = 0 := by
    rw [← hφ n, hn]
    rfl
  have hc : Commute (X.obj.action (pivotalElement D ζ)) φ :=
    LinearMap.ext fun x => (LinearMap.congr_fun (f.hom.comm (pivotalElement D ζ)) x).symm
  exact (LinearMap.isNilpotent_trace_of_isNilpotent (R := k)
    (hc.isNilpotent_mul_left ⟨n, h0⟩)).eq_zero

variable [IsAlgClosed k] [P.IsStableUnderRetracts]

omit [P.IsMonoidal] [IsClosedUnderRightDuals P] [IsAlgClosed k] in
/-- A full subcategory closed under retracts has split idempotents. -/
theorem isIdempotentComplete_fullSubcategory : IsIdempotentComplete P.FullSubcategory :=
  ⟨fun X p hp => by
    obtain ⟨Y, i, e, hie, hei⟩ := IsIdempotentComplete.idempotents_split X.obj p.hom
      (congrArg (fun m => m.hom) hp)
    exact ⟨⟨Y, P.prop_of_retract ⟨i, e, hie⟩ X.property⟩, ObjectProperty.homMk i,
      ObjectProperty.homMk e, ObjectProperty.hom_ext _ hie, ObjectProperty.hom_ext _ hei⟩⟩

/-- Representatives of the members with local endomorphism rings and non-zero dimension split the
quotient by negligible morphisms. -/
theorem isSplittingFamily_typeOneQuotient (hD : D.IsFiniteType) (hP : ∀ X, P X → IsTypeOne D ζ X)
    {ι : Type i} (J : ι → P.FullSubcategory) :
    letI := FinDimModule.pivotalCategory (isPivotalElement_pivotalElement (k := k) (ζ := ζ) hD)
    letI := DualClosed.rightRigidCategory P
    letI := DualClosed.pivotalCategory P
    (∀ a, IsLocalRing (End (J a))) → (∀ a, catDim (J a) ≠ 0) →
    (∀ a b, a ≠ b → IsEmpty (J a ≅ J b)) →
    (∀ Q : P.FullSubcategory, IsLocalRing (End Q) → catDim Q ≠ 0 → ∃ a, Nonempty (Q ≅ J a)) →
    IsSplittingFamily k fun a => (NegligibleQuotient.functor P.FullSubcategory).obj (J a) := by
  let := FinDimModule.pivotalCategory (isPivotalElement_pivotalElement (k := k) (ζ := ζ) hD)
  let := DualClosed.rightRigidCategory P
  let := DualClosed.pivotalCategory P
  have := isAdditiveSpherical_of_isTypeOne P hD hP
  have := isIdempotentComplete_fullSubcategory P
  exact NegligibleQuotient.isSplittingFamily_functor
    (catTrace_eq_zero_of_isNilpotent P hD) J

/-- Finitely many classes of members with local endomorphism rings and non-zero dimension make the
quotient by negligible morphisms finite semisimple spherical. -/
theorem isFiniteSemisimpleSpherical_typeOneQuotient (hD : D.IsFiniteType)
    (hP : ∀ X, P X → IsTypeOne D ζ X) {ι : Type i} [Fintype ι] (J : ι → P.FullSubcategory) :
    letI := FinDimModule.pivotalCategory (isPivotalElement_pivotalElement (k := k) (ζ := ζ) hD)
    letI := DualClosed.rightRigidCategory P
    letI := DualClosed.pivotalCategory P
    haveI := isAdditiveSpherical_of_isTypeOne P hD hP
    (∀ a, IsLocalRing (End (J a))) → (∀ a, catDim (J a) ≠ 0) →
    (∀ a b, a ≠ b → IsEmpty (J a ≅ J b)) →
    (∀ Q : P.FullSubcategory, IsLocalRing (End Q) → catDim Q ≠ 0 → ∃ a, Nonempty (Q ≅ J a)) →
    IsFiniteSemisimpleSpherical k (NegligibleQuotient P.FullSubcategory) := by
  let := FinDimModule.pivotalCategory (isPivotalElement_pivotalElement (k := k) (ζ := ζ) hD)
  let := DualClosed.rightRigidCategory P
  let := DualClosed.pivotalCategory P
  have := isAdditiveSpherical_of_isTypeOne P hD hP
  have := isIdempotentComplete_fullSubcategory P
  exact NegligibleQuotient.isFiniteSemisimpleSpherical
    (catTrace_eq_zero_of_isNilpotent P hD) J

end Canon.LusztigSpecialisation

end
