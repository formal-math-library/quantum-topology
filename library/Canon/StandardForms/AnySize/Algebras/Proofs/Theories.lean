import Canon.CobordismGeneral.Algebras.Proofs.Components
import Canon.CobordismLurie.AnyUniverse.Proofs.Assembly.FramedTheories

/-!
# Components of two-dimensional field theories and labels of objects

Evaluation at the point is a bijection from the components of the space of two-dimensional framed
theories with values in a symmetric monoidal complete 2-fold Segal space `C` of any universe onto
the classes of fully dualizable objects.  When the objects of `C` are labelled up to equivalence,
and full dualizability is decided by the labels, these are the classes of the labels in question.

## Main results

* `StandardForms.AnySize.Algebras.isFullyDualizable_liftedEvalPoint`: the value at the point of a
  framed theory is fully dualizable.
* `StandardForms.AnySize.Algebras.exists_liftedEvalPoint_iff_isFullyDualizable`: up to equivalence
  every fully dualizable object is such a value.
* `StandardForms.AnySize.Algebras.exists_theoryClassEquiv`: the components and the labels.
-/

open CategoryTheory Simplicial Opposite HigherCat HigherBord CobordismLurie
open CobordismGeneral.Algebras CobordismLurie.AnyUniverse

noncomputable section

namespace StandardForms.AnySize.Algebras

universe u w

variable {C : SegalGamma ⥤ NUpleSimplicialSpace.{u} 2} (hC : IsSymmetricMonoidalComplete C)

include hC

/-- The value at the point of a two-dimensional framed theory is fully dualizable. -/
theorem isFullyDualizable_liftedEvalPoint
    (Z : (symmMonoidalFun (liftGamma.{u} (PBordFrGamma 2 2)) C).core _⦋0⦌) :
    IsFullyDualizable C ((liftedEvalPoint 2 C).app (op ⦋0⦌) Z) := by
  obtain ⟨φ, hφ, -⟩ := exists_equivalence_liftedEvalPoint one_le_two hC
  exact isFullyDualizable_of_factors hC hφ Z

/-- Evaluation at the framed point induces a bijection from the components of the space of
two-dimensional framed theories with values in `C` onto the classes of fully dualizable objects
of `C` up to equivalence. -/
theorem bijective_liftedEvalPointClass :
    ∃ b : SSet.π₀ (symmMonoidalFun (liftGamma.{u} (PBordFrGamma 2 2)) C).core →
        Quot fun x y : {x : (C.obj (1 : ℕ)).Obj // IsFullyDualizable C x} =>
          IsEquivalentObj (C.obj (1 : ℕ)) x.1 y.1,
      Function.Bijective b ∧ ∀ Z, b (SSet.π₀.mk Z) =
        Quot.mk _ ⟨(liftedEvalPoint 2 C).app (op ⦋0⦌) Z,
          isFullyDualizable_liftedEvalPoint hC Z⟩ := by
  obtain ⟨φ, hφ, hw⟩ := exists_equivalence_liftedEvalPoint one_le_two hC
  exact bijective_componentClass hC hφ hw (isFullyDualizable_liftedEvalPoint hC)

/-- An object is, up to equivalence, the value at the point of a two-dimensional framed theory
exactly when it is fully dualizable. -/
theorem exists_liftedEvalPoint_iff_isFullyDualizable (x : (C.obj (1 : ℕ)).Obj) :
    (∃ Z, IsEquivalentObj (C.obj (1 : ℕ)) ((liftedEvalPoint 2 C).app (op ⦋0⦌) Z) x) ↔
      IsFullyDualizable C x := by
  refine ⟨fun ⟨Z, hZ⟩ =>
    IsFullyDualizable.of_isEquivalentObj hC.1 (isFullyDualizable_liftedEvalPoint hC Z) hZ,
    fun hx => ?_⟩
  obtain ⟨b, hb, hmk⟩ := bijective_liftedEvalPointClass hC
  exact exists_isEquivalentObj_of_componentClass hC.1 hb.2 hmk hx

/-- Evaluation at the point identifies the components of the space of framed theories in `C` with
the classes of the labels satisfying `P`, when the relation `R` on labels is equivalence of their
objects and the fully dualizable objects are those equivalent to a label satisfying `P`. -/
theorem exists_theoryClassEquiv {ι : Type w}
    (obj : ι → (C.obj (1 : ℕ)).Obj) (P : ι → Prop) (R : {a // P a} → {a // P a} → Prop)
    (hR : ∀ a b, IsEquivalentObj (C.obj (1 : ℕ)) (obj a.1) (obj b.1) ↔ R a b)
    (hfd : ∀ x, IsFullyDualizable C x ↔
      ∃ a : {a // P a}, IsEquivalentObj (C.obj (1 : ℕ)) x (obj a.1)) :
    ∃ e : SSet.π₀ (symmMonoidalFun (liftGamma.{u} (PBordFrGamma 2 2)) C).core ≃ Quot R,
      ∀ Z a, e (SSet.π₀.mk Z) = Quot.mk _ a ↔
        IsEquivalentObj (C.obj (1 : ℕ)) ((liftedEvalPoint 2 C).app (op ⦋0⦌) Z) (obj a.1) := by
  obtain ⟨b, hb, hmk⟩ := bijective_liftedEvalPointClass hC
  have eqv := equivalence_isEquivalentObj (hC.1.1 (1 : ℕ))
  let toClass : Quot R → Quot fun x y : {x : (C.obj (1 : ℕ)).Obj // IsFullyDualizable C x} =>
      IsEquivalentObj (C.obj (1 : ℕ)) x.1 y.1 :=
    Quot.lift (fun a => Quot.mk _ ⟨obj a.1, (hfd _).2 ⟨a, eqv.refl _⟩⟩)
      fun a a' h => Quot.sound ((hR a a').2 h)
  have hto : Function.Bijective toClass := by
    refine ⟨?_, ?_⟩
    · rintro ⟨a⟩ ⟨a'⟩ h
      have h' := ((eqv.comap Subtype.val).quot_mk_eq_iff
        (⟨obj a.1, (hfd _).2 ⟨a, eqv.refl _⟩⟩ : {x // IsFullyDualizable C x})
        ⟨obj a'.1, (hfd _).2 ⟨a', eqv.refl _⟩⟩).1 h
      exact Quot.sound ((hR a a').1 h')
    · rintro ⟨⟨x, hx⟩⟩
      obtain ⟨a, ha⟩ := (hfd x).1 hx
      exact ⟨Quot.mk _ a, Quot.sound (eqv.symm ha)⟩
  refine ⟨(Equiv.ofBijective b hb).trans (Equiv.ofBijective _ hto).symm, fun Z a => ?_⟩
  rw [Equiv.trans_apply, Equiv.symm_apply_eq, Equiv.ofBijective_apply, Equiv.ofBijective_apply,
    hmk]
  exact (eqv.comap Subtype.val).quot_mk_eq_iff _ _

end StandardForms.AnySize.Algebras
