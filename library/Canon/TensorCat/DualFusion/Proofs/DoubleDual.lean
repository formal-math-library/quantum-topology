/-
The canonical functor from a fusion category to the double dual is a tensor equivalence: proof.
-/
import Canon.Lemmas.Ostrik.Representable
import Canon.Lemmas.TensorCat.DoubleCentralizer.DoubleDual
import Canon.Lemmas.TensorCat.DoubleCentralizer.Equivalence
import Canon.Lemmas.TensorCat.SemisimpleExact
import Canon.TensorCat.DualFusion.Statements

/-!
# The double dual of a fusion category

Proof of `TensorCat.doubleDualFunctor_isEquivalence`: with `m` a nonzero object of the module
category, the unit of the internal endomorphisms of `m` is a split monomorphism, so the action
is faithful, a natural transformation that commutes with all module endofunctors comes from
`C`, and a functor that commutes with all of them is the action of an object of `C`.
-/

universe w v₁ v₂ u₁ u₂

namespace TensorCat

open CategoryTheory CategoryTheory.Limits MonoidalCategory MonoidalLeftAction
open Functor.LaxLeftLinear Functor.OplaxLeftLinear Functor.LeftLinear

variable {k : Type w} [Field k] [IsAlgClosed k] [CharZero k]
  {C : Type u₁} [Category.{v₁} C] [Preadditive C] [Linear k C] [MonoidalCategory C]

/-- Proof of `TensorCat.doubleDualFunctor_isEquivalence`.

Route: the source derives it from the double centralizer theorem for the algebra of internal
endomorphisms of a generator. Here full faithfulness is
`DoubleCentralizer.exists_eq_actionHomLeft` and `DoubleCentralizer.hom_ext`, and essential
surjectivity is `DoubleDual.exists_action_iso`, which evaluates a module functor over the dual
category at the functors `Hom(m, -) ⊙ₗ n` and splits an idempotent. -/
theorem doubleDualFunctor_isEquivalence_proved [IsFusion k C] {M : Type u₂} [Category.{v₂} M]
    [Preadditive M] [Linear k M] [MonoidalLeftAction C M] [ActionLinear k C M]
    [IsFiniteAbelian k M] [IsSemisimple M] (hM : IsIndecomposableModuleCategory C M) :
    (∀ (F : M ⥤ M) [F.Additive] [F.Linear k], PreservesFiniteColimits F) ∧
      IsTensorFunctor k (doubleDualFunctor k C M) ∧
      (doubleDualFunctor k C M).IsEquivalence := by
  obtain ⟨m, hm⟩ := not_forall.mp hM.1
  let _ : RigidCategory C := IsMultitensor.rigidCategory k C
  let ih : ∀ p : M, InternalHom C m p :=
    fun p => (nonempty_internalHom (k := k) (C := C) m p).some
  obtain ⟨u', hu⟩ := DoubleCentralizer.exists_retraction_unit k hm ih
  have : IsIdempotentComplete C := by
    obtain ⟨a, ha⟩ := IsLocallyFinite.abelian (k := k) (C := C)
    subst ha
    infer_instance
  let Φ := doubleDualFunctor k C M
  have : Φ.IsEquivalence :=
    DoubleCentralizer.isDoubleCentralizer_iff.1 (DoubleCentralizer.isDoubleCentralizer ih hu)
  have : Φ.Additive := ⟨fun {X Y f g} => ModuleEnd.hom_ext fun n =>
    ActionLinear.add_actionHomLeft (k := k) f g n⟩
  have : Φ.Linear k := ⟨fun {X Y} f r => ModuleEnd.hom_ext fun n =>
    ActionLinear.smul_actionHomLeft r f n⟩
  exact ⟨fun F _ _ => preservesFiniteColimits_of_isSemisimple_of_isLocallyFinite k F,
    ⟨‹_›, ‹_›, inferInstanceAs Φ.Faithful, inferInstanceAs (PreservesFiniteLimits Φ),
      inferInstanceAs (PreservesFiniteColimits Φ)⟩, ‹_›⟩

end TensorCat
