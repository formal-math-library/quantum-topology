import Canon.Lemmas.ComplementaryLemmas.InducedAction.UnitLaw
import Canon.Lemmas.ComplementaryLemmas.TwistedAction.NotInduced
import Canon.RepresentationTheory.GeometricLanglands.WeakAction.InducedAction

/-!
# Tests of induced actions on a relative tensor product

The action induced on `M ⊗_A A` is the action on `M`.  An induced action is more than its action
functor: an action that differs from the induced one only in how it composes is not induced.
-/

namespace ComplementaryLemmas.InducedActionSanity

universe w

open CategoryTheory SSet Simplicial Limits InfinityCat
open MonoidalCategory CartesianMonoidalCategory

/-- Let `A` act on `M` from the right, preserving colimits, and let `B` act on `M`, commuting with
`A`.  Then `M` is the tensor product of `M` and `A` over `A`, and the action of `B` on `M` is
induced along `(m, a) ↦ m ⊗ a`. -/
theorem exists_isInducedModuleAction_unit {A B M : SSet.{w + 1}} {q : B ⟶ NDelta 1}
    {p : A ⟶ NDelta 1} {r : M ⟶ A}
    (hr : FurtherTheory.IsCocontinuouslyTensored.{w} (reversedMonoidal p) r)
    (c : ActionOnModule q p r) :
    ∃ P : pullback r (leftModuleOfFunctor.toAlgebra p (𝟙 A)) ⟶ (tensoredUnderlying p r : SSet),
      FurtherTheory.IsRelativeTensor.{w} p r (leftModuleOfFunctor.toAlgebra p (𝟙 A)) P ∧
        IsInducedModuleAction c P ((tensoredUnderlying p c.toRight).ι ≫ c.toLeft) :=
  InducedAction.exists_isInducedModuleAction hr c

/-- Let `B` act trivially on a right module `M` over `A`.  Then the trivial action of `B` is the one
induced along every functor `(m, n) ↦ m ⊠ n`. -/
theorem isInducedModuleAction_trivial {A B M N T : SSet} {q : B ⟶ NDelta 1} {p : A ⟶ NDelta 1}
    {r : M ⟶ A} {l : N ⟶ A} [Quasicategory N] [Quasicategory T]
    (b : (fibre q (NDelta.pt fun _ => ⦋0⦌) : SSet) _⦋0⦌) (hq : IsDeltaMonoidal 1 q)
    (hr : IsLeftTensored (reversedMonoidal p) r) (P : pullback r l ⟶ T) :
    IsInducedModuleAction (TrivialAction.trivialOnModule b hq hr) P (fst B T) :=
  TrivialAction.isInducedModuleAction_fst b hq hr P

/-- Let `Γ` be a group with an extension `E` that does not split.  The action of `Γ` for which every
element acts as the identity, but products act through `E`, is not induced by the trivial action. -/
theorem not_isInducedModuleAction_extension {E Γ : Type} [Group E] [Group Γ] {π : E →* Γ}
    (hπ : ¬ ∃ σ : Γ →* E, π.comp σ = MonoidHom.id Γ) {A M N T : SSet.{0}} {p : A ⟶ NDelta 1}
    {r : M ⟶ A} {l : N ⟶ A} (hr : IsLeftTensored (reversedMonoidal p) r) (P : pullback r l ⟶ T)
    (x : (pullback r l) _⦋0⦌) :
    ¬ IsInducedModuleAction (TwistedAction.trivialAction Γ hr) P
      (nerveMap (TwistedAction.forgetLabels π)) :=
  TwistedAction.not_isInducedModuleAction hπ hr P x

/-- For the group of order two, extended by the group of order four, both actions have the same
action functor; one is induced and the other is not. -/
theorem exists_same_actionFunctor :
    ∃ (B S T : SSet.{0}) (q : B ⟶ NDelta 1) (t : S ⟶ B)
      (e : T ⟶ (tensoredUnderlying q t : SSet))
      (c : ActionOnModule q (𝟙 (NDelta 1)) (fst (NDelta 1) T)),
      (IsLeftTensored q t ∧ IsActionFunctor q t (snd _ _) ∧ IsEquivalence e ∧
          ¬ IsInducedModuleAction (l := 𝟙 _) c (pullback.fst _ _ ≫ snd _ _) t) ∧
        IsActionFunctor q (fst B T) (snd _ _) ∧
          IsInducedModuleAction (l := 𝟙 _) c (pullback.fst _ _ ≫ snd _ _) (fst B T) :=
  TwistedAction.exists_not_isInducedModuleAction

end ComplementaryLemmas.InducedActionSanity
