import Canon.Other.Proofs.Lemmas.StableHomotopy.BorelFractions
import Canon.Other.Proofs.StableHomotopy.ReflectionPositive

/-!
# The weak equivalences of spans of restriction data

The componentwise ones, the morphisms inverted in forming classes of reflection positive theories.
-/

noncomputable section

namespace Canon.StableHomotopy

open CategoryTheory

/-- The weak equivalences of spans over the twist. -/
abbrev spanEquivalences : MorphismProperty RestrictionData :=
  PositivitySpan.weakEquivalences gammaTwistFunctor (borelEquivalences TwoGroup) stableEquivalences

instance : spanEquivalences.IsMultiplicative where
  id_mem X := ⟨MorphismProperty.id_mem (borelEquivalences TwoGroup) X.bulk,
    MorphismProperty.id_mem (borelEquivalences TwoGroup) X.boundary,
    MorphismProperty.id_mem stableEquivalences X.positive⟩
  comp_mem _ _ hf hg := ⟨MorphismProperty.comp_mem _ _ _ hf.1 hg.1,
    MorphismProperty.comp_mem _ _ _ hf.2.1 hg.2.1, MorphismProperty.comp_mem _ _ _ hf.2.2 hg.2.2⟩

end Canon.StableHomotopy

end
