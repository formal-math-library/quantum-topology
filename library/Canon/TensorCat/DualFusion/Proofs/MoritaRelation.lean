/-
Morita equivalence of fusion categories is an equivalence relation: proof.
-/
import Canon.Lemmas.TensorCat.FusionMorita
import Canon.Lemmas.TensorCat.MoritaEquivalence
import Canon.TensorCat.DualFusion.Statements

/-!
# Morita equivalence of fusion categories is an equivalence relation

Proof of `TensorCat.isFusionMoritaEquivalent_equivalence`.
-/

universe v₁ v₂ v₃ u₁ u₂ u₃

namespace TensorCat

open CategoryTheory CategoryTheory.Limits MonoidalCategory

/-- Proof of `TensorCat.isFusionMoritaEquivalent_equivalence`.

Route: the relation is that of exact module categories
(`isFusionMoritaEquivalent_iff_isMoritaEquivalent`), for which the regular
module category gives reflexivity and Ostrik's description of dual categories as categories of
bimodules over separable algebras gives symmetry and transitivity in independent universes. -/
theorem isFusionMoritaEquivalent_equivalence_proved {k : Type v₁} [Field k] [IsAlgClosed k]
    [CharZero k]
    {C : Type u₁} [Category.{v₁} C] [Preadditive C] [Linear k C] [MonoidalCategory C]
    [IsFusion k C]
    {D : Type u₂} [Category.{v₂} D] [Preadditive D] [Linear k D] [MonoidalCategory D]
    [IsFusion k D]
    {E : Type u₃} [Category.{v₃} E] [Preadditive E] [Linear k E] [MonoidalCategory E]
    [IsFusion k E] :
    IsFusionMoritaEquivalent k C C ∧
      (IsFusionMoritaEquivalent k C D → IsFusionMoritaEquivalent k D C) ∧
      (IsFusionMoritaEquivalent k C D → IsFusionMoritaEquivalent k D E →
        IsFusionMoritaEquivalent k C E) :=
  ⟨isFusionMoritaEquivalent_iff_isMoritaEquivalent.2
      (IsMoritaEquivalent.refl_of_isFusion k C),
    fun h => isFusionMoritaEquivalent_iff_isMoritaEquivalent.2
      (isFusionMoritaEquivalent_iff_isMoritaEquivalent.1 h).symm,
    fun h h' => isFusionMoritaEquivalent_iff_isMoritaEquivalent.2
      ((isFusionMoritaEquivalent_iff_isMoritaEquivalent.1 h).trans
        (isFusionMoritaEquivalent_iff_isMoritaEquivalent.1 h'))⟩

end TensorCat
