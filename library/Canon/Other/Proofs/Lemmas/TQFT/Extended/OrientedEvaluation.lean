import Canon.Other.Proofs.Lemmas.Category.SymmetricMonoidalBicategory.EvaluationFaithful
import Canon.Other.Proofs.Lemmas.Category.SymmetricMonoidalBicategory.Generators.Modification
import Canon.Other.Proofs.Lemmas.Category.SymmetricMonoidalBicategory.SerreZigzag
import Canon.Other.Proofs.Lemmas.TQFT.Extended.OrientedDuality

/-!
# Evaluation at the positive point of the oriented presentation

The cusp of the positive point trivialises its Serre automorphism. Evaluation there is fully
faithful on modifications: one at the positive point determines the others, and every invertible
2-cell between two components there extends.
-/

namespace Canon.Bord2.Oriented

open CategoryTheory Bicategory SymmetricMonoidalBicategoryData SymmetricMonoidalPresentation.Free

universe w v u

/-- The positive point of the presented bicategory, with its dual and adjunction. -/
abbrev plusSerreData : SerreData universalData.plus :=
  universalData.serreData isCoherent_universalData

/-- The cusp of the positive point as an invertible 2-cell. -/
abbrev plusCuspIso :
    zigzagFst universalData.ev
        (universalData.coev ≫ braiding universalData.plus universalData.minus) ≅ 𝟙
            universalData.plus :=
  ⟨universalData.cuspPlus.hom, universalData.cuspPlus.inv,
    isCoherent_universalData.cuspPlus_hom_inv, isCoherent_universalData.cuspPlus_inv_hom⟩

/-- The trivialisation of the Serre automorphism of the positive point given by its cusp. -/
def plusTrivialisation : serreAutomorphism plusSerreData ≅ 𝟙 universalData.plus :=
  serreZigzagIso plusSerreData ≪≫ plusCuspIso

variable {C : Type u} [Bicategory.{w, v} C] [SymmetricMonoidalBicategory C]
  {H K : SymmetricMonoidalHomomorphism presentation.Free C}
  {θ θ' : SymmetricMonoidalTransformation H K}

/-- A modification out of the oriented presentation is determined at the positive point. -/
theorem modification_ext_plus {m m' : SymmetricMonoidalModification θ θ'}
    (h : m.app universalData.plus = m'.app universalData.plus) : m = m' :=
  modification_ext fun
    | .plus => h
    | .minus => SymmetricMonoidalModification.app_dual_eq m m' plusSerreData h

/-- An invertible 2-cell between components at the positive point extends to a modification. -/
theorem exists_modification
    (α : θ.app universalData.plus ≅ θ'.app universalData.plus) :
    ∃ m : SymmetricMonoidalModification θ θ', m.app universalData.plus = α.hom := by
  obtain ⟨β, hβ⟩ := SymmetricMonoidalModification.exists_iso_dual θ θ' plusSerreData α
  let m₀ : ∀ x : Point, θ.app (⟨.of x⟩ : presentation.Free) ⟶ θ'.app ⟨.of x⟩
    | .plus => α.hom
    | .minus => β.hom
  have hm := isStructureCompatible_extendCell θ θ' m₀
  obtain ⟨hev, hcoev⟩ := hβ _ hm rfl rfl
  refine (existsUnique_modification m₀ fun f => ?_).exists.imp fun m hm => hm Point.plus
  cases f
  · exact hev
  · exact hcoev

/-- The positive point is fully dualizable. -/
theorem isFullyDualizableObject_plus : IsFullyDualizableObject universalData.plus :=
  universalData.isFullyDualizableObject isCoherent_universalData

variable (C) in
/-- Evaluation at the positive point. -/
noncomputable abbrev evaluation :
    SymmetricMonoidalHomomorphism presentation.Free C ⥤ᵖ CalabiYauObject C :=
  IsEvaluationAt.evaluation C isFullyDualizableObject_plus plusTrivialisation

/-- Evaluation at the positive point is fully faithful on modifications. -/
theorem full_faithful_evaluation (H K : SymmetricMonoidalHomomorphism presentation.Free C) :
    ((evaluation C).mapFunctor H K).Full ∧ ((evaluation C).mapFunctor H K).Faithful :=
  ⟨⟨fun α => (exists_modification α).imp fun _ h => Iso.ext h⟩,
    ⟨fun h => modification_ext_plus (congrArg Iso.hom h)⟩⟩

end Canon.Bord2.Oriented
