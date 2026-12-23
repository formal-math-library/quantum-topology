import Canon.Other.Proofs.Lemmas.Category.SymmetricMonoidalBicategory.Reduction.Free
import Canon.Other.Proofs.Lemmas.TQFT.Extended.OrientedDuality
import Canon.Other.Proofs.TQFT.Extended.Presentation.Unoriented

/-!
# Equivalences out of the two presentations

In both presentations of 2-dimensional bordism bicategories the points have duals and each elbow
has a right adjoint, by the Morse relations and the inverse cusps. So a homomorphism out of either
is an equivalence as soon as it reaches every object and every 1-morphism out of the unit and is
bijective on the 2-morphisms out of the identity of the unit.
-/

namespace Canon.Bord2

open CategoryTheory Bicategory SymmetricMonoidalBicategoryData SymmetricMonoidalComputad
  SymmetricMonoidalPresentation SymmetricMonoidalPresentation.Free

universe w v t

namespace Oriented

/-- The generating points of the oriented presentation have duals. -/
theorem nonempty_dualData (x : Point) :
    Nonempty (DualData (Free.mk (P := presentation) (.of x))) := by
  cases x with
  | plus => exact ⟨universalData.dualData isCoherent_universalData⟩
  | minus => exact ⟨(universalData.dualData isCoherent_universalData).turn⟩

/-- The generating elbows of the oriented presentation have right adjoints. -/
theorem isLeftAdjoint_elbow {a b : Word Point} (f : Elbow a b) :
    IsLeftAdjoint (Free.ofHom (P := presentation) f) := by
  cases f with
  | ev => exact IsLeftAdjoint.mk (universalData.evAdjunction isCoherent_universalData)
  | coev => exact IsLeftAdjoint.mk (universalData.coevAdjunction isCoherent_universalData)

/-- A homomorphism out of the oriented presentation is an equivalence if it reaches every object
and every 1-morphism out of the unit and is bijective on the 2-morphisms out of the identity of
the unit. -/
theorem isEquivalence_of_unit {C : Type t} [Bicategory.{w, v} C] [SymmetricMonoidalBicategory C]
    (H : SymmetricMonoidalHomomorphism presentation.Free C)
    (hobj : ∀ c : C, ∃ a, AreEquivalentObjects (H.obj a) c)
    (hhom : ∀ (a : presentation.Free) (k : H.obj unit ⟶ H.obj a), ∃ g, Nonempty (H.map g ≅ k))
    (hend : ∀ x : (unit : presentation.Free) ⟶ unit,
      Function.Bijective (H.map₂ : (𝟙 (unit : presentation.Free) ⟶ x) → _)) :
    H.IsEquivalence :=
  Free.isEquivalence_of_dual H nonempty_dualData (fun f => isLeftAdjoint_elbow f) hobj hhom hend

end Oriented

namespace Unoriented

section

variable {M : Type t} [Bicategory.{w, v} M] [SymmetricMonoidalBicategory M]

/-- A relation of the unoriented presentation holds in every model. -/
theorem eval_relation (I : presentation.Model M) {x y : Gen} {f g : x ⟶ y} {η θ : f ⟶ g}
    (h : Relation η θ) :
    evalCell (⟨I.toInterpretation, fun h => h.elim⟩ : computad.freePresentation.Model M) η =
      evalCell (⟨I.toInterpretation, fun h => h.elim⟩ : computad.freePresentation.Model M) θ := by
  obtain ⟨η, rfl⟩ := Quotient.exists_rep η
  obtain ⟨θ, rfl⟩ := Quotient.exists_rep θ
  exact I.rel h

/-- In a model the evaluation is left adjoint to the coevaluation. -/
def evAdjunction (I : presentation.Model M) : I.hom Elbow.ev ⊣ I.hom Elbow.coev where
  unit := I.hom₂ Cell.saddle'
  counit := I.hom₂ Cell.cap
  left_triangle := by
    have h : (λ_ (I.hom Elbow.ev)).inv ≫ I.hom₂ Cell.saddle' ▷ I.hom Elbow.ev ⊗≫
        I.hom Elbow.ev ◁ I.hom₂ Cell.cap ≫ (ρ_ (I.hom Elbow.ev)).hom = 𝟙 _ :=
      eval_relation I (.morse .saddleCapEv)
    calc _ = (λ_ (I.hom Elbow.ev)).hom ≫ ((λ_ (I.hom Elbow.ev)).inv ≫
          I.hom₂ Cell.saddle' ▷ I.hom Elbow.ev ⊗≫ I.hom Elbow.ev ◁ I.hom₂ Cell.cap ≫
            (ρ_ (I.hom Elbow.ev)).hom) ≫ (ρ_ (I.hom Elbow.ev)).inv := by
          dsimp [leftZigzag]; bicategory
      _ = _ := by rw [h, Category.id_comp]
  right_triangle := by
    have h : (ρ_ (I.hom Elbow.coev)).inv ≫ I.hom Elbow.coev ◁ I.hom₂ Cell.saddle' ⊗≫
        I.hom₂ Cell.cap ▷ I.hom Elbow.coev ≫ (λ_ (I.hom Elbow.coev)).hom = 𝟙 _ :=
      eval_relation I (.morse .saddleCap)
    calc _ = (ρ_ (I.hom Elbow.coev)).hom ≫ ((ρ_ (I.hom Elbow.coev)).inv ≫
          I.hom Elbow.coev ◁ I.hom₂ Cell.saddle' ⊗≫ I.hom₂ Cell.cap ▷ I.hom Elbow.coev ≫
            (λ_ (I.hom Elbow.coev)).hom) ≫ (λ_ (I.hom Elbow.coev)).inv := by
          dsimp [rightZigzag]; bicategory
      _ = _ := by rw [h, Category.id_comp]

/-- In a model the coevaluation is left adjoint to the evaluation. -/
def coevAdjunction (I : presentation.Model M) : I.hom Elbow.coev ⊣ I.hom Elbow.ev where
  unit := I.hom₂ Cell.cup
  counit := I.hom₂ Cell.saddle
  left_triangle := by
    have h : (λ_ (I.hom Elbow.coev)).inv ≫ I.hom₂ Cell.cup ▷ I.hom Elbow.coev ⊗≫
        I.hom Elbow.coev ◁ I.hom₂ Cell.saddle ≫ (ρ_ (I.hom Elbow.coev)).hom = 𝟙 _ :=
      eval_relation I (.morse .cupSaddle)
    calc _ = (λ_ (I.hom Elbow.coev)).hom ≫ ((λ_ (I.hom Elbow.coev)).inv ≫
          I.hom₂ Cell.cup ▷ I.hom Elbow.coev ⊗≫ I.hom Elbow.coev ◁ I.hom₂ Cell.saddle ≫
            (ρ_ (I.hom Elbow.coev)).hom) ≫ (ρ_ (I.hom Elbow.coev)).inv := by
          dsimp [leftZigzag]; bicategory
      _ = _ := by rw [h, Category.id_comp]
  right_triangle := by
    have h : (ρ_ (I.hom Elbow.ev)).inv ≫ I.hom Elbow.ev ◁ I.hom₂ Cell.cup ⊗≫
        I.hom₂ Cell.saddle ▷ I.hom Elbow.ev ≫ (λ_ (I.hom Elbow.ev)).hom = 𝟙 _ :=
      eval_relation I (.morse .cupSaddleEv)
    calc _ = (ρ_ (I.hom Elbow.ev)).hom ≫ ((ρ_ (I.hom Elbow.ev)).inv ≫
          I.hom Elbow.ev ◁ I.hom₂ Cell.cup ⊗≫ I.hom₂ Cell.saddle ▷ I.hom Elbow.ev ≫
            (λ_ (I.hom Elbow.ev)).hom) ≫ (λ_ (I.hom Elbow.ev)).inv := by
          dsimp [rightZigzag]; bicategory
      _ = _ := by rw [h, Category.id_comp]

/-- The inverse cusps make the zigzag of the point isomorphic to the identity. -/
def cuspIso (I : presentation.Model M) :
    zigzagFst (I.hom Elbow.ev) (I.hom Elbow.coev) ≅ 𝟙 (I.obj ()) where
  hom := I.hom₂ Cell.cuspDeath
  inv := I.hom₂ Cell.cuspBirth
  hom_inv_id := eval_relation I .cuspInversion
  inv_hom_id := eval_relation I .cuspInversion'

end

/-- The point of the unoriented presentation has a dual. -/
theorem nonempty_dualData (x : Unit) :
    Nonempty (DualData (Free.mk (P := presentation) (.of x))) := by
  let I := Free.universalModel (P := presentation)
  have hev : (braiding (I.obj ()) (I.obj ()) ≫ I.hom Elbow.ev ≅ I.hom Elbow.ev) :=
    ⟨I.hom₂ Cell.evUntwist, I.hom₂ Cell.evTwist, eval_relation I .evUntwistTwist,
      eval_relation I .evTwistUntwist⟩
  have hcoev : (I.hom Elbow.coev ≫ braiding (I.obj ()) (I.obj ()) ≅ I.hom Elbow.coev) :=
    ⟨I.hom₂ Cell.coevUntwist, I.hom₂ Cell.coevTwist, eval_relation I .coevUntwistTwist,
      eval_relation I .coevTwistUntwist⟩
  exact ⟨⟨I.obj (), I.hom Elbow.ev, I.hom Elbow.coev, ⟨cuspIso I⟩,
    ⟨whiskerLeftIso _ (whiskerRightIso (tensorIso hcoev.symm (Iso.refl _)) _ ≪≫
      whiskerLeftIso _ (whiskerLeftIso _ (whiskerRightIso (tensorIso (Iso.refl _) hev.symm) _))) ≪≫
      zigzagFlip (I.hom Elbow.ev) (I.hom Elbow.coev) ≪≫ cuspIso I⟩⟩⟩

/-- The elbows of the unoriented presentation have right adjoints. -/
theorem isLeftAdjoint_elbow {a b : Word Unit} (f : Elbow a b) :
    IsLeftAdjoint (Free.ofHom (P := presentation) f) := by
  cases f with
  | ev => exact IsLeftAdjoint.mk (evAdjunction (Free.universalModel (P := presentation)))
  | coev => exact IsLeftAdjoint.mk (coevAdjunction (Free.universalModel (P := presentation)))

/-- A homomorphism out of the unoriented presentation is an equivalence if it reaches every object
and every 1-morphism out of the unit and is bijective on the 2-morphisms out of the identity of
the unit. -/
theorem isEquivalence_of_unit {C : Type t} [Bicategory.{w, v} C] [SymmetricMonoidalBicategory C]
    (H : SymmetricMonoidalHomomorphism presentation.Free C)
    (hobj : ∀ c : C, ∃ a, AreEquivalentObjects (H.obj a) c)
    (hhom : ∀ (a : presentation.Free) (k : H.obj unit ⟶ H.obj a), ∃ g, Nonempty (H.map g ≅ k))
    (hend : ∀ x : (unit : presentation.Free) ⟶ unit,
      Function.Bijective (H.map₂ : (𝟙 (unit : presentation.Free) ⟶ x) → _)) :
    H.IsEquivalence :=
  Free.isEquivalence_of_dual H nonempty_dualData (fun f => isLeftAdjoint_elbow f) hobj hhom hend

end Unoriented

end Canon.Bord2
