import Canon.Other.Proofs.Lemmas.Category.SymmetricMonoidalBicategory.ClosedSentences
import Canon.Other.Proofs.Lemmas.Category.SymmetricMonoidalBicategory.UniversalModelSentences
import Canon.Other.Proofs.Lemmas.TQFT.Extended.PresentationReduction

/-!
# Closed 1-morphisms of the two presentations

In both presentations of 2-dimensional bordism bicategories every 1-morphism from the unit to
itself is isomorphic to a power of the circle.

## Main results

* `Bord2.Oriented.exists_iso_endoPow`, `Bord2.Unoriented.exists_iso_endoPow`.
-/

namespace Canon.Bord2

open CategoryTheory Bicategory SymmetricMonoidalBicategoryData SymmetricMonoidalComputad
  SymmetricMonoidalPresentation ClassCategory

namespace Oriented

/-- A closed 1-morphism of the oriented presentation is a power of the circle, up to
isomorphism. -/
theorem exists_iso_endoPow (x : (unit : presentation.Free) ⟶ unit) :
    ∃ n, Nonempty (x ≅ endoPow (Free.ofHom (P := presentation) Elbow.coev ≫
      Free.ofHom (P := presentation) Elbow.ev) n) := by
  let d := universalData.dualData isCoherent_universalData
  obtain ⟨n, ⟨i⟩⟩ := SymmetricMonoidalComputad.exists_iso_endoPow
    (Free.universalModel (P := presentation)).toInterpretation (p := Point.plus) (q := Point.minus)
    universalData.ev universalData.coev (isZigzag_cls d.zigzag d.zigzag') nofun
    (fun g => match g with
      | .ev => isLayered_elbows.1
      | .coev => isLayered_elbows.2) x
  obtain ⟨j⟩ := Free.nonempty_iso_evalHom_universalModel (P := presentation) x
  exact ⟨n, ⟨j.symm ≪≫ i⟩⟩

end Oriented

namespace Unoriented

/-- A closed 1-morphism of the unoriented presentation is a power of the circle, up to
isomorphism. -/
theorem exists_iso_endoPow (x : (unit : presentation.Free) ⟶ unit) :
    ∃ n, Nonempty (x ≅ endoPow (Free.ofHom (P := presentation) Elbow.coev ≫
      Free.ofHom (P := presentation) Elbow.ev) n) := by
  let I := Free.universalModel (P := presentation)
  have he : braiding (I.obj ()) (I.obj ()) ≫ I.hom Elbow.ev ≅ I.hom Elbow.ev :=
    ⟨I.hom₂ Cell.evUntwist, I.hom₂ Cell.evTwist, eval_relation I .evUntwistTwist,
      eval_relation I .evTwistUntwist⟩
  have hc : I.hom Elbow.coev ≫ braiding (I.obj ()) (I.obj ()) ≅ I.hom Elbow.coev :=
    ⟨I.hom₂ Cell.coevUntwist, I.hom₂ Cell.coevTwist, eval_relation I .coevUntwistTwist,
      eval_relation I .coevTwistUntwist⟩
  obtain ⟨n, ⟨i⟩⟩ := SymmetricMonoidalComputad.exists_iso_endoPow
    I.toInterpretation (p := ()) (q := ())
    (I.hom Elbow.ev) (I.hom Elbow.coev) (isZigzag_cls_of_symmetric he hc (cuspIso I))
    (fun _ => heq_of_eq (cls_eq hc))
    (fun g => match g with
      | .ev => isLayered_elbows.1
      | .coev => isLayered_elbows.2) x
  obtain ⟨j⟩ := Free.nonempty_iso_evalHom_universalModel (P := presentation) x
  exact ⟨n, ⟨j.symm ≪≫ i⟩⟩

end Unoriented

end Canon.Bord2
