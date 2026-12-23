import Canon.TensorCat.GradedExtension.Statements
import Canon.Lemmas.CategoricalGroup.LiftTheorems
import Canon.Lemmas.FurtherTheory.TensorCat.Picard.CentreAction
import Canon.Lemmas.TensorCat.GradedExtension.DefectOfRealisation
import Canon.Lemmas.TensorCat.GradedExtension.ExistsRealisation
import Canon.Lemmas.TensorCat.GradedExtension.GlueRealisation
import Canon.Lemmas.TensorCat.GradedExtension.PentagonClass
import Canon.Lemmas.TensorCat.GradedExtension.RatioClass
import Canon.Lemmas.TensorCat.Picard.Presentation
import Canon.Lemmas.TensorCat.Picard.HasScalarAutomorphisms
import Canon.Lemmas.TensorCat.Picard.UnitAutomorphisms

/-!
# Lifts into the Brauer–Picard group and their realisations: proofs

The Brauer–Picard categorical group exists, its automorphisms of the unit are the invertible
objects of the centre, on which a bimodule category acts through its braided autoequivalence of
the centre, and the lifts are those of the theory of lifts into a categorical group.
A lift is realised by an extension exactly when its pentagon defect vanishes, and then the
extensions over it form a torsor under `H³(G, k^×)`.
-/

noncomputable section

namespace TensorCat

open CategoryTheory MonoidalCategory IsCategoricalGroup

universe w

variable {k : Type w} [Field k]

/-- Some categorical group is presented by the invertible bimodule categories over `C`. -/
theorem exists_brauerPicardPresentation_isCategoricalGroup (C : FinTensorCat.{w, w, w + 1} k) :
    ∃ (P : Type (w + 2)) (_ : Category.{w + 2} P) (_ : MonoidalCategory P)
        (_ : IsCategoricalGroup P), Nonempty (BrauerPicardPresentation k C P) :=
  let ⟨P, i, j, h, hS⟩ := exists_brauerPicardPresentation C
  ⟨P, i, j, h, hS⟩

/-- **The obstruction to lifting a homomorphism into the Brauer–Picard group.**

Route: the Brauer–Picard categorical group exists (`TensorCat.exists_brauerPicardPresentation`),
the automorphisms of its unit are the invertible objects of the centre
(`TensorCat.BrauerPicardPresentation.exists_isCentreIdentification`), and a homomorphism into the
classes of a categorical group lifts exactly when its class in degree three vanishes
(`CategoryTheory.IsCategoricalGroup.nonempty_lift_iff_obstructionClass_eq_zero`).  This is a
calculation with cocycles; the obstruction theory for maps of classifying spaces, by which
Etingof, Nikshych and Ostrik obtain the class, is not used. -/
theorem nonempty_lift_brauerPicard_iff_proved {k : Type w} [Field k] [IsAlgClosed k] [CharZero k]
    (C : FinTensorCat.{w, w, w + 1} k) (_hC : IsFusion k C.carrier)
    (G : Type (w + 2)) [Group G] [Finite G] :
    (∃ (P : Type (w + 2)) (_ : Category.{w + 2} P) (_ : MonoidalCategory P)
        (_ : IsCategoricalGroup P), Nonempty (BrauerPicardPresentation k C P)) ∧
      ∀ (P : Type (w + 2)) [Category.{w + 2} P] [MonoidalCategory P] [IsCategoricalGroup P]
        (S : BrauerPicardPresentation k C P),
        (∃ θ, S.IsCentreIdentification θ) ∧
          ∀ c : G →* Skeleton P, Nonempty (Lift c) ↔ obstructionClass c = 0 :=
  ⟨exists_brauerPicardPresentation_isCategoricalGroup C, fun _ _ _ _ S =>
    ⟨S.exists_isCentreIdentification, nonempty_lift_iff_obstructionClass_eq_zero⟩⟩

/-- **The lifts of a homomorphism into the Brauer–Picard group form a torsor.**

Route: the Brauer–Picard categorical group exists (`TensorCat.exists_brauerPicardPresentation`)
and the automorphisms of its unit are the invertible objects of the centre
(`TensorCat.BrauerPicardPresentation.exists_isCentreIdentification`).  For an invertible bimodule
category both actions of the centre are equivalences with the bimodule endofunctors, and their
comparison is braided as they centralize each other
(`FurtherTheory.CentreAction.exists_centreAutoequivalence`); read through the unit laws,
conjugation acts by it (`FurtherTheory.CentreAction.unitAutModule_ρ_centre`). Twisting the tensor
structure of a lift by a cocycle with values in the automorphisms of the unit gives the action; two
lifts differ by a unique class (`CategoryTheory.IsCategoricalGroup.exists_addTorsor_isTwist`).  The
obstruction theory for maps of classifying spaces, by which Etingof, Nikshych and Ostrik obtain the
torsor, is not used. -/
theorem exists_torsor_lift_brauerPicard_proved {k : Type w} [Field k] [IsAlgClosed k] [CharZero k]
    (C : FinTensorCat.{w, w, w + 1} k) (hC : IsFusion k C.carrier)
    (G : Type (w + 2)) [Group G] [Finite G] :
    (∃ (P : Type (w + 2)) (_ : Category.{w + 2} P) (_ : MonoidalCategory P)
        (_ : IsCategoricalGroup P), Nonempty (BrauerPicardPresentation k C P)) ∧
      ∀ (P : Type (w + 2)) [Category.{w + 2} P] [MonoidalCategory P] [IsCategoricalGroup P]
        (S : BrauerPicardPresentation k C P),
        (∃ θ, S.IsCentreIdentification θ ∧
          ∀ X : P, ∃ (α : DrinfeldCenter C.carrier ⥤ DrinfeldCenter C.carrier) (_ : α.Braided),
            α.IsEquivalence ∧ α.Additive ∧ α.Linear k ∧
              (let M := (brauerPicardClass k C).toBimod (S.obj X)
              Nonempty (α ⋙ (FurtherTheory.leftCentreModule M).functor ⋙
                  DrinfeldCenter.forget M.oppositeEndCat ≅
                (letI := reverseBraiding (DrinfeldCenter C.carrier)
                (FurtherTheory.rightCentreModule M).functor) ⋙
                  DrinfeldCenter.forget M.oppositeEndCat)) ∧
              ∀ (z : DrinfeldCenter C.carrier) (z' w' : (Skeleton (DrinfeldCenter C.carrier))ˣ),
                (z' : Skeleton (DrinfeldCenter C.carrier)) = toSkeleton z →
                  (w' : Skeleton (DrinfeldCenter C.carrier)) = toSkeleton (α.obj z) →
                    (unitAutModule P).ρ (toSkeleton X) (Additive.ofMul (θ z')) =
                      Additive.ofMul (θ w')) ∧
          ∀ c : G →* Skeleton P, obstructionClass c = 0 →
            ∃ T : AddTorsor (groupCohomology (Rep.res c (unitAutModule P)) 2) (LiftClass c),
              ∀ (x : groupCohomology (Rep.res c (unitAutModule P)) 2) (F F' : Lift c),
                T.vadd x (LiftClass.mk F) = LiftClass.mk F' ↔ Lift.IsTwist x F F' := by
  refine ⟨exists_brauerPicardPresentation_isCategoricalGroup C, fun P _ _ _ S =>
    ⟨?_, exists_addTorsor_isTwist⟩⟩
  obtain ⟨θ, hθ⟩ := S.exists_isCentreIdentification
  refine ⟨θ, hθ, fun X => ?_⟩
  obtain ⟨α, hα, he, ha, hl, ⟨φ⟩⟩ :=
    FurtherTheory.CentreAction.exists_centreAutoequivalence (S.obj X).2
  exact ⟨α, hα, he, ha, hl, ⟨φ⟩, fun z _ _ hz hw =>
    FurtherTheory.CentreAction.unitAutModule_ρ_centre S hθ X ⟨φ.app z⟩ hz hw⟩

/-- **The fourth obstruction for realising a lift by an extension.**

Route: by cocycles, not by the obstruction theory for maps of classifying spaces that the source
uses.  The relative Deligne product of bimodule categories exists
(`TensorCat.FinBimodCat.exists_composite`), and so does the Brauer–Picard categorical group
(`TensorCat.exists_brauerPicardPresentation`).  The tensor product of an extension makes the
component of `g h` the product of those of `g` and `h`
(`TensorCat.GradedExtension.tensorComposite`); so the components are invertible
(`TensorCat.GradedExtension.isInvertible_component`), and the extension names a lift
(`TensorCat.GradedExtension.exists_realisation`).  The automorphisms of an equivalence are the
nonzero scalars (`TensorCat.BrauerPicardPresentation.hasScalarAutomorphisms`), so that chosen
associativity isomorphisms over a lift fail the pentagon by a cocycle, whose class does not depend
on the choices (`TensorCat.BrauerPicardPresentation.existsUnique_isPentagonDefect`).  When it
vanishes, the bimodule categories glue to a category that is rigid
(`TensorCat.GluingData.nonempty_rigidCategory_total`) and an extension
(`TensorCat.exists_realisation_of_isPentagonDefect_zero`); a realising extension pulls its
associator back to choices with defect zero
(`TensorCat.GradedExtension.Realisation.isPentagonDefect_zero`). -/
theorem exists_realisation_iff_pentagonDefect_proved {k : Type w} [Field k] [IsAlgClosed k]
    [CharZero k] (C : FinTensorCat.{w, w, w + 1} k) (hC : IsFusion k C.carrier)
    (G : Type w) [Group G] [Finite G] :
    (∃ (P : Type (w + 2)) (_ : Category.{w + 2} P) (_ : MonoidalCategory P)
        (_ : IsCategoricalGroup P), Nonempty (BrauerPicardPresentation k C P)) ∧
      ∀ (P : Type (w + 2)) [Category.{w + 2} P] [MonoidalCategory P] [IsCategoricalGroup P]
        (S : BrauerPicardPresentation k C P),
        S.HasScalarAutomorphisms ∧
        (∀ E : GradedExtension C G, ∃ T : MonoidalFunctor (Discrete G) P,
          Nonempty (E.Realisation S T)) ∧
        ∀ T : MonoidalFunctor (Discrete G) P,
          ∃ x : groupCohomology (unitsModule k G) 4,
            (∀ y, S.IsPentagonDefect T y ↔ y = x) ∧
              ((∃ E : GradedExtension C G, Nonempty (E.Realisation S T)) ↔ x = 0) := by
  have : Simple (𝟙_ C.carrier) := hC.simple_unit
  refine ⟨exists_brauerPicardPresentation_isCategoricalGroup C, fun P _ _ _ S =>
    ⟨S.hasScalarAutomorphisms, fun E => E.exists_realisation S, fun T => ?_⟩⟩
  obtain ⟨x, hx, hu⟩ := S.existsUnique_isPentagonDefect T
  exact ⟨x, fun y => ⟨fun hy => hu y hy, fun h => h ▸ hx⟩,
    fun ⟨E, ⟨R⟩⟩ => (hu 0 R.isPentagonDefect_zero).symm,
    fun h => exists_realisation_of_isPentagonDefect_zero hC (h ▸ hx)⟩

/-- **The extensions over a fixed lift form a torsor under `H³(G, k^×)`.**

Route: by cocycles, not by the obstruction theory for maps of classifying spaces that the source
uses.  The Brauer–Picard categorical group exists (`TensorCat.exists_brauerPicardPresentation`),
every extension realises a lift (`TensorCat.GradedExtension.exists_realisation`), and a lift
without obstruction is realised (`TensorCat.exists_realisation_of_isPentagonDefect_zero`).
Comparisons with the tensor products of two realising extensions give associativity
isomorphisms differing by a cocycle, unique up to coboundaries; a cocycle that is trivial at units
is such a ratio exactly when some equivalence carries one extension to the other twisted by it, and
twisting realises every class (`TensorCat.exists_addTorsor_realisationClass`). -/
theorem exists_torsor_realisationClass_proved {k : Type w} [Field k] [IsAlgClosed k] [CharZero k]
    (C : FinTensorCat.{w, w, w + 1} k) (hC : IsFusion k C.carrier)
    (G : Type w) [Group G] [Finite G] :
    (∃ (P : Type (w + 2)) (_ : Category.{w + 2} P) (_ : MonoidalCategory P)
        (_ : IsCategoricalGroup P), Nonempty (BrauerPicardPresentation k C P)) ∧
      ∀ (P : Type (w + 2)) [Category.{w + 2} P] [MonoidalCategory P] [IsCategoricalGroup P]
        (S : BrauerPicardPresentation k C P),
        (∀ E : GradedExtension C G, ∃ T : MonoidalFunctor (Discrete G) P,
          Nonempty (E.Realisation S T)) ∧
        ∀ T : MonoidalFunctor (Discrete G) P, S.IsPentagonDefect T 0 →
          ∃ A : AddTorsor (groupCohomology (unitsModule k G) 3)
              (RealisationClass S T),
            ∀ (x : groupCohomology (unitsModule k G) 3)
              (R R' : RealisedExtension S T),
              A.vadd x (RealisationClass.mk R) = RealisationClass.mk R' ↔
                RealisedExtension.IsTwist x R R' := by
  have : Simple (𝟙_ C.carrier) := hC.simple_unit
  refine ⟨exists_brauerPicardPresentation_isCategoricalGroup C, fun P _ _ _ S =>
    ⟨fun E => E.exists_realisation S, fun T hT => ?_⟩⟩
  obtain ⟨E, ⟨ρ⟩⟩ := exists_realisation_of_isPentagonDefect_zero hC hT
  have : Nonempty (RealisedExtension S T) := ⟨⟨E, ρ⟩⟩
  exact exists_addTorsor_realisationClass

end TensorCat

end
