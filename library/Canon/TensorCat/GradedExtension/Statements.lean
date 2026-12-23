/-
Graded extensions of fusion categories and the Brauer–Picard 2-group: the main theorems.
-/
import Canon.CategoryTheory.Monoidal.CategoricalGroup.Lift
import Canon.FurtherTheorems.ExtensionMap
import Canon.TensorCat.Basic
import Canon.TensorCat.BimoduleCentreFactors
import Canon.TensorCat.GradedExtension
import Canon.TensorCat.GradedExtension.PentagonDefect
import Canon.TensorCat.GradedExtension.Realisation
import Canon.TensorCat.InvertibleClasses
import Canon.TensorCat.Picard.CentreIdentification
import Canon.TensorCat.Picard.ClassifyingSpace
import Mathlib.Algebra.AddTorsor.Defs
import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.Topology.Homotopy.HomotopyGroup

/-!
# Graded extensions of fusion categories

The theorems of Etingof, Nikshych and Ostrik on lifting a homomorphism into the Brauer–Picard
group and on realising the lifts by graded extensions.

* `TensorCat.nonempty_lift_brauerPicard_iff`: the third obstruction.
* `TensorCat.exists_torsor_lift_brauerPicard`: lifts form an `H²`-torsor, for the action by the
  attached braided autoequivalences of the centre.
* `TensorCat.gradedExtension_classification`: extensions are classified by maps `BG → BBrPic(C)`.
* `TensorCat.exists_realisation_iff_pentagonDefect`: the fourth obstruction.
* `TensorCat.exists_torsor_realisationClass`: extensions over a fixed lift form an `H³`-torsor.
-/

noncomputable section

namespace TensorCat

open CategoryTheory MonoidalCategory IsCategoricalGroup

universe w

/-- **The third obstruction for lifting a homomorphism into the Brauer–Picard group.**  Let `C` be
a fusion category over an algebraically closed field of characteristic zero and `G` a finite group.
The categorical group of invertible `C`-bimodule categories exists; in it the automorphisms of the
unit are the invertible objects of `Z(C)`; and a homomorphism `c` from `G` to its group of classes
lifts to a monoidal functor exactly when `c^* ω`, the pullback of its Sinh class, is zero.

Catalogue: qt-thm-w-eno-third-obstruction-for-lifting-a-homomorphism

First proved or stated (we believe): Etingof, Nikshych, Ostrik (2010), Fusion categories and homotopy theory.
See more: gjs-cyclic-extensions-fusion p.5 -/
theorem nonempty_lift_brauerPicard_iff {k : Type w} [Field k] [IsAlgClosed k] [CharZero k]
    (C : FinTensorCat.{w, w, w + 1} k) (hC : IsFusion k C.carrier)
    (G : Type (w + 2)) [Group G] [Finite G] :
    (∃ (P : Type (w + 2)) (_ : Category.{w + 2} P) (_ : MonoidalCategory P)
        (_ : IsCategoricalGroup P), Nonempty (BrauerPicardPresentation k C P)) ∧
      ∀ (P : Type (w + 2)) [Category.{w + 2} P] [MonoidalCategory P] [IsCategoricalGroup P]
        (S : BrauerPicardPresentation k C P),
        (∃ θ, S.IsCentreIdentification θ) ∧
          ∀ c : G →* Skeleton P, Nonempty (Lift c) ↔ obstructionClass c = 0 :=
  sorry

/-- **Lifts of a homomorphism into the Brauer–Picard group form a torsor.**  Let `C` be a fusion
category over an algebraically closed field of characteristic zero and `G` a finite group.  The
class of an invertible bimodule category `M` acts on `Inv Z(C)` by conjugation, which is the action
of the braided autoequivalence `α` of `Z(C)` attached to `M`, the one with `α z ⊙ₗ - ≅ - ⊙ᵣ z` on
`M`.  When `c^* ω = 0`, the lifts of `c : G → BrPic(C)` up to isomorphism of monoidal functors are
nonempty and form a torsor under `H²(G, Inv Z(C))`, a class acting by multiplying the
tensorators.

Catalogue: qt-thm-w-eno-lifts-of-a-homomorphism-to-brpic-c-form-an-h

First proved or stated (we believe): Etingof, Nikshych, Ostrik (2010), Fusion categories and homotopy theory.
See more: gjs-cyclic-extensions-fusion p.5
Convention: `α` is attached to `M` if `α z ⊙ₗ -` is `- ⊙ᵣ z`: it is the equivalence that the two evident functors of `Z(C)` to the bimodule endofunctors of `M`, `leftCentreModule` and `rightCentreModule`, induce (Kong–Zheng, p.15). With the sides exchanged it would be `α⁻¹`. -/
theorem exists_torsor_lift_brauerPicard {k : Type w} [Field k] [IsAlgClosed k] [CharZero k]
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
                T.vadd x (LiftClass.mk F) = LiftClass.mk F' ↔ Lift.IsTwist x F F' :=
  sorry

/-- **Classification of graded extensions by maps of classifying spaces.**  For a fusion category
`C` over an algebraically closed field of characteristic zero the space `BBrPic(C)` is path
connected, its fundamental group is the Brauer–Picard group, its second homotopy group the group
of invertible objects of `Z(C)`, its third `k^×` and the higher ones vanish; for a finite group
`G`, the extensions of `C` by `G` up to equivalence are in bijection with the pointed homotopy
classes of pointed maps `BG → BBrPic(C)`, an extension corresponding to the class that classifies
it, that of the map built from its homogeneous components.

Catalogue: qt-thm-w-eno-classification-of-graded-extensions-via-maps

First proved or stated (we believe): Etingof, Nikshych, Ostrik (2010), Fusion categories and homotopy theory.
See more: egno-tensor-categories p.282
Convention: the bijection is the one that the page means: an extension goes to the class of the map `BG → BBrPic(C)` which its homogeneous components and their products define. -/
theorem gradedExtension_classification {k : Type w} [Field k] [IsAlgClosed k] [CharZero k]
    (C : FinTensorCat.{w, w, w + 1} k) (hC : IsFusion k C.carrier)
    (G : Type (w + 2)) [Group G] [Finite G] :
    (∃ (P : Type (w + 2)) (_ : Category.{w + 2} P) (_ : MonoidalCategory P)
        (_ : IsCategoricalGroup P), Nonempty (BrauerPicardPresentation k C P)) ∧
      (∀ (P : Type (w + 2)) [Category.{w + 2} P] [MonoidalCategory P] [IsCategoricalGroup P]
        (_ : BrauerPicardPresentation k C P),
        Nonempty (HomotopyGroup.Pi 1 (brauerPicardSpace C).right (brauerPicardSpace C).pt ≃*
          Skeleton P)) ∧
      PathConnectedSpace (brauerPicardSpace C).right ∧
      Nonempty (HomotopyGroup.Pi 2 (brauerPicardSpace C).right (brauerPicardSpace C).pt ≃*
          InvertibleClasses (DrinfeldCenter C.carrier)) ∧
      Nonempty (HomotopyGroup.Pi 3 (brauerPicardSpace C).right (brauerPicardSpace C).pt ≃* kˣ) ∧
      (∀ n : ℕ, 4 ≤ n →
        Subsingleton (HomotopyGroup.Pi n (brauerPicardSpace C).right (brauerPicardSpace C).pt)) ∧
      ∃ e : Quot (GradedExtension.IsEquivalent (C := C) (G := G)) ≃
          AlgebraicTopology.PointedHomotopyClasses (AlgebraicTopology.nerveClassifyingSpace G)
            (brauerPicardSpace C),
        ∀ E c, e (Quot.mk _ E) = c ↔ FurtherTheorems.IsClassifyingClass E c :=
  sorry

/-- **The fourth obstruction.**  Let `C` be a fusion category over an algebraically closed field of
characteristic zero and `G` a finite group.  The automorphisms of an equivalence of invertible
bimodule categories are the scalars `k^×`; every extension determines a lift `T : G → BrPic(C)`;
the pentagon defect of a lift `T` is one class `O₄(T) ∈ H⁴(G, k^×)`, whatever the choices; and `T`
is realised by an extension exactly when `O₄(T) = 0`.

Catalogue: qt-thm-w-eno-fourth-obstruction-in-h-4-g-k-for-realising

First proved or stated (we believe): Etingof, Nikshych, Ostrik (2010), Fusion categories and homotopy theory.
See more: egno-tensor-categories p.282 -/
theorem exists_realisation_iff_pentagonDefect {k : Type w} [Field k] [IsAlgClosed k] [CharZero k]
    (C : FinTensorCat.{w, w, w + 1} k) (hC : IsFusion k C.carrier)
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
              ((∃ E : GradedExtension C G, Nonempty (E.Realisation S T)) ↔ x = 0) :=
  sorry

/-- **Extensions over a fixed lift form an `H³(G, k^×)`-torsor.**  Let `C` be a fusion category
over an algebraically closed field of characteristic zero and `G` a finite group.  If the pentagon
defect of a lift `T` vanishes, the extensions with an identification of their lift with `T`, up to
compatible equivalence, are nonempty and form a torsor under `H³(G, k^×)`, a class acting by
multiplying the associativity constraint on homogeneous objects.

Catalogue: qt-thm-w-extensions-over-a-fixed-lift-to-the-brauerpicard

First proved or stated (we believe): Etingof, Nikshych, Ostrik (2010), Fusion categories and homotopy theory.
See more: egno-tensor-categories p.282 -/
theorem exists_torsor_realisationClass {k : Type w} [Field k] [IsAlgClosed k] [CharZero k]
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
                RealisedExtension.IsTwist x R R' :=
  sorry

end TensorCat

end
