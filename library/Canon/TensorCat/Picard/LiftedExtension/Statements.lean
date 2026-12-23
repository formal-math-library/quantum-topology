/-
The obstruction theory of braided G-crossed extensions.
-/
import Canon.AlgebraicTopology.BasedRealization
import Canon.CategoryTheory.Monoidal.CategoricalGroup.Lift
import Canon.TensorCat.Centralizer
import Canon.TensorCat.InvertibleClasses
import Canon.TensorCat.Nondegenerate
import Canon.TensorCat.Picard
import Canon.TensorCat.Picard.FourthKInvariant
import Canon.TensorCat.Picard.KInvariantPullback
import Canon.TensorCat.Picard.LiftedExtension
import Mathlib.Algebra.Torsor.Defs
import Mathlib.Analysis.Complex.Circle
import Mathlib.CategoryTheory.Monoidal.Skeleton
import Mathlib.Topology.Homotopy.HomotopyGroup

/-!
# Obstruction theory for braided G-crossed extensions

* `TensorCat.braidedGCrossedExtension_obstructions`: lifts of `ρ : G → Aut^br(C)` are governed by
  `H³` and `H²` with values in the invertible objects, and the braided `G`-crossed extensions
  with a given lift by `H⁴` and `H³` with values in `ℂ^×`.
-/

noncomputable section

namespace TensorCat

open CategoryTheory MonoidalCategory IsCategoricalGroup FurtherTheory.FourthInvariant

open scoped Topology

/-- **Obstruction theory for braided `G`-crossed extensions.** Let `C` be a non-degenerate braided
fusion category over `ℂ` and `G` a finite group. Its Müger centre is trivial, which is what the
Picard 2-group is built from. The double braiding identifies the finite abelian
group `A` of invertible objects with `π₁` of the categorical group `Aut^br(C)`, equivariantly for
`g · [a] = [ρ(g)(a)]`; `Aut^br(C)` is the 2-truncation of the Picard 2-group, whose `π₃` is `ℂ^×`;
and `H^n(G, U(1)) ≅ H^n(G, ℂ^×)` for `n ≥ 1`. The classifying space of the Picard 2-group thus
has a k-invariant `k₄ ∈ H⁴(BAut^br(C), ℂ^×)`, one class. A homomorphism `ρ : G → Aut^br(C)` lifts
exactly when the pullback of the Sinh class of `Aut^br(C)` vanishes, and then the lifts form a torsor
under `H²(G, A)` acting by twisting tensorators. For each lift `L` the fourth obstruction
is `O₄(L) = L^*(k₄) ∈ H⁴(BG, ℂ^×) ≅ H⁴(G, ℂ^×)`, some extension has associated lift `L` exactly
when it vanishes, and then those extensions form a torsor under `H³(G, ℂ^×)` acting by twisting the
associativity constraint.

Catalogue: qt-thm-w-obstruction-theory-for-g-crossed-braided-extensi

First proved or stated (we believe): Etingof, Nikshych, Ostrik (2010), Fusion categories and homotopy theory.
See more: bbcw-symmetry-fractionalization-defects p.163
Convention: `BAut^br(C)` is the nerve of that categorical group, `k₄` the k-invariant over it of the Picard 2-group for the reversed braiding, whose nerve is the opposite simplicial set, `L^*` its pullback; `U(1)`-coefficients are replaced by `ℂ^×` through the isomorphism stated. -/
theorem braidedGCrossedExtension_obstructions (C : FinTensorCat.{0, 0, 1} ℂ)
    [BraidedCategory C.carrier] [IsFusion ℂ C.carrier] (hN : IsNondegenerate ℂ C.carrier)
    (G : Type 1) [Group G] [Finite G] :
    ∃ hC : HasTrivialMugerCenter C.carrier,
    (Finite (InvertibleClasses C.carrier) ∧ (∀ a b : InvertibleClasses C.carrier, a * b = b * a) ∧
      ∃ Φ : InvertibleClasses C.carrier ≃* Aut (𝟙_ (BraidedAutGroupoid ℂ C.carrier)),
        (∀ (a : InvertibleClasses C.carrier) (x : C.carrier), toSkeleton x = a → ∀ X : C.carrier,
          ((Φ a).hom.iso.hom.hom.hom.app X : X ⟶ X) ▷ x = (β_ X x).hom ≫ (β_ x X).hom) ∧
        ∀ (F : BraidedAutGroupoid ℂ C.carrier) (a b : InvertibleClasses C.carrier) (x : C.carrier),
          toSkeleton x = a → toSkeleton (F.of.obj.toFunctor.obj x) = b →
            (unitAutModule (BraidedAutGroupoid ℂ C.carrier)).ρ (toSkeleton F)
              (Additive.ofMul (Φ a)) = Additive.ofMul (Φ b)) ∧
    ((∃ (P : Type 2) (_ : Category.{2} P) (_ : MonoidalCategory P),
        Nonempty (PicardPresentation ℂ C hC P)) ∧
      (∀ (P : Type 2) [Category.{2} P] [MonoidalCategory P] (_ : PicardPresentation ℂ C hC P),
        ∃ e : P ≌ BraidedAutGroupoid ℂ C.carrier, Nonempty e.functor.Monoidal) ∧
      Nonempty (π_ 3 (SSet.toTop.obj (picardSSet C hC)) (SSet.realizationPoint (picardVertex C hC)) ≃*
        ℂˣ)) ∧
    (∀ n, 1 ≤ n → Nonempty
      (groupCohomology (Rep.trivial (ULift.{1} ℤ) G (ULift.{1} (Additive Circle))) n ≅
        groupCohomology (trivialUnitsModule.{0, 1} ℂ G) n)) ∧
    ∃ κ : classifyingCohomology (BraidedAutGroupoid ℂ C.carrier) (Additive ℂˣ) 4,
      (∀ κ', IsFourthKInvariant C κ' ↔ κ' = κ) ∧
    ∀ ρ : G →* Skeleton (BraidedAutGroupoid ℂ C.carrier),
      ((Nonempty (Lift ρ) ↔ obstructionClass ρ = 0) ∧
        (obstructionClass ρ = 0 →
          ∃ T : AddTorsor
              (groupCohomology (Rep.res ρ (unitAutModule (BraidedAutGroupoid ℂ C.carrier))) 2)
              (LiftClass ρ),
            ∀ (x : groupCohomology
                (Rep.res ρ (unitAutModule (BraidedAutGroupoid ℂ C.carrier))) 2)
              (F F' : Lift ρ),
              T.vadd x (LiftClass.mk F) = LiftClass.mk F' ↔ Lift.IsTwist x F F')) ∧
      ∀ L : Lift ρ,
        (∀ y, IsFourthObstruction L.1 y ↔ y = discreteCohomologyEquiv.{0, 1} (Additive ℂˣ) G 4
            (classifyingCohomology.map L.1 (Additive ℂˣ) 4 κ)) ∧
          (Nonempty (LiftedExtension L.1) ↔ discreteCohomologyEquiv.{0, 1} (Additive ℂˣ) G 4
            (classifyingCohomology.map L.1 (Additive ℂˣ) 4 κ) = 0) ∧
          (discreteCohomologyEquiv.{0, 1} (Additive ℂˣ) G 4
              (classifyingCohomology.map L.1 (Additive ℂˣ) 4 κ) = 0 →
            ∃ T : AddTorsor (groupCohomology (trivialUnitsModule.{0, 1} ℂ G) 3)
                (Quot (LiftedExtension.IsEquivalent (L := L.1))),
              ∀ (c : groupCohomology (trivialUnitsModule.{0, 1} ℂ G) 3)
                (E E' : LiftedExtension L.1),
                T.vadd c (Quot.mk _ E) = Quot.mk _ E' ↔ LiftedExtension.IsTwist c E E') :=
  sorry

end TensorCat

end
