import Canon.StatementNotions.WebsterWilliamson.ClosedPart
import Canon.StatementNotions.WebsterWilliamson.ConstantSheaf
import Canon.StatementNotions.WebsterWilliamson.OpenCell
import Mathlib.Algebra.Category.ModuleCat.Monoidal.Basic
import Mathlib.Algebra.Homology.LocalCohomology

/-!
# The strata of the stack of a closed braid

The matrix of a crossing is upper triangular or lies in the open cell. So the crossings with upper
triangular matrices decompose the space of a closed braid into strata, products of orbits of
parabolic groups.

## Main definitions

* `WebsterWilliamson.Weil.stratumPart J b K`: the restrictions `i^* K` and `i^! K` of a complex to a
  stratum, extended by zero.
* `WebsterWilliamson.Weil.IsConstantOn ℓ J G φ`: a Weil sheaf on a stratum is constant, with the
  Frobenius automorphism `φ` of its fibre.
-/

open CategoryTheory Limits TensorProduct

noncomputable section

namespace WebsterWilliamson.Weil

open QuotientStack DerivedCategory

variable {n : ℕ} {w : List (Fin (n - 1) × Bool)} {k : Type} [Field k] [Fintype k] {F : Type}
  [Field F] [Algebra k F] [Algebra.IsAlgebraic k F] {R : Type} [CommRing R]

/-- The stratum of a set `J` of crossings consists of the points where the matrices of the crossings
in `J` are upper triangular and those of the other crossings lie in the open cell. Let `i` be its
inclusion. This is the complex `i^! K` for `true`, and `i^* K` for `false`, extended by zero to the
whole stack. -/
def stratumPart (J : Finset (Fin w.length)) (b : Bool)
    (K : DerivedCategory.Plus (WeilSystem (braidStack w k) F R)) :
    DerivedCategory.Plus (WeilSystem (braidStack w k) F R) :=
  ((List.finRange w.length).filter (· ∉ J)).foldr
    (fun a ↦ ((restriction F (braidStack.openCell w k a) R).mapDerivedPlus ⋙
      extension F R _ false).obj)
    (((List.finRange w.length).filter (· ∈ J)).foldr
      (fun a ↦ (closedPart F R (braidStack.openCell w k a) b ⋙
        (closedImage F R _).mapDerivedPlus).obj) K)

/-- The projective system of the quotients `V / ℓ ^ m V` of a module `V`. -/
def adicSystem (ℓ : ℕ) : ModuleCat.{0} R ⥤ ℕᵒᵖ ⥤ ModuleCat.{0} R :=
  MonoidalCategory.tensoringRight _ ⋙ (Functor.whiskeringLeft _ _ _).obj
    (localCohomology.ringModIdeals (localCohomology.idealPowersDiagram (Ideal.span {(ℓ : R)})))

/-- Up to isogeny, the Weil sheaf `G` is the extension by zero of a constant sheaf on the stratum
`J`. This is the constant `ℓ`-adic sheaf with the finite free fibre `V`, on which the geometric
Frobenius automorphism acts by `φ`. -/
def IsConstantOn (ℓ : ℕ) (J : Finset (Fin w.length)) (G : WeilSystem (braidStack w k) F R)
    {V : ModuleCat.{0} R} (φ : Aut V) : Prop :=
  Module.Finite R V ∧ Module.Free R V ∧ ∃ f : G ⟶ (Plus.homologyFunctor _ 0).obj
    (stratumPart J false ((Plus.singleFunctor _ 0).obj
      (constantSystem _ F ((adicSystem ℓ).mapIso φ)))), MorphismProperty.isogenies _ ℓ f

end WebsterWilliamson.Weil
