import Canon.AlgebraicGeometry.Perverse.Adic.Sheaf
import Canon.AlgebraicGeometry.WeilConjectures.Weight
import Canon.StatementNotions.WebsterWilliamson.Charts.ClosedSubstack
import Canon.StatementNotions.WebsterWilliamson.Charts.LocallyConstant
import Canon.StatementNotions.WebsterWilliamson.OpenCell
import Mathlib.Algebra.Category.ModuleCat.Monoidal.Basic
import Mathlib.LinearAlgebra.Eigenspace.Basic

/-!
# The strata of the stack of a closed braid

The matrix of a crossing is upper triangular or lies in the open cell. So the crossings with upper
triangular matrices decompose the space of a closed braid into strata, products of orbits of
parabolic groups. Let `i` be the inclusion of a stratum. A complex `K` is constructible along the
strata, if the cohomology sheaves of `i^* K` and of `i^! K` are constant for every stratum.

## Main definitions

* `WebsterWilliamson.Charts.stratumPart J b K`: the complexes `i^* K` and `i^! K`, extended by
  zero.
* `WebsterWilliamson.Charts.HasFibre ℓ J b K j φ`: a cohomology sheaf on a stratum is constant, with
  the Frobenius automorphism `φ` of its fibre.
-/

open CategoryTheory Limits TensorProduct

noncomputable section

namespace WebsterWilliamson.Charts

open QuotientStack DerivedCategory

/-- The projective system of the quotients `V / ℓ ^ m V` of a module `V`. -/
def adicSystem (O : Type) [CommRing O] (ℓ : ℕ) : ModuleCat.{0} O ⥤ ℕᵒᵖ ⥤ ModuleCat.{0} O :=
  MonoidalCategory.tensoringRight _ ⋙ (Functor.whiskeringLeft _ _ _).obj
    (localCohomology.ringModIdeals (localCohomology.idealPowersDiagram (Ideal.span {(ℓ : O)})))

variable {n : ℕ} {w : List (Fin (n - 1) × Bool)} {k : Type} [Field k] [Fintype k] {F : Type}
  [Field F] [Algebra k F] [Algebra.IsAlgebraic k F] {O : Type} [CommRing O] (ℓ : ℕ)

/-- The stratum of a set `J` of crossings consists of the points where the matrices of the crossings
in `J` are upper triangular and those of the other crossings lie in the open cell. Let `i` be its
inclusion. This is the complex `i^! K` for `true`, and `i^* K` for `false`, extended by zero to the
whole stack. -/
def stratumPart (J : Finset (Fin w.length)) (b : Bool)
    (K : DerivedCategory.Plus (WeilSheaf (braidStack w k) F O)) :
    DerivedCategory.Plus (WeilSheaf (braidStack w k) F O) :=
  ((List.finRange w.length).filter (· ∉ J)).foldr
    (fun a ↦ (extension F O (braidStack.letter w k a).openPart false).obj)
    (((List.finRange w.length).filter (· ∈ J)).foldr
      (fun a ↦ (closedPart F O (braidStack.letter w k a).openPart b).obj) K)

/-- Let `i` be the inclusion of the stratum `J`. Up to isogeny, the cohomology sheaf in degree `j`
of `i^! K` for `true`, and of `i^* K` for `false`, is the constant `ℓ`-adic sheaf with the finite
free fibre `V`, on which the geometric Frobenius automorphism acts by `φ`. -/
def HasFibre (J : Finset (Fin w.length)) (b : Bool)
    (K : DerivedCategory.Plus (WeilSheaf (braidStack w k) F O)) (j : ℤ) {V : ModuleCat.{0} O}
    (φ : Aut V) : Prop :=
  Module.Finite O V ∧ Module.Free O V ∧ ∃ f : (Plus.homologyFunctor _ j).obj (stratumPart J b K) ⟶
    (Plus.homologyFunctor _ 0).obj (stratumPart J false ((Plus.singleFunctor _ 0).obj
      (locallyConstantSheaf F ((adicSystem O ℓ).obj V) ((adicSystem O ℓ).mapIso φ) ∅))),
    MorphismProperty.isogenies _ ℓ f

/-- On the stratum `J` the cohomology sheaf in degree `j` of `i^* K` or `i^! K` is constant, and the
eigenvalues of the geometric Frobenius automorphism on its fibre are Weil numbers with weights in
`U`. -/
def HasStratumWeights [IsDomain O] [CharZero O] (J : Finset (Fin w.length)) (b : Bool)
    (K : DerivedCategory.Plus (WeilSheaf (braidStack w k) F O)) (j : ℤ) (U : Set ℤ) : Prop :=
  ∃ (V : ModuleCat.{0} O) (φ : Aut V), HasFibre ℓ J b K j φ ∧
    ∀ α : AlgebraicClosure (FractionRing O), Module.End.HasEigenvalue
      (LinearMap.baseChange (AlgebraicClosure (FractionRing O)) φ.hom.hom) α →
        ∃ u ∈ U, IsWeilNumber (Nat.card k) u α

end WebsterWilliamson.Charts
