/-
Loops of the vector spaces in a presented space have adjoints on both sides.
-/
import Canon.BraidedDualizability.TensExistence.Proofs.Tens.Exchange
import Canon.BraidedDualizability.TensExistence.Proofs.Tens.Fixed
import Canon.BraidedDualizability.TensExistence.Proofs.Tens.Invertible
import Canon.PrTensor.Presentation.Proofs.AdjointOne.Loops.Labels
import Mathlib.CategoryTheory.Bicategory.Adjunction.Basic

/-!
# Adjoints of loops of the vector spaces

An exact pairing in the monoidal category of loops under composition is an adjunction. The duality
argument for tensor categories runs on the labels of loops, so every loop is a left and a right
adjoint, with the loop of the opposite tensor category as its adjoint.

* `BraidedDualizability.AdjointOne.adjunctionOfExactPairing`: the translation.
* `BraidedDualizability.AdjointOne.isLeftAdjoint_loop`, `isRightAdjoint_loop`: the adjoints.
-/

noncomputable section

universe v u w w' u'

open CategoryTheory MonoidalCategory PrTensor
open HigherCat HigherCat.NUpleSimplicialSpace

namespace BraidedDualizability.AdjointOne

open Reading LevelOne

/-- An exact pairing of endomorphisms of an object of a bicategory is an adjunction. -/
def adjunctionOfExactPairing {B : Type u'} [Bicategory.{w, w'} B] {a : B} {f g : a ⟶ a}
    (p : ExactPairing f g) : Bicategory.Adjunction f g where
  unit := p.coevaluation'
  counit := p.evaluation'
  left_triangle := by
    simpa [Bicategory.leftZigzag, bicategoricalComp] using p.evaluation_coevaluation'
  right_triangle := by
    simpa [Bicategory.rightZigzag, bicategoricalComp] using p.coevaluation_evaluation'

variable {k : Type u} [Field k] {S : SubBrTens k} {A : SegalGamma ⥤ NUpleSimplicialSpace.{v} 4}
  {P : BrTensPresentation S A} {B : Type u'} [Bicategory.{w, w'} B] {C₀ : Comparison P.complete B}
  (h₁ : ∀ {X Y : BrTensCat k} (C : CentralAlg X Y), S.one C)
  (h₂ : ∀ {X Y : BrTensCat k} {C D : CentralAlg X Y} (M : CenteredBimod C D), S.two M)
  (h₃ : ∀ {X Y : BrTensCat k} {C D : CentralAlg X Y} {M N : CenteredBimod C D} (F : M ⟶ N),
    S.three F)

include h₁ h₂ h₃ in
/-- A loop pairs with others on both sides. -/
theorem exists_exactPairings_loop (l : vectObj P C₀ ⟶ vectObj P C₀) :
    (∃ r, Nonempty (ExactPairing l r)) ∧ ∃ r, Nonempty (ExactPairing r l) :=
  (loopLabels P C₀ h₁ h₂ h₃).exists_exactPairings_of_exchange
    (fun _ _ F _ hF => ((loopLabels P C₀ h₁ h₂ h₃).coev_exchange_and_ev_exchange F hF).symm)
    (loopLabels P C₀ h₁ h₂ h₃).exists_fixed l

include h₁ h₂ h₃ in
/-- Every loop of the vector spaces has a right adjoint. -/
theorem isLeftAdjoint_loop (l : vectObj P C₀ ⟶ vectObj P C₀) : Bicategory.IsLeftAdjoint l := by
  obtain ⟨r, ⟨p⟩⟩ := (exists_exactPairings_loop h₁ h₂ h₃ l).1
  exact Bicategory.IsLeftAdjoint.mk (adjunctionOfExactPairing p)

include h₁ h₂ h₃ in
/-- Every loop of the vector spaces has a left adjoint. -/
theorem isRightAdjoint_loop (l : vectObj P C₀ ⟶ vectObj P C₀) : Bicategory.IsRightAdjoint l := by
  obtain ⟨r, ⟨p⟩⟩ := (exists_exactPairings_loop h₁ h₂ h₃ l).2
  exact Bicategory.IsRightAdjoint.mk (adjunctionOfExactPairing p)

end BraidedDualizability.AdjointOne

end
