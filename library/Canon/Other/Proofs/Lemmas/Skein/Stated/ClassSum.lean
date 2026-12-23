import Canon.Other.Proofs.Lemmas.Skein.QuantumTrace.StateValue
import Canon.Other.Proofs.Lemmas.Skein.StateSumEmpty
import Canon.Other.Proofs.Skein.Stated.Algebra
import Mathlib.LinearAlgebra.PiTensorProduct.Basic

/-!
# State sums of classes

For a cut surface, the sum over compatible states of the tensor products of the classes in the
stated skein algebras of the pieces. For one piece it is the sum of the classes of the lifts.
-/

noncomputable section

open Set
open scoped Manifold ContDiff TensorProduct

namespace Canon

namespace Skein.StatedSkeinAlgebra

variable {F : Type*} [TopologicalSpace F] [ChartedSpace (EuclideanHalfSpace 2) F]
  [IsManifold (𝓡∂ 2) ∞ F] {o : ManifoldOrientation (𝓡∂ 2) F} {R : Type*} [CommRing R] {u : Rˣ}

/-- Isotopic stated tangles have the same class. -/
lemma mk_eq_of_isIsotopic {α β : StatedTangle F} (h : α.IsIsotopic β) : mk o u α = mk o u β :=
  congrArg (fun c => Ideal.Quotient.mk _ (MonoidAlgebra.single c (1 : R))) (Quotient.sound h)

/-- The class of the empty tangle is one. -/
lemma mk_empty : mk o u (StatedTangle.empty F) = 1 :=
  map_one (Ideal.Quotient.mk _)

end Skein.StatedSkeinAlgebra

namespace SurfaceGluing

open Skein

variable {S : MarkedSurface} (G : SurfaceGluing S) {R : Type*} [CommRing R] (u : Rˣ)

/-- The state sum of the classes in the pieces. -/
def classSum (α : StatedTangle S.punctured) (β : ∀ k, Tangle (G.piece k).punctured) :
    ⨂[R] k, StatedSkeinAlgebra (G.piece k).puncturedOrientation u :=
  G.stateValue R (fun k a => StatedSkeinAlgebra.mk (G.piece k).puncturedOrientation u a) α β

variable {G u} {α α' : StatedTangle S.punctured} {β β' : ∀ k, Tangle (G.piece k).punctured}

/-- The state sum of classes does not depend on the inverse image. -/
theorem classSum_eq_of_isPreimage (h : G.IsPreimage α.toTangle β)
    (h' : G.IsPreimage α.toTangle β') : G.classSum u α β = G.classSum u α β' :=
  G.stateValue_eq_of_isPreimage _ (fun _ _ _ => StatedSkeinAlgebra.mk_eq_of_isIsotopic) h h'

/-- The state sum of classes of a stack is the product of those of the factors. -/
theorem classSum_stack {α α' : StatedTangle S.punctured}
    {β β' : ∀ k, StatedTangle (G.piece k).punctured} :
    G.classSum u (α.stack α') (fun k => ((β k).stack (β' k)).toTangle) =
      G.classSum u α (fun k => (β k).toTangle) * G.classSum u α' fun k => (β' k).toTangle :=
  G.stateValue_stack _ fun _ _ _ => (StatedSkeinAlgebra.mk_mul_mk _ u _ _).symm

/-- The empty tangles are an inverse image of the empty tangle. -/
lemma isPreimage_empty : G.IsPreimage (Tangle.empty S.punctured)
    fun k => Tangle.empty (G.piece k).punctured := fun k => by
  rw [(Tangle.support_eq_empty_iff _).2 ⟨rfl, rfl⟩, (Tangle.support_eq_empty_iff _).2 ⟨rfl, rfl⟩,
    preimage_empty]

/-- The empty tangle has state sum of classes one. -/
theorem classSum_empty : G.classSum u (StatedTangle.empty S.punctured)
    (fun k => Tangle.empty (G.piece k).punctured) = 1 := by
  classical
  obtain ⟨s, hs⟩ := Finset.card_eq_one.1 (G.card_compatibleStates_of_empty
    (α := StatedTangle.empty S.punctured) ⟨rfl, rfl⟩ isPreimage_empty)
  rw [classSum, stateValue, hs, Finset.sum_singleton, PiTensorProduct.one_def]
  refine congrArg _ (funext fun k => ?_)
  refine (congrArg (StatedSkeinAlgebra.mk _ u) ?_).trans StatedSkeinAlgebra.mk_empty
  exact congrArg (StatedTangle.mk _) (funext fun p => p.1.elim0)

variable (G u) (k : Fin G.numPieces)

/-- With one piece the tensor product is the algebra of that piece. -/
def onePieceHom (hk : ∀ j, j = k) :
    (⨂[R] j, StatedSkeinAlgebra (G.piece j).puncturedOrientation u) →ₐ[R]
      StatedSkeinAlgebra (G.piece k).puncturedOrientation u :=
  haveI : Subsingleton (Fin G.numPieces) := ⟨fun i j => (hk i).trans (hk j).symm⟩
  AlgHom.ofLinearMap (PiTensorProduct.subsingletonEquiv k).toLinearMap
    (by rw [PiTensorProduct.one_def]; exact PiTensorProduct.subsingletonEquiv_apply_tprod k _)
    fun x y => by
      induction x using PiTensorProduct.induction_on with
      | smul_tprod r a =>
        induction y using PiTensorProduct.induction_on with
        | smul_tprod s b => simp [PiTensorProduct.tprod_mul_tprod]
        | add a b ha hb => simp_all [mul_add]
      | add a b ha hb => simp_all [add_mul]

variable {G u k}

/-- With one piece the state sum of classes is the sum of the classes of the lifts. -/
theorem onePieceHom_classSum (hk : ∀ j, j = k) :
    G.onePieceHom u k hk (G.classSum u α β) = ∑ s ∈ G.compatibleStates α β,
      StatedSkeinAlgebra.mk (G.piece k).puncturedOrientation u ⟨β k, s k⟩ := by
  have : Subsingleton (Fin G.numPieces) := ⟨fun i j => (hk i).trans (hk j).symm⟩
  rw [classSum, stateValue, map_sum]
  exact Finset.sum_congr rfl fun s _ => PiTensorProduct.subsingletonEquiv_apply_tprod k _

end SurfaceGluing

end Canon

end
