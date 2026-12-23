/-
Finite generation and the Ore property of reduced skein algebras.
-/
import Canon.Bridge.Proofs.Skein.Marked.DualMarks
import Canon.Bridge.Proofs.Skein.Marked.OreFactor
import Canon.Lemmas.Skein.MarkedModel
import Canon.Skein.ReducedSkein.Proofs.OreFactor
import Canon.Skein.ReducedSkein.Statements
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import Mathlib.RingTheory.Localization.FractionRing

/-!
# Finite generation and the Ore property

Over an algebraically closed field containing the ring of coefficients the reduced skein algebra
of every compact marked surface is an Ore factor, hence it is finitely generated and a two-sided
Ore domain, given the isomorphism with the algebra of framed curves on small surfaces.

## Main statements

* `Skein.ReducedSkeinAlgebra.finiteType_and_isOreDomain_of_bridge`.
-/

open scoped Manifold ContDiff
open Skein.MarkedBridge

universe u

namespace Skein

namespace ReducedSkeinAlgebra

/-- The reduced skein algebra of a compact marked surface is finitely generated and a two-sided
Ore domain, given the isomorphism with the reduced algebra of framed curves for dual marks. -/
theorem finiteType_and_isOreDomain_of_bridge {R : Type u} [CommRing R] [IsDomain R] (A : Rˣ)
    (hbridge : ∀ (S : Canon.MarkedSurface) (o : Manifold.Orientation (𝓡∂ 2) S.carrier)
      (B : Set S.carrier), S.orientation = o.toOther → IsDual S B →
      Nonempty (ReducedSkeinAlgebra o B R A ≃ₐ[R] S.ReducedSkeinAlgebra R A))
    {F : Type*} [TopologicalSpace F] [T2Space F] [SecondCountableTopology F] [CompactSpace F]
    [ChartedSpace (EuclideanHalfSpace 2) F] [IsManifold (𝓡∂ 2) ∞ F]
    {B : Set F} (S : MarkedSurface F B) :
    Algebra.FiniteType R (ReducedSkeinAlgebra S.orientation B R A) ∧
      IsOreDomain (ReducedSkeinAlgebra S.orientation B R A) ∧
      IsOreDomain (ReducedSkeinAlgebra S.orientation B R A)ᵐᵒᵖ := by
  let K := AlgebraicClosure (FractionRing R)
  have hRK : Function.Injective (algebraMap R K) := by
    rw [IsScalarTower.algebraMap_eq R (FractionRing R) K]
    exact (algebraMap (FractionRing R) K).injective.comp
      (IsFractionRing.injective R (FractionRing R))
  have h : Algebra.IsOreFactor R K (ReducedSkeinAlgebra S.orientation B R A) := by
    refine isOreFactor_of_models A (fun X _ _ _ _ _ _ oX BX hBX hsub hb => ?_) S.orientation
      S.finite S.subset_boundary
    obtain ⟨M, hM⟩ := exists_isDual oX hBX hsub
    let S' : Canon.MarkedSurface := { carrier := X, orientation := oX.toOther, marked := M }
    have : ConnectedSpace S'.carrier := ‹ConnectedSpace X›
    obtain ⟨e⟩ := hbridge S' oX BX rfl hM
    exact (isOreFactor_reducedSkeinAlgebra S' hM.boundaryMarked hb hRK A).of_algEquiv e.symm
  exact ⟨h.finiteType, h.isOreDomain hRK⟩

end ReducedSkeinAlgebra

end Skein
