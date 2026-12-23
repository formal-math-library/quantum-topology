import Canon.Other.Proofs.Lemmas.Category.Frobenius.CrosscapComplete
import Canon.Other.Proofs.Lemmas.Category.Frobenius.CrosscapTransport
import Canon.Other.Proofs.Lemmas.Category.SymmetricMonoidalBicategory.EndUnit.Braiding
import Canon.Other.Proofs.Lemmas.TQFT.Extended.ClosedComparison.UnorientedMonoidal
import Canon.Other.Proofs.Lemmas.TQFT.Surface.UnorientedCircleAlgebra

/-!
# States of a connected closed object with involution and crosscap are composites

For signs with one value a connected closed Moore bordism is a circle, and whatever commutative
Frobenius structure, involution and crosscap it has go to the discs, pairs of pants, inversion and
Möbius band. So every state of its powers is a composite of operations, involution and crosscap.

## Main results

* `MooreBordism.exists_crosscapComparison`.
* `MooreBordism.isCrosscapHom_state`: completeness.
-/

open CategoryTheory MonoidalCategory
open scoped MonObj ComonObj

noncomputable section

namespace Canon.TQFT

open scoped _root_.Manifold ContDiff in
/-- A connected closed one-manifold is a circle. -/
theorem nonempty_diffeomorph_circle_of_connected (X : ClosedManifold 1)
    [ConnectedSpace X.carrier] : Nonempty (X.carrier ≃ₘ^∞⟮𝓡 1, 𝓡 1⟯ Circle) := by
  obtain ⟨n, ⟨φ⟩⟩ := exists_circlePower_diffeomorph_unoriented X
  have : ConnectedSpace (circlePower n).manifold.carrier :=
    φ.symm.toHomeomorph.surjective.connectedSpace φ.symm.continuous
  have hone : ∀ i j : Fin n, i = j := fun i j ↦ by
    rw [← circleIndex_incl i 1, (isLocallyConstant_circleIndex n).apply_eq_of_isPreconnected
      isPreconnected_univ (Set.mem_univ (circlePowerIncl n i 1))
      (Set.mem_univ (circlePowerIncl n j 1)), circleIndex_incl]
  obtain rfl : n = 1 := by
    obtain ⟨i, -⟩ := exists_circlePowerIncl (Classical.arbitrary (circlePower n).manifold.carrier)
    have h := Fintype.card_le_one_iff_subsingleton.2 ⟨hone⟩
    rw [Fintype.card_fin] at h
    have := i.pos
    omega
  exact ⟨φ.symm.trans ((Diffeomorph.sumComm (𝓡 1) (ClosedManifold.empty 1).carrier ∞ Circle).trans
    (Diffeomorph.sumEmpty (𝓡 1) Circle ∞))⟩

end Canon.TQFT

namespace Canon.MooreBordism

open FrobeniusWord SymmetricMonoidalBicategoryData

attribute [local instance] TQFT.unorientedCircleMonObj TQFT.unorientedCircleComonObj
  TQFT.isFrobeniusObj_unorientedCircle TQFT.isCommMonObj_unorientedCircle

variable {S : Type} [InvolutiveNeg S] [Unique S] {A : (unit : BordismPoints S) ⟶ unit}
  [ConnectedSpace ((unorientedEndComparison S).obj A).manifold.carrier]
  [MonObj A] [ComonObj A] {φ : A ⟶ A} {θ : 𝟙_ _ ⟶ A} [IsMonHom φ]

/-- The comparison carries the operations, involution and crosscap of a connected closed object
to those of the circle. -/
theorem exists_crosscapComparison (hA : IsCrosscap φ θ) :
    ∃ i : (unorientedEndComparison S).obj A ≅ TQFT.unorientedCircle,
      CrosscapComparison (unorientedEndComparison S) i φ θ TQFT.circleReflection
        TQFT.mobiusHom := by
  obtain ⟨σ⟩ := TQFT.nonempty_diffeomorph_circle_of_connected
    ((unorientedEndComparison S).obj A).manifold
  exact ⟨UnorientedBord.isoOfDiffeomorph (Y := TQFT.unorientedCircle) σ,
    .of_unique _ hA fun h₁ h₂ h₃ h₄ h₅ h₆ ↦
      TQFT.eq_of_laws_unorientedCircle h₁ h₂ h₃ h₄ h₅ h₆⟩

variable [IsFrobeniusObj A] [IsCommMonObj A] [IsComonHom φ]

/-- Every state of a power of a connected closed object is a composite of operations, involution
and crosscap. -/
theorem isCrosscapHom_state (hA : IsCrosscap φ θ) {n : ℕ}
    (x : tensorPow A 0 ⟶ tensorPow A n) : IsCrosscapHom φ θ x := by
  obtain ⟨i, hi⟩ := exists_crosscapComparison hA
  exact hi.isCrosscapHom_of_states hA (TQFT.isSeparating_mobiusHom rfl rfl rfl rfl)
    (fun y ↦ TQFT.isCrosscapHom_unorientedCircle rfl rfl rfl rfl
      TQFT.isOrientationReversing_turn_false y) x

end Canon.MooreBordism
