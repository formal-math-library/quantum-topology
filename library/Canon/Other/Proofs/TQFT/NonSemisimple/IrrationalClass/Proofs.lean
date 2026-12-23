import Canon.Other.Proofs.Lemmas.TQFT.NonSemisimple.Composite.ClosedValue
import Canon.Other.Proofs.Lemmas.TQFT.NonSemisimple.Composite.Existence
import Canon.Other.Proofs.Lemmas.TQFT.NonSemisimple.Composite.Unique
import Canon.Other.Proofs.Lemmas.QuantumInvariant.CGP.Extended.Invariant
import Canon.Other.Proofs.Lemmas.TQFT.NonSemisimple.Johnson.Maps
import Canon.Other.Proofs.Lemmas.TQFT.NonSemisimple.Johnson.ModelInstance
import Canon.Other.Proofs.Lemmas.TQFT.NonSemisimple.Johnson.PairCylinder
import Canon.Other.Proofs.Lemmas.TQFT.NonSemisimple.Johnson.TwistModel
import Canon.Other.Proofs.Lemmas.TQFT.NonSemisimple.MappingCylinderUnique
import Canon.Other.Proofs.Manifold.Surface.BoundingPair
import Canon.Other.Proofs.TQFT.NonSemisimple.GradedStateSpace
import Canon.Other.Proofs.TQFT.NonSemisimple.IrrationalClass

/-!
# Proof that Johnson generators act with infinite order on the graded state spaces
-/

noncomputable section

open CategoryTheory.Limits Set
open scoped Manifold ContDiff

namespace Canon

open DecoratedCobordism

-- `ℂ` over itself keeps the scalar tower of the statement, not that of a C⋆-algebra
attribute [local instance 1100] IsScalarTower.left
attribute [local instance 1200] Finsupp.isScalarTower

/-- For an irrational class in genus at least three, no positive power of a Johnson generator acts
by a scalar on the graded state space of any pairing by the invariant `Z`, and such a pairing
exists.

Route: Theorem 6.9 of Blanchet–Costantino–Geer–Patureau-Mirand. The invariant and the pairing:
`ColouredTriple.existsUnique_isExtendedCGPInvariant`, `existsUnique_isZValue`,
`exists_isStatePairing`. A handlebody with a spine having the two curves as meridians of two
edges, and colourings giving non-zero vectors (for Proposition 6.7):
`JohnsonModel.exists_handleSites`, `JohnsonModel.exists_modelWeight`, the circles round pairs of
strands removed by the fusion rule (Lemma A.4)
`UnrolledWeightModule.sum_kirbyColour_eval_encircling_pair`. The twist scalars and the irrational
degree: `JohnsonModel.exists_twistModels`, `IsStatePairing.exists_twistPairs`.
Departures: no basis of the state space is used. For each of two colourings a state and a test on
the surface beside one grading sphere are cut off from a closed triple; the iterate multiplies
their pairing by two different factors, so acts by no scalar. -/
theorem johnsonGenerator_infinite_order_proved (r : ℕ) [r.AtLeastTwo] (hr : 3 ≤ r) (hr4 : ¬ 4 ∣ r)
    (S : DecoratedSurface r) {g : ℕ} (hg : 3 ≤ g) (hS : IsSurfaceOfType g 0 S.surface.carrier)
    (hcolour : ∀ i, ¬ IsZero (S.colour i)) (hω : S.IsIrrational)
    (a b : ℝ × ℝ → S.surface.carrier)
    (hab : IsBoundingPair S.surface.orientation (range fun i ↦ (S.point i).proj) 1 a b)
    (ha : Disjoint (range a) (range S.basePoint)) (hb : Disjoint (range b) (range S.basePoint)) :
    (∃ P : ∀ T : DecoratedSurface r, DecoratedCobordism T (DecoratedSurface.empty r) →
        DecoratedCobordism (DecoratedSurface.empty r) T → ℂ, IsStatePairing P) ∧
      ∀ P : ∀ T : DecoratedSurface r, DecoratedCobordism T (DecoratedSurface.empty r) →
        DecoratedCobordism (DecoratedSurface.empty r) T → ℂ, IsStatePairing P →
        ∃ (φ : S.surface.carrier ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ S.surface.carrier)
          (hφ : IsOrientationPreserving S.surface.orientation S.surface.orientation φ),
          (∀ x, φ x = (hab.map : S.surface.carrier ≃ₜ S.surface.carrier) x) ∧
            (∃ M : DecoratedCobordism S S, M.IsMappingCylinder φ hφ ∧
              ∃ F, IsGradedStateSpaceMap P M F) ∧
            ∀ (M : DecoratedCobordism S S) (F : gradedStateSpace P S →ₗ[ℂ] gradedStateSpace P S),
              M.IsMappingCylinder φ hφ → IsGradedStateSpaceMap P M F →
                ∀ n : ℕ, 1 ≤ n → ∀ c : ℂ, F ^ n ≠ c • LinearMap.id := by
  have hE := ColouredTriple.existsUnique_isExtendedCGPInvariant hr4
  have hI := ColouredTriple.IsExtendedCGPInvariant.of_isDiffeomorphic hr4
  have hZ := existsUnique_isZValue hE hI
  have hIC : ∀ (C C' : DecoratedCobordism (DecoratedSurface.empty r) (DecoratedSurface.empty r)) z,
      C.IsDiffeomorphic C' → C.IsZValue z → C'.IsZValue z :=
    fun _ _ _ h hz ↦ IsZValue.of_isDiffeomorphic hI h hz
  refine ⟨exists_isStatePairing (fun _ W N ↦ exists_isComposite W N)
    (fun _ _ _ _ _ h h' ↦ IsComposite.isDiffeomorphic h h') hZ hIC, fun P hP ↦ ?_⟩
  have := hS.connectedSpace
  obtain ⟨L, hL⟩ := hab.exists_relabelling ha hb
  have hcyl := S.isIdentity_identityCylinder.relabel L
  refine ⟨L.toDiffeomorph, L.preserves, hL, ⟨_, hcyl,
    hP.exists_isGradedStateSpaceMap_relabel hZ
      (fun _ _ _ _ _ _ h h' ↦ IsComposite.isDiffeomorphic h h') L⟩,
    fun M F hM hF n hn c ↦ ?_⟩
  obtain ⟨k, x₀, x₁, θ₁, θ₂, θ₁', θ₂', phase, hx₀, hx₁, hθ, hphase, ⟨T⟩, ⟨T'⟩⟩ :=
    JohnsonModel.exists_twistModels hr hg hS hcolour hω hab ha hb
  obtain ⟨m, rfl⟩ : ∃ m : ℤ, k = -m := ⟨-k, (neg_neg k).symm⟩
  obtain ⟨W, W', N, N', ρ, ρ', h₁, h₂, h₃, h₄, h₅⟩ :=
    hP.exists_twistPairs hE hI hr4 hω hab L hL hx₀ hx₁ hθ hphase T T' n hn
  exact hF.pow_ne_smul_id L (fun m I K hI' hK ↦ hK.isDiffeomorphic_relabel hM hI')
    h₁ h₂ h₃ h₄ h₅ c

end Canon

end
