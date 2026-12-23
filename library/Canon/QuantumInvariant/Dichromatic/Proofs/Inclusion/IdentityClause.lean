/-
The identity functor and the Crane–Yetter invariant of an arbitrary premodular category.
-/
import Canon.QuantumInvariant.Dichromatic.Proofs.Identity
import Canon.QuantumInvariant.Dichromatic.Proofs.Inclusion.StateSumUnique

/-!
# The identity clause

For every premodular category the Crane–Yetter invariant is one number, and when the category
has trivial Müger centre that number is also the one dichromatic invariant of the identity
functor.

## Main results

* `HandleCalculus.Inclusion.exists_craneYetter_and_identity`: the number.
-/

open CategoryTheory MonoidalCategory TensorCat
open scoped Manifold ContDiff

universe w v u

namespace HandleCalculus.Inclusion

/-- The Crane–Yetter invariant is one number, which for trivial Müger centre is the dichromatic
invariant of the identity functor. -/
theorem exists_craneYetter_and_identity {k : Type w} [Field k] [IsAlgClosed k] [CharZero k]
    {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C] [MonoidalCategory C]
    [BraidedCategory C] [RightRigidCategory C] (θ : 𝟭 C ≅ 𝟭 C) (hC : IsPremodular k θ)
    (W : Type) [TopologicalSpace W] [T2Space W] [SecondCountableTopology W]
    [ChartedSpace (EuclideanSpace ℝ (Fin 4)) W] [IsManifold (𝓡 4) ∞ W] [CompactSpace W]
    [ConnectedSpace W] (o : Manifold.Orientation (𝓡 4) W) :
    letI : PivotalCategoryB C := twistPivotal θ hC.2.1
    ∃ z : k, (∀ z' : k, IsCraneYetterInvariant k θ W o z' ↔ z' = z) ∧
      (HasTrivialMugerCenter C →
        ∀ z' : k, Dichromatic.IsInvariant k θ (𝟭 C) W o z' ↔ z' = z) := by
  obtain ⟨z, hz⟩ := exists_forall_isCraneYetterInvariant_iff θ hC W o
  refine ⟨z, hz, fun hZ => ?_⟩
  obtain ⟨z₀, h₀, hI⟩ :=
    Dichromatic.isInvariant_id_iff_stateSum_of_hasTrivialMugerCenter θ hC hZ W o
  obtain rfl : z₀ = z := (hz z₀).1 ((h₀ z₀).2 rfl)
  exact hI

end HandleCalculus.Inclusion
