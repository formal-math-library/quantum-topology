import Canon.Subfactor.SmallIndex.Proofs.StandardInvariant
import Canon.Subfactor.Witnesses.DualStandardInvariant

/-!
# The dual standard invariant is that of the basic construction

## Main results

* `SmallIndexSubfactors.exists_basicConstruction_haveDual_iff`
-/

open Subfactor VonNeumannAlgebra

universe w v

namespace SmallIndexSubfactors

variable {H : Type w} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {N M : VonNeumannAlgebra H}

/-- **The dual standard invariant is that of the basic construction**: for a subfactor `N ⊆ M` of
finite index, with basic construction `M ⊆ M₁`, the inclusions with the dual standard invariant are
those whose standard invariant is isomorphic to that of `M ⊆ M₁`. -/
theorem exists_basicConstruction_haveDual_iff (hN : N.IsIIOneFactor) (hM : M.IsIIOneFactor)
    (hNM : N ≤ M) (h : jonesIndex N M ≠ ⊤) :
    ∃ (M₁ : VonNeumannAlgebra H) (p : H →L[ℂ] H) (tr : (H →L[ℂ] H) →ₗ[ℂ] ℂ),
      M₁.IsIIOneFactor ∧ IsJonesProjection N.toStarSubalgebra M.toStarSubalgebra p tr ∧
      StarAlgebra.adjoin ℂ ((M.toStarSubalgebra : Set (H →L[ℂ] H)) ∪ {p}) = M₁.toStarSubalgebra ∧
      ∀ {K : Type v} [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
        (P Q : VonNeumannAlgebra K), HaveDualStandardInvariants N M P Q ↔
          HaveIsomorphicStandardInvariants M M₁ P Q := by
  obtain ⟨M₁, p, tr, hM₁, -, -, hp, ha, hd⟩ :=
    exists_haveDualStandardInvariants_basicConstruction hN hM hNM h
  exact ⟨M₁, p, tr, hM₁, hp, ha, fun P Q => ⟨haveDual_unique hd,
    haveDual_congr hd (haveIsomorphic_refl hN hM hNM h)⟩⟩

end SmallIndexSubfactors
