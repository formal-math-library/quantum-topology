/-
The intertwiner invariant, given hyperbolisation of Haken manifolds bounded by tori.
-/
import Canon.Bridge.Proofs.Hyperbolic.FibreHolonomyUnique
import Canon.QuantumTeichmuller.HyperbolicShadow.Proofs.AperiodicPseudoAnosov
import Canon.QuantumTeichmuller.HyperbolicShadow.Proofs.Combinatorics
import Canon.QuantumTeichmuller.HyperbolicShadow.Proofs.GivenHolonomy
import Canon.QuantumTeichmuller.HyperbolicShadow.Proofs.HolonomyExistence
import Canon.QuantumTeichmuller.HyperbolicShadow.Proofs.MappingClass
import Canon.QuantumTeichmuller.HyperbolicShadow.Proofs.Representation

/-!
# The intertwiner invariant, given hyperbolisation

The statement of `Canon.QuantumTeichmuller.HyperbolicShadow.Statements` for the intertwiner
invariant follows from the hyperbolisation of Haken manifolds bounded by tori, which is the
hypothesis `hyp`.

## Main results

* `QuantumTeichmuller.intertwiner_invariant_of_hyperbolisation`
-/

open scoped Manifold ContDiff MatrixGroups
open FareySet FareySet.IdealTriangulation

namespace QuantumTeichmuller

variable {S Sbar : Type*} [TopologicalSpace S] [TopologicalSpace Sbar] [ChartedSpace ℂ S]
  [IsManifold 𝓘(ℝ, ℂ) ∞ S] {G C E : Type} [Group G] [CircularOrder C] [MulAction G C]
  [TopologicalSpace E] [MulAction G E] [SimplyConnectedSpace E] {π : E → S} {cusp : C → Filter E}

/-- **The intertwiner invariant, given hyperbolisation**: if Haken manifolds bounded by tori are
hyperbolic apart from the two interval bundles, all clauses of the theorem of Bonahon and Liu
hold. -/
theorem intertwiner_invariant_of_hyperbolisation
    (hyp : ∀ (M : Type) [TopologicalSpace M] [T2Space M] [SecondCountableTopology M]
      [ChartedSpace (EuclideanHalfSpace 3) M] [IsManifold (𝓡∂ 3) ∞ M]
      [CompactSpace M] [ConnectedSpace M],
      Manifold.IsOrientableB (𝓡∂ 3) M → Manifold3.IsIrreducible M →
      Manifold3.HasToroidalBoundary M → (TopManifold.boundary 3 M).Nonempty →
      Manifold3.IsPi1Injective (TopManifold.boundary 3 M) → ∀ x : M,
      (∀ H : Subgroup (FundamentalGroup M x), Nonempty (H ≃* Multiplicative (ℤ × ℤ)) →
        ∃ C ∈ FundamentalGroup.peripheralStructureB 3 M x, ∃ K ∈ C, H ≤ K) →
      Nonempty (M ≃ₜ (Circle × Circle) × unitInterval) ∨
        (∃ (F : Type) (_ : TopologicalSpace F) (p : M → F),
          Surface.IsNonorientableOfGenus F 2 ∧ IsIBundle p) ∨
        Hyperbolic.CarriesFiniteVolumeStructure ↥(TopManifold.boundary 3 M)ᶜ)
    {ι₀ : S → Sbar} {g k n : ℕ}
    (hS : Surface.IsPuncturedSurface ι₀ g k) (hk : 1 ≤ k) (hgk : 2 < 2 * g + k)
    (hgk' : (g, k) ≠ (0, 3)) (o : Manifold.Orientation 𝓘(ℝ, ℂ) S)
    (T₀ : FareySet.IdealTriangulation G π cusp (Fin n)) (ho : InducesOrientation o π cusp)
    (φ : S ≃ₘ⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ S) (hφ : o.Preserves o φ)
    (hap : φ.toHomeomorph.IsHomotopicallyAperiodic) (q : ℂˣ) {N : ℕ} (hN : Odd N)
    (hq : IsPrimitiveRoot (q : ℂ) N) :
    (n = 6 * g + 3 * k - 6 ∧
      (∀ (T : FareySet.IdealTriangulation G π cusp (Fin n)) (i j : Fin n),
        T.adjacency i j ∈ Set.Icc (-2 : ℤ) 2) ∧
      (∃! Θ : ∀ T T' : FareySet.IdealTriangulation G π cusp (Fin n),
          T'.InnerFractionAlgebra ℂ q ≃ₐ[ℂ] T.InnerFractionAlgebra ℂ q,
        IsCoordinateChange q Θ) ∧
      (∀ Θ : ∀ T T' : FareySet.IdealTriangulation G π cusp (Fin n),
          T'.InnerFractionAlgebra ℂ q ≃ₐ[ℂ] T.InnerFractionAlgebra ℂ q,
        IsCoordinateChange q Θ → ∀ (T T' : FareySet.IdealTriangulation G π cusp (Fin n)) (c : C),
          Θ T T' (T'.cuspFraction q c) = T.cuspFraction q c ∧
            Θ T T' (T'.surfaceFraction q) = T.surfaceFraction q) ∧
      ∃ v : Fin k → C, (∀ c : C, ∃! j, c ∈ MulAction.orbit G (v j)) ∧
        ∀ T : FareySet.IdealTriangulation G π cusp (Fin n),
          (∀ (c : C) (X : T.InnerFractionAlgebra ℂ q),
            Commute (T.cuspFraction q c) X ∧ Commute (T.surfaceFraction q) X) ∧
          T.surfaceFraction q * T.surfaceFraction q =
            (List.ofFn fun j => T.cuspFraction q (v j)).prod) ∧
    (∀ ψ : Surface.diffeoGroup o (∅ : Set S), (ψ : S ≃ₜ S).IsHomotopicallyAperiodic ↔
      Surface.Mod.IsPseudoAnosov (QuotientGroup.mk ψ : Surface.Mod o ∅)) ∧
    (∀ ψ : S ≃ₘ⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ S, o.Preserves o ψ →
      (∃ Φ : orderNormalizer G C, IsSymmetryOver π cusp ψ.toHomeomorph Φ) ∧
        ∀ Φ : orderNormalizer G C, IsSymmetryOver π cusp ψ.toHomeomorph Φ →
          ∃! Ψ : quantumTeichmullerSpace G π cusp (Fin n) q ≃ₐ[ℂ]
            quantumTeichmullerSpace G π cusp (Fin n) q, IsMappingClassAction q Φ Ψ) ∧
    (∃ r, Hyperbolic.IsDeckHolonomy o φ.toHomeomorph T₀.isQuotientCoveringMap r) ∧
    ∀ r, Hyperbolic.IsDeckHolonomy o φ.toHomeomorph T₀.isQuotientCoveringMap r →
      ((∀ r', Hyperbolic.IsDeckHolonomy o φ.toHomeomorph T₀.isQuotientCoveringMap r' →
          ∃ A, r' = (MulAut.conj A).toMonoidHom.comp r) ∧
        Function.Injective r ∧ Hyperbolic.IsInFuchsianComponent T₀.isQuotientCoveringMap r ∧
        (∀ (c : C) (a : G), a • c = c → a ≠ 1 → ∀ M : SL(2, ℂ),
          (M : Matrix.ProjectiveSpecialLinearGroup (Fin 2) ℂ) = r a →
            (Matrix.SpecialLinearGroup.toGL M).IsParabolic) ∧
        (∀ Φ : orderNormalizer G C, IsSymmetryOver π cusp φ.toHomeomorph Φ → ∃ A, ∀ a a' : G,
          (∀ c : C, (Φ : Equiv.Perm C) (a • c) = a' • (Φ : Equiv.Perm C) c) →
            r a' = A * r a * A⁻¹) ∧
        ∀ T : FareySet.IdealTriangulation G π cusp (Fin n),
          ∃! x, ∃ z, T.IsShearBendCoordinates r z x) ∧
      (∃ (V : Type) (_ : AddCommGroup V) (_ : Module ℂ V)
        (ρ : CoreRepresentation G π cusp (Fin n) q V),
        (FiniteDimensional ℂ V ∧ ρ.IsIrreducible ∧ (∃ z, ρ.IsHyperbolicShadow N r z) ∧
          ρ.IsCusped) ∧ Module.finrank ℂ V = N ^ (3 * g + k - 3) ∧
        (∀ (W : Type) [AddCommGroup W] [Module ℂ W]
          (τ : CoreRepresentation G π cusp (Fin n) q W), FiniteDimensional ℂ W →
            τ.IsIrreducible → (∃ z, τ.IsHyperbolicShadow N r z) → τ.IsCusped →
              ρ.IsIsomorphic τ) ∧
        ∀ Φ : orderNormalizer G C, IsSymmetryOver π cusp φ.toHomeomorph Φ →
          ∃ L : V ≃ₗ[ℂ] V, ρ.IsIntertwiner Φ L) ∧
      ∀ (A : Matrix.ProjectiveSpecialLinearGroup (Fin 2) ℂ)
        (V V' : Type) [AddCommGroup V] [Module ℂ V] [AddCommGroup V'] [Module ℂ V']
        (ρ : CoreRepresentation G π cusp (Fin n) q V)
        (ρ' : CoreRepresentation G π cusp (Fin n) q V'),
        FiniteDimensional ℂ V → ρ.IsIrreducible → (∃ z, ρ.IsHyperbolicShadow N r z) →
          ρ.IsCusped → FiniteDimensional ℂ V' → ρ'.IsIrreducible →
          (∃ z, ρ'.IsHyperbolicShadow N ((MulAut.conj A).toMonoidHom.comp r) z) →
          ρ'.IsCusped →
        ∀ Φ Φ' : orderNormalizer G C, IsSymmetryOver π cusp φ.toHomeomorph Φ →
          IsSymmetryOver π cusp φ.toHomeomorph Φ' →
          ∀ (L : V ≃ₗ[ℂ] V) (L' : V' ≃ₗ[ℂ] V'), ρ.IsIntertwiner Φ L → ρ'.IsIntertwiner Φ' L' →
            ∃ (B : V ≃ₗ[ℂ] V') (c : ℂ), c ≠ 0 ∧
              (L' : V' →ₗ[ℂ] V') = c • B.conj (L : V →ₗ[ℂ] V) := by
  have : ConnectedSpace S := hS.isOfType.connectedSpace
  obtain ⟨⟨K, hK, hvol⟩, hr⟩ :=
    exists_isDeckHolonomy_of_hyperbolisation hyp hS hk hgk o T₀ φ hφ hap
  refine ⟨punctured_combinatorics hS T₀ q,
    fun ψ => punctured_isHomotopicallyAperiodic_iff_isPseudoAnosov hS hk hgk o ψ,
    fun ψ hψ => punctured_mappingClassAction o T₀ ho q ψ hψ, hr, fun r hr' =>
      ⟨⟨fun r' h => Hyperbolic.IsDeckHolonomy.exists_eq_conj hK.1 hvol hr' h,
        deckHolonomy_clauses hS hk o T₀ ho φ hφ r hr'⟩,
      cusped_representation_clauses hS hgk o T₀ ho φ hφ q hN hq r hr', ?_⟩⟩
  intro A V V' _ _ _ _ ρ ρ' hfd hρ hsh hc hfd' hρ' hsh' hc' Φ Φ' hΦ hΦ' L L' hL hL'
  exact intertwiner_unique hS o T₀ ho φ hφ q hN hq r hr' A V V' ρ ρ' hfd hρ hsh hc hfd' hρ' hsh'
    hc' Φ Φ' hΦ hΦ' L L' hL hL'

end QuantumTeichmuller
