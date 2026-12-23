/-
The intertwiner invariant of Bonahon and Liu, proved.
-/
import Canon.Manifold3.Hyperbolisation.Proofs
import Canon.QuantumTeichmuller.HyperbolicShadow.Proofs.FoliationPseudoAnosov
import Canon.QuantumTeichmuller.HyperbolicShadow.Proofs.InvariantOfHyperbolisation
import Canon.QuantumTeichmuller.HyperbolicShadow.Statements

/-!
# The intertwiner invariant: the proof

* `QuantumTeichmuller.intertwiner_invariant_proved`.
-/

open scoped Manifold ContDiff MatrixGroups
open FareySet FareySet.IdealTriangulation

namespace QuantumTeichmuller

-- with these imports `ℂ` has a second path to these instances, which the statement does not take
attribute [local instance 2000] NormedField.toNormedCommRing instIsDomain

variable {S Sbar : Type*} [TopologicalSpace S] [TopologicalSpace Sbar] [ChartedSpace ℂ S]
  [IsManifold 𝓘(ℝ, ℂ) ∞ S] {G C E : Type} [Group G] [CircularOrder C] [MulAction G C]
  [TopologicalSpace E] [MulAction G E] [SimplyConnectedSpace E] {π : E → S} {cusp : C → Filter E}

/-- The proof of `QuantumTeichmuller.intertwiner_invariant`.

Route: that of Bonahon and Liu, Section 8. Thurston's hyperbolisation is
`Manifold3.homeomorph_torusProduct_or_kleinBundle_or_carriesFiniteVolumeStructure_proved`, applied
to the mapping torus of the complement of discs in `exists_isDeckHolonomy_of_hyperbolisation`;
Mostow's rigidity is `Hyperbolic.IsDeckHolonomy.exists_eq_conj`; the Nielsen–Thurston classification
is `punctured_isHomotopicallyAperiodic_iff_isPseudoAnosov` and
`MixedLemmas.isHomotopicallyAperiodic_iff_exists_isPseudoAnosovMap`. The coordinate changes and the
central elements (Lemma 24) are `punctured_combinatorics`, the action on the polynomial core is
`punctured_mappingClassAction`, Lemma 37 is
`FareySet.IdealTriangulation.exists_cuspData_of_deckHolonomy`, Theorems 21 and 35 are
`FareySet.IdealTriangulation.exists_core_of_cuspMap` and
`FareySet.IdealTriangulation.exists_core_linearEquiv`, Lemma 36 is
`FareySet.IdealTriangulation.exists_symm_intertwiner` and Proposition 38 is `intertwiner_unique`.
Lemma 39 is, for the `P_j` (from [4]),
`FareySet.IdealTriangulation.IsPatternUnder.prod_squareRatio_zpow_eq_one` and, for `H`,
`FareySet.IdealTriangulation.prod_eq_one_of_cuspVector`.
Departures: the structure of finite volume comes from hyperbolisation of Haken manifolds bounded by
tori, not from the theorem on fibred manifolds alone; that `H` acts as the identity is proved by the
parity of the crossings in the links of the cusps, not along a path to a Fuchsian homomorphism; and
such a path, which the source has from the construction of the hyperbolic structure ([30]), is found
in the shear-bend coordinates (`FareySet.IdealTriangulation.exists_typePreserving_fuchsian`). -/
theorem intertwiner_invariant_proved {ι₀ : S → Sbar} {g k n : ℕ}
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
    (∀ ψ : Surface.diffeoGroup o (∅ : Set S),
      ((ψ : S ≃ₜ S).IsHomotopicallyAperiodic ↔
        Surface.Mod.IsPseudoAnosov (QuotientGroup.mk ψ : Surface.Mod o ∅)) ∧
      ((ψ : S ≃ₜ S).IsHomotopicallyAperiodic ↔
        ∃ θ : S ≃ₜ S, (ψ : S ≃ₜ S).IsotopicB θ ∧ Surface.IsPseudoAnosovMap ι₀ θ)) ∧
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
  obtain ⟨h1, h2, h3⟩ := intertwiner_invariant_of_hyperbolisation
    (fun M =>
      Manifold3.homeomorph_torusProduct_or_kleinBundle_or_carriesFiniteVolumeStructure_proved M)
    hS hk hgk hgk' o T₀ ho φ hφ hap q hN hq
  exact ⟨h1, fun ψ => ⟨h2 ψ,
    MixedLemmas.isHomotopicallyAperiodic_iff_exists_isPseudoAnosovMap hS hk hgk ψ⟩, h3⟩

end QuantumTeichmuller
