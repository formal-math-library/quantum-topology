/-
The theorems of Larsen and Wang on the SO(3) quantum representations and invariants.
-/
import Canon.LinearAlgebra.ProjectiveUnitaryGroup
import Canon.WRT.QuantumRepresentation.MappingCylinder
import Canon.WRT.SkeinHermitianForm
import Canon.WRT.SO3Representation
import Canon.WRT.Pair
import Canon.Surface.ClosedOriented
import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots
import Mathlib.LinearAlgebra.Matrix.ToLin

/-!
# Density of the SO(3) quantum representations

The statements of Larsen and Wang for the theory of Blanchet, Habegger, Masbaum and Vogel at a
prime index `r ≥ 5`: the projective representations of the mapping class groups are irreducible,
their images are dense in the projective unitary groups when the Hermitian form is positive
definite, and the absolute values of the invariants of 3-manifolds are then dense in `[0, ∞)`.
-/

open scoped Manifold ContDiff

noncomputable section

namespace WRT

/-- **Irreducibility of the SO(3) quantum representations at prime level.**  Let `r ≥ 5` be
prime, `g ≥ 2`, and let `A²` be a primitive `r`-th root of unity.  On the space of the theory `V_r`
at `A` of a closed oriented surface of genus `g`, which is finite-dimensional, the quantum
representation exists and is unique, and the only subspaces that all its values map onto themselves
are zero and the whole space.

Catalogue: qt-thm-w-irreducibility-of-so-3-quantum-representations-o
First proved or stated (we believe): Roberts (2001), Irreducibility of some quantum representations of mapping class groups [SU(2) case at prime r]; Freedman, Larsen, Wang (2002), The two-eigenvalue problem and density of Jones representation of braid groups [SO(3) case, r=5]; Larsen, Wang (2004), Density of the SO(3) TQFT representation of mapping class groups [SO(3) case, r≥7].
See more: larsen-wang-density-so-3 p.5
Convention: V_r at A is read on every Heegaard splitting along the surface, and one exists; W is mapped onto itself by ρ(f) when every automorphism in that class does so; diffeomorphisms stand for homeomorphisms. -/
theorem irreducible_so3QuantumRepresentation {r : ℕ} (hr : r.Prime) (h5 : 5 ≤ r) {g : ℕ}
    (hg : 2 ≤ g) {A : ℂˣ} (hA : IsPrimitiveRoot (A ^ 2) r)
    {S : Type} [TopologicalSpace S] [T2Space S] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S]
    [IsManifold (𝓡 2) ∞ S] (Sg : Surface.ClosedOriented S g) :
    Nonempty (HeegaardSplitting Sg.orientation g) ∧
    ∀ s : HeegaardSplitting Sg.orientation g,
      Module.Finite ℂ (BHMVSpace s ℂ A) ∧
      (∃! ρ, IsSO3Representation s r A ρ) ∧
      ∀ ρ, IsSO3Representation s r A ρ → ∀ W : Submodule ℂ (BHMVSpace s ℂ A),
        (∀ φ (T : BHMVSpace s ℂ A ≃ₗ[ℂ] BHMVSpace s ℂ A), QuotientGroup.mk T = ρ φ →
          W.map T.toLinearMap = W) →
          W = ⊥ ∨ W = ⊤ :=
  sorry

/-- **Density of the SO(3) quantum representations.**  Let `r ≥ 5` be prime and `g ≥ 2`.  Some
primitive `2r`-th root of unity `A` makes the Hermitian form on the spaces of the closed oriented
surfaces of genus `g` positive definite.  At every such `A`, in coordinates given by an
orthonormal basis of the space, the quantum representation `ρ` is a homomorphism `ρU` into the
projective unitary group: a unitary map lies in the class `ρ φ` exactly when its class is `ρU φ`;
and the image of `ρU` is dense.

Catalogue: qt-thm-w-larsenwang-density-of-so-3-quantum-representatio
First proved or stated (we believe): Freedman, Larsen, Wang (2002), The two-eigenvalue problem and density of Jones representation of braid groups (case r=5); Larsen, Wang (2005), Density of the SO(3) TQFT representation of mapping class groups (case r≥7).
See more: larsen-wang-density-so-3 p.3
Convention: PU(V) is PU(n), read through every orthonormal basis of V; V is read on every Heegaard splitting along the surface, and one exists. -/
theorem denseRange_so3QuantumRepresentation {r : ℕ} (hr : r.Prime) (h5 : 5 ≤ r) {g : ℕ}
    (hg : 2 ≤ g) :
    (∃ A : ℂˣ, IsPrimitiveRoot A (2 * r) ∧
      ∀ (S : Type) [TopologicalSpace S] [T2Space S] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S]
        [IsManifold (𝓡 2) ∞ S] (Sg : Surface.ClosedOriented S g)
        (s : HeegaardSplitting Sg.orientation g),
        ∃ B, IsBHMVHermitianForm s r A B ∧ ∀ v, v ≠ 0 → 0 < (B v v).re) ∧
    ∀ (A : ℂˣ), IsPrimitiveRoot A (2 * r) →
      ∀ (S : Type) [TopologicalSpace S] [T2Space S] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S]
        [IsManifold (𝓡 2) ∞ S] (Sg : Surface.ClosedOriented S g),
        Nonempty (HeegaardSplitting Sg.orientation g) ∧
        ∀ (s : HeegaardSplitting Sg.orientation g) B, IsBHMVHermitianForm s r A B →
          (∀ v, v ≠ 0 → 0 < (B v v).re) →
          Module.Finite ℂ (BHMVSpace s ℂ A) ∧
          (∃! ρ, FurtherNotions.IsBHMVRepresentation s r A ρ) ∧
          ∀ ρ, FurtherNotions.IsBHMVRepresentation s r A ρ →
          ∀ (n : ℕ) (b : Module.Basis (Fin n) ℂ (BHMVSpace s ℂ A)),
            (∀ i j, B (b i) (b j) = if i = j then 1 else 0) →
            ∃ ρU : Surface.Mod Sg.orientation (∅ : Set S) →*
                Matrix.ProjectiveUnitaryGroup (Fin n),
              (∀ φ (U : Matrix.unitaryGroup (Fin n) ℂ),
                (∃ T : BHMVSpace s ℂ A ≃ₗ[ℂ] BHMVSpace s ℂ A, QuotientGroup.mk T = ρ φ ∧
                    LinearMap.toMatrix b b T.toLinearMap = U) ↔
                  (QuotientGroup.mk U : Matrix.ProjectiveUnitaryGroup (Fin n)) = ρU φ) ∧
              DenseRange ρU :=
  sorry

/-- **Density of the absolute values of the SO(3) invariants.**  Let `r ≥ 5` be prime and `A` a
primitive `2r`-th root of unity, so that `ζ = A²` is a primitive `r`-th root, at which the
Hermitian form is positive definite on every closed oriented surface.  Every closed connected
oriented 3-manifold has a value of the invariant, all its values have the same absolute value,
and for every positive factor `c` the numbers `c |Z_r(M)|` are dense in `[0, ∞)`.

Catalogue: qt-thm-w-density-of-absolute-values-of-so-3-wrt-invariant
First proved or stated (we believe): Larsen, Wang (2005), Density of the SO(3) TQFT representation of mapping class groups.
See more: larsen-wang-density-so-3 p.16
Convention: ζ = A² for the one A of order 2r; Z_r(M) is `IsPairValue r A` with the empty link, whose powers of κ stand for the framing anomaly and have absolute value 1. -/
theorem closure_norm_so3Invariant {r : ℕ} (hr : r.Prime) (h5 : 5 ≤ r) {A : ℂˣ}
    (hA : IsPrimitiveRoot A (2 * r))
    (hpos : ∀ (g : ℕ) (S : Type) [TopologicalSpace S] [T2Space S]
      [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S] [IsManifold (𝓡 2) ∞ S]
      (Sg : Surface.ClosedOriented S g) (s : HeegaardSplitting Sg.orientation g),
      ∃ B, IsBHMVHermitianForm s r A B ∧ ∀ v, v ≠ 0 → 0 < (B v v).re) :
    (∀ (M : Type) [TopologicalSpace M] [T2Space M] [CompactSpace M] [ConnectedSpace M]
      [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
      (oM : Manifold.Orientation (𝓡 3) M),
      (∃ z, IsPairValue r A M oM ∅ z) ∧
        ∀ z z', IsPairValue r A M oM ∅ z → IsPairValue r A M oM ∅ z' → ‖z‖ = ‖z'‖) ∧
    ∀ c : ℝ, 0 < c →
      closure {x : ℝ | ∃ (M : Type) (_ : TopologicalSpace M) (_ : T2Space M) (_ : CompactSpace M)
        (_ : ConnectedSpace M) (_ : ChartedSpace (EuclideanSpace ℝ (Fin 3)) M)
        (_ : IsManifold (𝓡 3) ∞ M) (oM : Manifold.Orientation (𝓡 3) M) (z : ℂ),
          IsPairValue r A M oM ∅ z ∧ x = c * ‖z‖} = Set.Ici 0 :=
  sorry

end WRT
