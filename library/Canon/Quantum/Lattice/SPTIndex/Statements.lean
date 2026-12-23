/-
Statements: the index of symmetric split states on spin chains.
-/
import Canon.Analysis.VonNeumannAlgebra.Factor
import Canon.Quantum.Lattice.ProjectiveIndex
import Canon.Quantum.Lattice.SymmetricEquivalence

/-!
# The index of symmetric split states on spin chains

Existence of the index, its invariance under symmetric automorphic equivalence and its
completeness for quasi-equivalence up to asymptotically inner symmetric automorphisms of the two
half chains.
-/

open groupCohomology

universe u

namespace Quantum.Lattice.IsQuasiLocalAlgebra

variable {G : Type} [Group G] [Finite G] {n : ℕ} {A : Type u} [CStarAlgebra A]
  {ι : ∀ X : Finset ℤ, VolumeOp (fun _ => n) X →⋆ₐ[ℂ] A}

/-- On a chain with a symmetry, the half-chain algebra of a pure invariant split state generates a
type I factor, the symmetry is implemented there by canonical unitaries, through any isomorphism
with all bounded operators by projective unitaries unique up to phases, and the class of their
cocycle does not depend on any choice.

Catalogue: qt-thm-w-ogata-s-h-2-g-u-1-index-of-split-g-invariant-pur
First proved or stated (we believe): Matsui (2001), The split property and the symmetry breaking of the quantum spin chain [projective representation]; Ogata (2018), A ℤ₂-index of symmetry protected topological phases with time reversal symmetry for quantum spin chains [cohomology index, form used here]. -/
theorem exists_index_of_isSplit (hn : 1 ≤ n) (hι : IsQuasiLocalAlgebra (fun _ => n) ι)
    (U : G →* Matrix.unitaryGroup (Fin n) ℂ) :
    (∃! β, hι.IsOnSiteAction U Set.univ β) ∧
    ∀ β, hι.IsOnSiteAction U Set.univ β →
    (∀ g, β g '' (hι.regionAlgebra (Set.Ici 0) : Set A) = hι.regionAlgebra (Set.Ici 0)) ∧
    ∀ ω : A →ₗ[ℂ] ℂ, CStarAlgebra.IsPureState ω → (∀ g a, ω (β g a) = ω a) →
      hι.IsSplit (Set.Ici 0) ω →
    (∀ (H : Type u) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
      (π : hι.regionAlgebra (Set.Ici 0) →⋆ₐ[ℂ] (H →L[ℂ] H)) (Ω : H),
      π.IsGNSTriple (hι.restrictRegion (Set.Ici 0) ω) Ω →
      π.generatedVonNeumannAlgebra.IsTypeI ∧
      (∀ g, ∃! V : unitary (H →L[ℂ] H), ∀ a b : hι.regionAlgebra (Set.Ici 0),
        (b : A) = β g a → (V : H →L[ℂ] H) (π a Ω) = π b Ω) ∧
      ∀ V : G → unitary (H →L[ℂ] H),
        (∀ (g : G) (a b : hι.regionAlgebra (Set.Ici 0)),
          (b : A) = β g a → (V g : H →L[ℂ] H) (π a Ω) = π b Ω) →
        (∀ g, (fun x => (V g : H →L[ℂ] H) * x * star (V g : H →L[ℂ] H)) ''
          (π.generatedVonNeumannAlgebra : Set (H →L[ℂ] H)) = π.generatedVonNeumannAlgebra) ∧
        ∀ (K : Type u) [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
          (e : π.generatedVonNeumannAlgebra.toStarSubalgebra ≃⋆ₐ[ℂ] (K →L[ℂ] K)),
          (∀ g, ∃ v : unitary (K →L[ℂ] K), ∀ x y : π.generatedVonNeumannAlgebra.toStarSubalgebra,
            (y : H →L[ℂ] H) = (V g : H →L[ℂ] H) * x * star (V g : H →L[ℂ] H) →
              e y = v * e x * star (v : K →L[ℂ] K)) ∧
          (∀ (g : G) (v v' : unitary (K →L[ℂ] K)),
            (∀ x y : π.generatedVonNeumannAlgebra.toStarSubalgebra,
              (y : H →L[ℂ] H) = (V g : H →L[ℂ] H) * x * star (V g : H →L[ℂ] H) →
                e y = v * e x * star (v : K →L[ℂ] K) ∧
                  e y = v' * e x * star (v' : K →L[ℂ] K)) →
            ∃ z : Circle, (v' : K →L[ℂ] K) = (z : ℂ) • (v : K →L[ℂ] K)) ∧
          ∀ v : G → unitary (K →L[ℂ] K),
            (∀ g, ∀ x y : π.generatedVonNeumannAlgebra.toStarSubalgebra,
              (y : H →L[ℂ] H) = (V g : H →L[ℂ] H) * x * star (V g : H →L[ℂ] H) →
                e y = v g * e x * star (v g : K →L[ℂ] K)) →
            ∃ c : G → G → Circle,
              (∀ g h, (v g : K →L[ℂ] K) * v h = (c g h : ℂ) • (v (g * h) : K →L[ℂ] K)) ∧
              ∀ g h k, c g h * c (g * h) k = c h k * c g (h * k)) ∧
    ∃! κ : H2 (Rep.trivial ℤ G (Additive Circle)),
      ∀ (H : Type u) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
        (π : hι.regionAlgebra (Set.Ici 0) →⋆ₐ[ℂ] (H →L[ℂ] H)) (Ω : H),
        π.IsGNSTriple (hι.restrictRegion (Set.Ici 0) ω) Ω →
      ∀ (V : G → unitary (H →L[ℂ] H)),
        (∀ (g : G) (a b : hι.regionAlgebra (Set.Ici 0)),
          (b : A) = β g a → (V g : H →L[ℂ] H) (π a Ω) = π b Ω) →
      ∀ (K : Type u) [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
        (e : π.generatedVonNeumannAlgebra.toStarSubalgebra ≃⋆ₐ[ℂ] (K →L[ℂ] K))
        (v : G → unitary (K →L[ℂ] K)),
        (∀ g, ∀ x y : π.generatedVonNeumannAlgebra.toStarSubalgebra,
          (y : H →L[ℂ] H) = (V g : H →L[ℂ] H) * x * star (V g : H →L[ℂ] H) →
            e y = v g * e x * star (v g : K →L[ℂ] K)) →
        Representation.HasProjectiveClass v κ :=
  sorry

/-- On every irreducible representation of the half chain quasi-equivalent to a GNS representation
of the restricted state the symmetry has implementing unitaries, unique up to phases, whose cocycle
has the class of the index; the index exists and is unique, and two pure invariant split states related by the time-one flow of a symmetric path of interactions
have the same index. Such a path has exactly one time-one flow.

Catalogue: qt-thm-w-invariance-of-ogata-s-h-2-g-u-1-index-for-split
First proved or stated (we believe): Ogata (2018), A ℤ₂-index of symmetry protected topological phases with time reversal symmetry for quantum spin chains [also treats on-site groups]. -/
theorem isSymmetryIndex_eq_of_areSymmetricallyEquivalent (hn : 2 ≤ n)
    (hι : IsQuasiLocalAlgebra (fun _ => n) ι) (U : G →* Matrix.unitaryGroup (Fin n) ℂ) :
    (∃! β, hι.IsOnSiteAction U Set.univ β) ∧
    ∀ β, hι.IsOnSiteAction U Set.univ β →
    (∀ Φ, IsSymmetricChainPath hι β Φ → ∃! α, hι.IsTimeOneFlow Φ α) ∧
    (∀ ω : A →ₗ[ℂ] ℂ, CStarAlgebra.IsPureState ω → (∀ g a, ω (β g a) = ω a) →
      hι.IsSplit (Set.Ici 0) ω →
      (∃! κ, hι.IsSymmetryIndex (Set.Ici 0) β ω κ) ∧
      ∀ (H : Type u) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
        (π : hι.regionAlgebra (Set.Ici 0) →⋆ₐ[ℂ] (H →L[ℂ] H)) (Ω : H)
        (K : Type u) [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
        (ρ : hι.regionAlgebra (Set.Ici 0) →⋆ₐ[ℂ] (K →L[ℂ] K)),
        π.IsGNSTriple (hι.restrictRegion (Set.Ici 0) ω) Ω → ρ.IsIrreducibleRep →
        ρ.IsQuasiEquivalent π →
        (∃ w, hι.Implements (Set.Ici 0) β ρ w) ∧
        (∀ w w', hι.Implements (Set.Ici 0) β ρ w → hι.Implements (Set.Ici 0) β ρ w' →
          ∀ g, ∃ z : Circle, (w' g : K →L[ℂ] K) = (z : ℂ) • (w g : K →L[ℂ] K)) ∧
        ∀ w, hι.Implements (Set.Ici 0) β ρ w →
          ∃ κ, Representation.HasProjectiveClass w κ ∧ hι.IsSymmetryIndex (Set.Ici 0) β ω κ) ∧
    ∀ ω₀ ω₁ : A →ₗ[ℂ] ℂ, CStarAlgebra.IsPureState ω₀ → CStarAlgebra.IsPureState ω₁ →
      (∀ g a, ω₀ (β g a) = ω₀ a) → (∀ g a, ω₁ (β g a) = ω₁ a) →
      hι.IsSplit (Set.Ici 0) ω₀ → hι.IsSplit (Set.Ici 0) ω₁ →
      hι.AreSymmetricallyEquivalent β ω₀ ω₁ →
      ∀ κ₀ κ₁, hι.IsSymmetryIndex (Set.Ici 0) β ω₀ κ₀ →
        hι.IsSymmetryIndex (Set.Ici 0) β ω₁ κ₁ → κ₀ = κ₁ :=
  sorry

/-- For a representation that is scalar only at the identity, two pure invariant split states have
the same index exactly when one is quasi-equivalent to the other composed with a product of
asymptotically inner symmetric automorphisms of the two half chains.  On every irreducible
representation quasi-equivalent to the restricted state the symmetry has implementers, unique up
to phases, which are a projective representation of the class of the index.

Catalogue: qt-thm-w-ogata-s-h-2-index-is-a-complete-invariant-of-sym
Convention: no `U g` with `g ≠ 1` is scalar, the source's standing assumption, without which the equivalence is false; it is stronger than faithfulness.
First proved or stated (we believe): Ogata (2019), A classification of pure states on quantum spin chains satisfying the split property with on-site finite group symmetries. -/
theorem isSymmetryIndex_eq_iff_quasiEquivalent (hn : 1 ≤ n)
    (hι : IsQuasiLocalAlgebra (fun _ => n) ι) (U : G →* Matrix.unitaryGroup (Fin n) ℂ)
    (hU : ∀ g : G, g ≠ 1 → ∀ z : ℂ,
      (U g : Matrix (Fin n) (Fin n) ℂ) ≠ z • (1 : Matrix (Fin n) (Fin n) ℂ)) :
    (∃! β, hι.IsOnSiteAction U Set.univ β) ∧
    ∀ β, hι.IsOnSiteAction U Set.univ β →
    (∀ ω : A →ₗ[ℂ] ℂ, CStarAlgebra.IsPureState ω → (∀ g a, ω (β g a) = ω a) →
      hι.IsSplit (Set.Ici 0) ω →
      (∃! κ, hι.IsSymmetryIndex (Set.Ici 0) β ω κ) ∧
      ∀ (H : Type u) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
        (π : hι.regionAlgebra (Set.Ici 0) →⋆ₐ[ℂ] (H →L[ℂ] H)) (Ω : H)
        (K : Type u) [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
        (ρ : hι.regionAlgebra (Set.Ici 0) →⋆ₐ[ℂ] (K →L[ℂ] K)),
        π.IsGNSTriple (hι.restrictRegion (Set.Ici 0) ω) Ω → ρ.IsIrreducibleRep →
        ρ.IsQuasiEquivalent π →
        (∃ w, hι.Implements (Set.Ici 0) β ρ w) ∧
        (∀ w w', hι.Implements (Set.Ici 0) β ρ w → hι.Implements (Set.Ici 0) β ρ w' →
          ∀ g, ∃ z : Circle, (w' g : K →L[ℂ] K) = (z : ℂ) • (w g : K →L[ℂ] K)) ∧
        ∀ w, hι.Implements (Set.Ici 0) β ρ w →
          ∃ κ, Representation.HasProjectiveClass w κ ∧ hι.IsSymmetryIndex (Set.Ici 0) β ω κ) ∧
    ∀ ω₀ ω₁ : A →ₗ[ℂ] ℂ, CStarAlgebra.IsPureState ω₀ → CStarAlgebra.IsPureState ω₁ →
      (∀ g a, ω₀ (β g a) = ω₀ a) → (∀ g a, ω₁ (β g a) = ω₁ a) →
      hι.IsSplit (Set.Ici 0) ω₀ → hι.IsSplit (Set.Ici 0) ω₁ →
      ((∃ κ, hι.IsSymmetryIndex (Set.Ici 0) β ω₀ κ ∧ hι.IsSymmetryIndex (Set.Ici 0) β ω₁ κ) ↔
        ∃ (ΞL : hι.regionAlgebra (Set.Iio 0) ≃⋆ₐ[ℂ] hι.regionAlgebra (Set.Iio 0))
          (ΞR : hι.regionAlgebra (Set.Ici 0) ≃⋆ₐ[ℂ] hι.regionAlgebra (Set.Ici 0))
          (Ξ : A ≃⋆ₐ[ℂ] A),
          hι.IsAsymptoticallyInnerFixed (Set.Iio 0) β ΞL ∧
          hι.IsAsymptoticallyInnerFixed (Set.Ici 0) β ΞR ∧
          (∀ a : hι.regionAlgebra (Set.Iio 0), Ξ a = (ΞL a : A)) ∧
          (∀ a : hι.regionAlgebra (Set.Ici 0), Ξ a = (ΞR a : A)) ∧
          LinearMap.AreQuasiEquivalent ω₁ (ω₀.comp Ξ.toAlgEquiv.toLinearMap)) :=
  sorry

end Quantum.Lattice.IsQuasiLocalAlgebra
