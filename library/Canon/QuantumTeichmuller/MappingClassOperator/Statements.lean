/-
Projective unitary representations of mapping class groups from quantum Teichmüller theory.
-/
import Canon.Analysis.UnitaryGroup.Schrodinger
import Canon.Cluster.ExchangeMatrix
import Canon.Published5.CuspFunctionStabilizer
import Canon.Published5.ModuliRepresentation
import Canon.QuantumTeichmuller.MappingClassOperator
import Canon.RepresentationTheory.ProjectiveUnitary
import Canon.Surface.MappingClassGroup
import Canon.Surface.Punctured
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.Logic.Relation

/-!
# Mapping class groups act projectively on quantum Teichmüller space

The surface `S` is a closed surface of genus `g` with `n` points removed, oriented by `o`; its
ideal triangulations are those of its Farey set `C`, whose cyclic order is counterclockwise for
`o`.  Every cusp in `C` lies over a puncture, a point of the closed surface outside `S`.
-/

noncomputable section

open scoped Manifold ContDiff Topology
open FareySet FareySet.IdealTriangulation Filter

universe v u

namespace QuantumTeichmuller

variable {S Sbar : Type u} [TopologicalSpace S] [TopologicalSpace Sbar] [ChartedSpace ℂ S]
  [IsManifold 𝓘(ℝ, ℂ) ∞ S]

/-- **Quantum Teichmüller theory gives projective unitary representations of mapping class
groups** (Fock–Goncharov, Theorem 1.2 for `G = SL₂`).  Let `n ≥ 1` punctures be removed from a
closed oriented surface of genus `g`, `2 g - 2 + n > 0`, let `ħ > 0` and let `lam` assign a real
number to each puncture, and so `χ` to each cusp, the number at the puncture below it.
Triangulations are non-degenerate ideal triangulations.

* The surface has a universal cover with a Farey set, counterclockwise for `o`, and on it a
  non-degenerate ideal triangulation; what follows holds for every Farey set of `S`
  counterclockwise for `o`, in particular for that one.
* There are `6 g - 6 + 3 n` edges, each can be flipped in one way, a flip keeping
  non-degeneracy mutates `σ`, any two triangulations are joined by such flips, mapping classes
  preserve non-degeneracy, and `σ` has rank `6 g - 6 + 2 n`, its kernel spanned by the vectors of
  the numbers of ends at the punctures.
* `Φ^ħ` has modulus one on the line, so `Φ^ħ(x e)` is unitary for every edge `e`.
* `V_{λ,T}` exists on `L²(ℝ^(3 g - 3 + n))` and is unique up to unitary equivalence; the monomial
  intertwiner of a flip and the transport of the generators by a mapping class that preserves
  `lam` exist and are unique up to a scalar of modulus one.
* The `V_{λ,T}` carry a ∗-representation of the quantum moduli space: there are dense Schwartz
  spaces, maximal domains for the modular double of the ring of functions, and the operators of
  flips and of mapping classes preserve them and intertwine the actions.
* The mapping classes that preserve `lam` form a subgroup, everything when `lam` is constant, and
  on every `V_{λ,T}` there is a projective unitary representation `ρ` of it such that every
  operator built for a mapping class from a chain of flips and choices of the intertwiners is
  `ρ` of the class times a scalar of modulus one, and such operators exist.

Catalogue: qt-thm-w-quantum-teichmuller-theory-gives-projective-unit
First proved or stated (we believe): Kashaev (1998), Quantization of Teichmüller spaces and the quantum dilogarithm; Chekhov, Fock (1999), Quantum Teichmüller space; Fock, Goncharov (2009), The quantum dilogarithm and representations of quantum cluster varieties [proof of the intertwiner relations].
See more: fock-goncharov-quantum-dilogarithm p.9
Convention: Theorem 1.2, whose first half is the ∗-representation of the moduli space; mapping classes are those of orientation-preserving diffeomorphisms, as of homeomorphisms, acting by lifts; the exchange matrix `σ` counts the corners where the second edge follows counterclockwise minus clockwise. -/
theorem mappingClassGroup_projective_unitary_representation {j : S → Sbar} {g n : ℕ}
    (hS : Surface.IsPuncturedSurface j g n) (hn : 1 ≤ n) (hgn : 2 < 2 * g + n)
    (o : Manifold.Orientation 𝓘(ℝ, ℂ) S) {ħ : ℝ} (hħ : 0 < ħ)
    (lam : {P : Sbar // P ∉ Set.range j} → ℝ) :
    (∃ (G C : Type) (_ : Group G) (_ : CircularOrder C) (_ : MulAction G C) (E : Type)
      (_ : TopologicalSpace E) (_ : MulAction G E) (_ : SimplyConnectedSpace E) (π : E → S)
      (cusp : C → Filter E) (ι : Type) (_ : Fintype ι)
      (T : FareySet.IdealTriangulation G π cusp ι),
      T.IsNondegenerate ∧ InducesOrientation o π cusp) ∧
    (∀ x : ℝ, ‖Complex.fockGoncharovPhiLine ħ x‖ = 1) ∧
    ((∀ P Q, lam P = lam Q) → Published5.cuspFunctionStabilizer hS o lam = ⊤) ∧
    ∀ {G : Type*} {C : Type*} [Group G] [CircularOrder C] [MulAction G C] {E : Type*}
      [TopologicalSpace E] [MulAction G E] [SimplyConnectedSpace E] {π : E → S}
      {cusp : C → Filter E} {ι : Type*} [Fintype ι] [DecidableEq ι] {χ : C → ℝ},
      InducesOrientation o π cusp → (∀ c (P : {P : Sbar // P ∉ Set.range j}),
        Tendsto (fun e => j (π e)) (cusp c) (𝓝 P.1) → χ c = lam P) →
      (∀ T : FareySet.IdealTriangulation G π cusp ι, T.IsNondegenerate →
        Fintype.card ι = 6 * g + 3 * n - 6 ∧ (∀ k, ∃! T', T.IsFlip T' k) ∧
          (∀ T' k, T.IsFlip T' k → T'.IsNondegenerate →
            Matrix.of T'.adjacency = Cluster.matrixMutation id (Matrix.of T.adjacency) k) ∧
          (∀ U : FareySet.IdealTriangulation G π cusp ι,
            U.IsNondegenerate → ∃ σ : Equiv.Perm ι,
              Relation.ReflTransGen (fun A B => (∃ k, A.IsFlip B k) ∧ B.IsNondegenerate) T
                (U.reindex σ)) ∧
          (∀ Φ : orderNormalizer G C, (T.map Φ).IsNondegenerate) ∧
          ((Matrix.of T.adjacency).map fun a : ℤ => (a : ℝ)).rank = 6 * g + 2 * n - 6 ∧
          LinearMap.ker ((Matrix.of T.adjacency).map fun a : ℤ => (a : ℝ)).toLin' =
            Submodule.span ℝ (Set.range fun c : C => fun e => (T.cuspEndCount c e : ℝ))) ∧
      (∀ T : FareySet.IdealTriangulation G π cusp ι, T.IsNondegenerate →
        ∃ W₀ : (ι → ℝ) →
            Schrodinger.L2 (Fin (3 * g + n - 3)) →L[ℂ] Schrodinger.L2 (Fin (3 * g + n - 3)),
          T.IsHeisenbergRepresentation ħ χ W₀ ∧
            ∀ (H : Type v) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
              (W : (ι → ℝ) → H →L[ℂ] H),
              T.IsHeisenbergRepresentation ħ χ W →
                ∃ U : H ≃ₗᵢ[ℂ] Schrodinger.L2 (Fin (3 * g + n - 3)),
                  ∀ u x, U (W u x) = W₀ u (U x)) ∧
      ∀ (V : NondegenerateTriangulation G π cusp ι → Type v)
        [∀ T, NormedAddCommGroup (V T)] [∀ T, InnerProductSpace ℂ (V T)] [∀ T, CompleteSpace (V T)]
        (W : ∀ T, (ι → ℝ) → V T →L[ℂ] V T)
        (hW : ∀ T : NondegenerateTriangulation G π cusp ι,
          T.1.IsHeisenbergRepresentation ħ χ (W T)),
        (∀ T k, ∃ hU : UnitaryGroup fun t : ℝ => W T (t • Pi.single k 1),
          hU.functionalCalculus (Complex.fockGoncharovPhiLine ħ) ∈ unitary (V T →L[ℂ] V T)) ∧
        (∀ T T' k, T.1.IsFlip T'.1 k → ∃ K : V T' ≃ₗᵢ[ℂ] V T,
          T.1.IsMonomialIntertwiner k (W T) (W T') K ∧
            ∀ K₂ : V T' ≃ₗᵢ[ℂ] V T, T.1.IsMonomialIntertwiner k (W T) (W T') K₂ →
              ∃ z : Circle, ∀ x, K₂ x = (z : ℂ) • K x) ∧
        (∀ T T' (σ : Equiv.Perm ι) (Φ : orderNormalizer G C),
          (∀ c, χ ((Φ : Equiv.Perm C) c) = χ c) → T'.1 = (T.1.map Φ).reindex σ →
            ∃ J : V T ≃ₗᵢ[ℂ] V T',
              (∀ i (t : ℝ) x,
                J (W T (t • Pi.single (σ i) 1) x) = W T' (t • Pi.single i 1) (J x)) ∧
              ∀ J₂ : V T ≃ₗᵢ[ℂ] V T', (∀ i (t : ℝ) x,
                J₂ (W T (t • Pi.single (σ i) 1) x) = W T' (t • Pi.single i 1) (J₂ x)) →
                  ∃ z : Circle, ∀ x, J₂ x = (z : ℂ) • J x) ∧
        Nonempty (Published5.ModuliRepresentation hW) ∧
        ∀ T, ∃ ρ : Published5.cuspFunctionStabilizer hS o lam → unitary (V T →L[ℂ] V T),
          Representation.IsProjectiveUnitary ρ ∧
            ∀ (x : Published5.cuspFunctionStabilizer hS o lam)
              (ψ : Surface.diffeoGroup o (∅ : Set S)),
              (QuotientGroup.mk ψ : Surface.Mod o ∅) = x →
                (∃ u, IsMappingClassIntertwiner hW T (ψ : S ≃ₜ S) u) ∧
                  ∀ u, IsMappingClassIntertwiner hW T (ψ : S ≃ₜ S) u →
                    ∃ z : Circle, (ρ x : V T →L[ℂ] V T) = (z : ℂ) • u :=
  sorry

end QuantumTeichmuller
