/-
Statements: the third cohomology index of symmetry protected phases on the square lattice.
-/
import Canon.Analysis.CStarAlgebra.Representation
import Canon.Quantum.Lattice.PlanarPath
import Mathlib.Analysis.Complex.Circle
import Mathlib.RepresentationTheory.Homological.GroupCohomology.Basic

/-!
# The index of two-dimensional symmetry protected topological phases

The class in `H³(G, U(1))` of a symmetric short-range entangled interaction on `ℤ²`, built from
the restriction of the symmetry to the upper half plane, and its invariance along symmetric
paths.
-/

open groupCohomology

universe u

namespace Quantum.Lattice.IsQuasiLocalAlgebra

variable {G : Type} [Group G] [Finite G] {n : ℕ} {A : Type u} [CStarAlgebra A]
  {ι : ∀ X : Finset (Fin 2 → ℤ), VolumeOp (fun _ => n) X →⋆ₐ[ℂ] A}

/-- Symmetric short-range entangled interactions on the square lattice have an index in
`H³(G, U(1))`.  In a GNS representation of the ground state, which is irreducible, the symmetry
of the upper half plane is a unitary times automorphisms of the two halves of any cone around the
first axis; the defects of the right halves are implemented by unitaries, and these satisfy the
associativity equation up to a unique 3-cocycle, whose class depends on no choice and is constant
along symmetric paths.

Catalogue: qt-thm-w-ogata-s-h-3-g-u-1-invariant-of-two-dimensional-s
Convention: the group is a finite group in the lowest universe, `U(1)` is written additively in cohomology and carries the trivial action; the index is one function of the interaction, whatever the trivial interaction its path starts at.
First proved or stated (we believe): Ogata (2021), A H³(G,𝕋)-valued index of symmetry protected topological phases with on-site finite group symmetry for two-dimensional quantum spin systems. -/
theorem exists_planarIndex (hn : 1 ≤ n) (hι : IsQuasiLocalAlgebra (fun _ => n) ι)
    (U : G →* Matrix.unitaryGroup (Fin n) ℂ) :
    (∀ Γ, ∃! β, hι.IsOnSiteAction U Γ β) ∧
    ∀ β βU, hι.IsOnSiteAction U Set.univ β → hι.IsOnSiteAction U {p | 0 ≤ p 1} βU →
    ∃ index : (∀ X : Finset (Fin 2 → ℤ), VolumeOp (fun _ => n) X) →
        groupCohomology (Rep.trivial ℤ G (Additive Circle)) 3,
      (∀ Φ, hι.IsShortRangeEntangled Φ → (∀ g X, β g (ι X (Φ X)) = ι X (Φ X)) →
        ∀ ω, IsGroundState ι Φ ω →
        ∀ (H : Type u) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
          (π : A →⋆ₐ[ℂ] (H →L[ℂ] H)) (Ω : H), π.IsGNSTriple ω Ω →
        π.IsIrreducibleRep ∧
        ∀ θ ∈ Set.Ioo 0 (Real.pi / 2),
          (∀ g, ∃ (ηL ηR : A ≃⋆ₐ[ℂ] A) (W : unitary (H →L[ℂ] H)),
            hι.IsAutOn (planarCone θ ∩ {p | p 0 < 0}) ηL ∧
            hι.IsAutOn (planarCone θ ∩ {p | 0 ≤ p 0}) ηR ∧
            ∀ a, π (βU g a) = (W : H →L[ℂ] H) * π (ηL (ηR a)) * star (W : H →L[ℂ] H)) ∧
          ∀ (ηL ηR : G → A ≃⋆ₐ[ℂ] A) (W : G → unitary (H →L[ℂ] H)),
            (∀ g, hι.IsAutOn (planarCone θ ∩ {p | p 0 < 0}) (ηL g) ∧
              hι.IsAutOn (planarCone θ ∩ {p | 0 ≤ p 0}) (ηR g) ∧
              ∀ a, π (βU g a) = (W g : H →L[ℂ] H) * π (ηL g (ηR g a)) * star (W g : H →L[ℂ] H)) →
            (∀ g h, hι.IsAutOn (planarCone θ ∩ {p | 0 ≤ p 0}) ((ηR (g * h)).symm.trans
              ((βU h).trans ((ηR g).trans ((βU h).symm.trans (ηR h)))))) ∧
            (∀ g h, ∃ u : unitary (H →L[ℂ] H), ∀ a,
              π (ηR h ((βU h).symm (ηR g (βU h ((ηR (g * h)).symm a))))) =
                (u : H →L[ℂ] H) * π a * star (u : H →L[ℂ] H)) ∧
            ∀ u : G → G → unitary (H →L[ℂ] H),
              (∀ g h a, π (ηR h ((βU h).symm (ηR g (βU h ((ηR (g * h)).symm a))))) =
                (u g h : H →L[ℂ] H) * π a * star (u g h : H →L[ℂ] H)) →
              (∃! c : G → G → G → Circle, ∀ g h k,
                star (W k : H →L[ℂ] H) * u g h * W k * u (g * h) k =
                  (c g h k : ℂ) • ((u h k : H →L[ℂ] H) * u g (h * k))) ∧
              ∀ c : G → G → G → Circle,
                (∀ g h k, star (W k : H →L[ℂ] H) * u g h * W k * u (g * h) k =
                  (c g h k : ℂ) • ((u h k : H →L[ℂ] H) * u g (h * k))) →
                ∃ hc, groupCohomology.π (Rep.trivial ℤ G (Additive Circle)) 3
                  (cocyclesMk (fun x : Fin 3 → G => Additive.ofMul (c (x 0) (x 1) (x 2))) hc) =
                    index Φ) ∧
      ∀ Φ₁ Φ₂ Ψ, hι.IsShortRangeEntangled Φ₁ → hι.IsShortRangeEntangled Φ₂ →
        (∀ g X, β g (ι X (Φ₁ X)) = ι X (Φ₁ X)) → (∀ g X, β g (ι X (Φ₂ X)) = ι X (Φ₂ X)) →
        hι.IsGappedPath Ψ → (∀ X, Ψ 0 X = Φ₁ X) → (∀ X, Ψ 1 X = Φ₂ X) →
        (∀ g, ∀ s ∈ Set.Icc (0 : ℝ) 1, ∀ X, β g (ι X (Ψ s X)) = ι X (Ψ s X)) →
        index Φ₁ = index Φ₂ :=
  sorry

end Quantum.Lattice.IsQuasiLocalAlgebra
