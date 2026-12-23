/-
The Andersen–Masbaum–Ueno conjecture for surface groups: statement.
-/
import Canon.QuantumRep.SurfaceGroup
import Canon.Surface.ClosedOriented
import Canon.Surface.SimpleElement
import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots

/-!
# The Andersen–Masbaum–Ueno conjecture for surface groups

The quantum representations of the fundamental group of a closed surface of genus at least two
are expected to send every element that is not a power of a simple element to an element of
infinite order, at all large enough levels.  This is the form for surface groups, stated by
Marché and Santharoubane, of the conjecture of Andersen, Masbaum and Ueno.
-/

open scoped Manifold ContDiff

namespace QuantumRep

/-- **The Andersen–Masbaum–Ueno conjecture for surface groups.**  Let `S` be a closed oriented
surface of genus `g ≥ 2` with a base point `x₀`, and let `γ` be a non-trivial element of the
fundamental group of `S` that is not a power of a simple element.  Then for every large enough
even `p = 2 r` the quantum representation of the surface group at level `p` sends `γ` to an
element of infinite order of the product, over the colours of the marked point, of the groups
of automorphisms.

Catalogue: qt-thm-amu-conjecture
Convention: level `p = 2 r` means any primitive `2 p`-th root of unity `A`, with the colours `0, …, r - 2` of the marked point (the colours `1, …, r - 1` of the source, shifted by one); infinite order is that of the family of conjugation actions on operators, as in `QuantumRep.surfaceGroupRep`.
First proved or stated (we believe): Koberda, Santharoubane (2016), A representation theoretic characterization of simple closed curves on a surface [surface group version and the implication]; Andersen, Masbaum, Ueno (2006), Topological quantum field theory and the Nielsen-Thurston classification of M(0,4) [general conjecture]; Marché, Santharoubane (2021), Asymptotics of quantum representations of surface groups [the SU(2) form stated here]. -/
theorem amu_conjecture_surface_group
    {S : Type*} [TopologicalSpace S] [T2Space S] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S]
    [IsManifold (𝓡 2) ∞ S] {g : ℕ} (Sg : Surface.ClosedOriented S g) (hg : 2 ≤ g)
    (x₀ : S) (γ : FundamentalGroup S x₀)
    (hγ : γ ≠ 1)
    (hs : ¬ ∃ (s : FundamentalGroup S x₀) (k : ℤ), Surface.IsSimpleElement s ∧ γ = s ^ k) :
    ∃ p₀ : ℕ, ∀ r : ℕ, p₀ ≤ 2 * r → ∀ A : {A : ℂˣ // IsPrimitiveRoot A (4 * r)},
      ¬ IsOfFinOrder (surfaceGroupRep Sg.orientation x₀ r A γ) :=
  sorry

end QuantumRep
