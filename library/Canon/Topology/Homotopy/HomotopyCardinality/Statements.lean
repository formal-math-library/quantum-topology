import Canon.Topology.Homotopy.HomotopyCardinality
import Canon.TopManifold.Closed
import Canon.Topology.CWComplex.HomotopyType
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Geometry.Manifold.ChartedSpace
import Mathlib.LinearAlgebra.FiniteDimensional.Defs
import Mathlib.Topology.CompactOpen
import Mathlib.LinearAlgebra.Dimension.Finrank

/-!
# Mapping spaces into π-finite spaces

Statements: the space of maps of a closed manifold into a π-finite space is π-finite, so its
homotopy cardinality is defined, and the space of functions on its path components, the state
space of Quinn's theory, is finite dimensional.
-/

open scoped ContinuousMap Topology

namespace Topology

universe u v

/-- The homotopy cardinality of a mapping space into a π-finite target is well defined: for
every π-finite space only finitely many homotopy groups at a point are non-trivial and the
weight does not change within a path component; and if `X` is π-finite of the homotopy type of a
CW complex and `M` is a closed topological `n`-manifold, then `C(M, X)`, with the compact-open
topology, is π-finite.

Catalogue: qt-thm-w-homotopy-cardinality-of-mapping-spaces-into-fini
First proved or stated (we believe): Quinn (1995), Lectures on axiomatic topological quantum field theory. -/
theorem hasFiniteTotalHomotopy_continuousMap (n : ℕ) (M : Type u) [TopologicalSpace M]
    (hM : TopManifold.IsClosedManifold n M)
    (X : Type v) [TopologicalSpace X] (hX : HasFiniteTotalHomotopy X)
    (hCW : HasCWHomotopyType X) :
    (∀ (Y : Type (max u v)) [TopologicalSpace Y], HasFiniteTotalHomotopy Y →
      ∀ y : Y, {i : ℕ | Nat.card (π_ (i + 1) Y y) ≠ 1}.Finite ∧
        ∀ y' : Y, Joined y y' → homotopyWeight Y y = homotopyWeight Y y') ∧
      HasFiniteTotalHomotopy C(M, X) :=
  sorry

/-- The state spaces of Quinn's finite total homotopy theory are finite dimensional: if `X` is
π-finite and `Σ` is a closed manifold of dimension `n - 1`, the path components of `C(Σ, X)`, or
equally the homotopy classes of maps `Σ → X`, are finite in number, and the complex functions on
the components form a vector space of that dimension.

Catalogue: qt-thm-w-finite-state-spaces-of-quinn-s-finite-total-homo
First proved or stated (we believe): Quinn (1995), Lectures on axiomatic topological quantum field theory. -/
theorem finite_zerothHomotopy_continuousMap (n : ℕ) (_hn : 1 ≤ n) (S : Type u)
    [TopologicalSpace S] [T2Space S] [CompactSpace S]
    [ChartedSpace (EuclideanSpace ℝ (Fin (n - 1))) S]
    (X : Type v) [TopologicalSpace X] (hX : HasFiniteTotalHomotopy X) :
    Finite (ZerothHomotopy C(S, X)) ∧
      Finite (Quot (ContinuousMap.Homotopic : C(S, X) → C(S, X) → Prop)) ∧
      FiniteDimensional ℂ (ZerothHomotopy C(S, X) → ℂ) ∧
      Module.finrank ℂ (ZerothHomotopy C(S, X) → ℂ) = Nat.card (ZerothHomotopy C(S, X)) :=
  sorry

end Topology
