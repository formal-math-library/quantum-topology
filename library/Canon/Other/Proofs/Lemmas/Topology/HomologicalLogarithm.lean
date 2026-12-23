import Canon.Other.Proofs.Lemmas.Topology.SingularHomology.MayerVietoris
import Canon.Other.Proofs.Lemmas.Topology.TorusPairing
import Mathlib.Topology.ContinuousMap.Algebra

/-!
# Logarithms of ratios of maps with equal action on first homology

If two maps act alike on first homology, then for a nowhere zero function on the target the ratio
of its two pullbacks has zero winding on every loop, so it has a logarithm.
-/

noncomputable section

open scoped unitInterval

namespace Canon

variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]

/-- The increase of a logarithm of a nowhere zero function along a one-chain. -/
def logWinding (a : C(X, {z : ℂ // z ≠ 0})) : singularChains X 1 →+ ℂ :=
  evalChain fun τ => logIncrement a τ 0 1

theorem logWinding_boundary (a : C(X, {z : ℂ // z ≠ 0})) (w : singularChains X 2) :
    logWinding a (singularBoundary X 1 w) = 0 :=
  DFunLike.congr_fun
    (singularChains_addHom_ext (f := (logWinding a).comp (singularBoundary X 1)) (g := 0)
      fun τ => by
      simp [logWinding, singularBoundary_toChain, Fin.sum_univ_three, logIncrement_face,
        Fin.succAbove, Fin.lt_def]
      simp only [logIncrement]
      ring) w

end Canon

end
