import Canon.Other.Proofs.Manifold.BordismSignature
import Canon.Other.Proofs.Manifold.Rokhlin.SpinExtension

/-!
# The Rokhlin invariant of a spin structure on a closed 3-manifold

A closed spin 3-manifold bounds a compact spin 4-manifold, and by Rokhlin's theorem the signature
of the latter modulo sixteen depends only on the spin 3-manifold.

## Main definitions

* `Canon.IsRokhlinSpinInvariant σ μ`: the Rokhlin invariant of `(M, σ)` is `μ`.
-/

noncomputable section

open scoped Manifold ContDiff

namespace Canon

/-- `μ` is the Rokhlin invariant, modulo sixteen, of the spin structure `σ` on the closed oriented
3-manifold `M`: the signature of some compact oriented smooth 4-manifold with boundary `M` that
has a spin structure restricting to `σ`.


-/
def IsRokhlinSpinInvariant {M : ClosedOrientedManifold 3}
    (σ : ManifoldSpinStructure M.orientation 3) (μ : ZMod 16) : Prop :=
  ∃ (W : Bordism M (ClosedOrientedManifold.empty 3)) (τ : ManifoldSpinStructure W.orientation 4)
    (k : ℤ), W.IsSpinExtension τ σ ∧ HasSignature W.orientation k ∧ μ = (k : ZMod 16)

end Canon

end
