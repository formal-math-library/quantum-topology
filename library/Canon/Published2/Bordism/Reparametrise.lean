/-
Oriented bordisms with a reparametrised end.
-/
import Canon.Bordism.Relabel

/-!
# Reparametrising an end of a bordism

An oriented bordism from `M` to `N` comes with parametrisations of its two ends by `M` and `N`.
Composed with an orientation-preserving diffeomorphism they become parametrisations by other
manifolds, which gives a bordism with another source or another target.

## Main definitions

* `Published2.Bordism.reparamIn W f hf`: for `f : M' ≃ M`, the bordism `W` from `M` to `N` as a
  bordism from `M'` to `N`.
* `Published2.Bordism.reparamOut W g hg`: for `g : N ≃ N'`, the bordism `W` from `M` to `N` as a
  bordism from `M` to `N'`.
-/

noncomputable section

namespace Published2.Bordism

open scoped Manifold ContDiff
open BordismB

variable {m : ℕ} {M M' N N' : ClosedOrientedManifold m}

/-- The oriented bordism `W` from `M` to `N` with its **incoming end reparametrised** by an
orientation-preserving diffeomorphism `f : M' ≃ M`: the same oriented manifold, as a bordism from
`M'` to `N`, where a point `x` of `M'` is the point `f x` of the incoming end.

See more: standard textbooks -/
def reparamIn (W : BordismB M N) (f : M'.carrier ≃ₘ^∞⟮𝓡 m, 𝓡 m⟯ M.carrier)
    (hf : M'.orientation.Preserves M.orientation f) : BordismB M' N :=
  W.relabelIn f hf

/-- The oriented bordism `W` from `M` to `N` with its **outgoing end reparametrised** by an
orientation-preserving diffeomorphism `g : N ≃ N'`: the same oriented manifold, as a bordism from
`M` to `N'`, where the point `g y` of `N'` is the point `y` of the outgoing end.

See more: standard textbooks -/
def reparamOut (W : BordismB M N) (g : N.carrier ≃ₘ^∞⟮𝓡 m, 𝓡 m⟯ N'.carrier)
    (hg : N.orientation.Preserves N'.orientation g) : BordismB M N' :=
  W.relabelOut g hg

end Published2.Bordism
