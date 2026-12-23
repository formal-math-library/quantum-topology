/-
Unoriented bordisms with another parametrisation of the outgoing boundary.
-/
import Canon.Bordism.Unoriented.Relabel

/-!
# Another parametrisation of the outgoing boundary

A bordism comes with identifications of the two parts of its boundary with its source and its
target.  A diffeomorphism of the target onto another closed manifold turns it into a bordism to
that manifold.

## Main definitions

* `Published2.UnorientedBordism.reparamOut W g`: the bordism `W` from `M` to `N` as a bordism from
  `M` to `N'`, for a diffeomorphism `g` from `N` onto `N'`.
-/

open scoped Manifold ContDiff

namespace Published2.UnorientedBordism

/-- The bordism `W` from `M` to `N` with **another parametrisation of its outgoing boundary**: for
a diffeomorphism `g` from `N` onto `N'`, the bordism from `M` to `N'` on the same manifold, with the
same parametrisation of its incoming boundary by `M`, whose outgoing boundary is parametrised by
`g⁻¹` followed by the parametrisation by `N`.

See more: kock-frobenius-algebras-2d-tqft-notes p.7
See more: schommer-pries-invertible-tft p.11
Convention: for every bordism, where the sources have the cylinders; the manifolds carry no orientation, and the parametrisations are collars of the boundary, as in `Unoriented.BordismB`. -/
noncomputable def reparamOut {m : ℕ} {M N N' : Unoriented.BordismB.ClosedManifold m}
    (W : Unoriented.BordismB M N) (g : N.carrier ≃ₘ^∞⟮𝓡 m, 𝓡 m⟯ N'.carrier) :
    Unoriented.BordismB M N' :=
  W.relabelOut g

end Published2.UnorientedBordism
