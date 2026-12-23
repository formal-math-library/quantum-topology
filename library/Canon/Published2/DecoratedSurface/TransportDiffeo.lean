/-
The diffeomorphism of decorated surfaces from a decorated surface to its transport.
-/
import Canon.Lemmas.AlgebraicTopology.PullbackOn
import Canon.Published2.DecoratedSurface.Diffeo
import Canon.Published2.DecoratedSurface.Transport

/-!
# The diffeomorphism to the transport

The transport of a decorated surface `S` along a diffeomorphism `f` is the surface with the
decoration for which `f` is a diffeomorphism of decorated surfaces.

## Main definition

* `Published2.DecoratedSurface.toTransport S f hf`: the map `f`, as a diffeomorphism of decorated
  surfaces from `S` to its transport.
-/

open scoped Manifold ContDiff
open BordismB CGP

noncomputable section

namespace Published2.DecoratedSurface

/-- The diffeomorphism `f` as a **diffeomorphism of decorated surfaces onto the transport** of `S`
along `f`.

See more: standard textbooks -/
def toTransport {r : ℕ} (S : CGP.DecoratedSurface r) {M : ClosedOrientedManifold 2}
    (f : S.surface.carrier ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ M.carrier)
    (hf : S.surface.orientation.Preserves M.orientation f) : Diffeo S (transport S f hf) where
  toDiffeomorph := f
  carriesDecorations := by
    refine ⟨hf, rfl, (isPullbackOn_symm_transport S f hf).symm f.continuous f.symm_apply_apply
      (fun x hx h => hx ?_) ?_, rfl⟩
    · obtain ⟨y, hy, hyx⟩ := (MarkedPoint.pt_image_map f S.marks).le h
      exact EquivLike.injective f hyx ▸ hy
    · rintro ⟨_, _⟩ ⟨i, rfl⟩
      exact ⟨i, rfl⟩

end Published2.DecoratedSurface

end
