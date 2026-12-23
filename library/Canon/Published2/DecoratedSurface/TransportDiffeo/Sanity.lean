/-
Tests for the diffeomorphism from a decorated surface to its transport.
-/
import Canon.Published2.DecoratedSurface.DiffeoOperations.Sanity
import Canon.Published2.DecoratedSurface.TransportDiffeo

/-!
# Tests of `Canon.Published2.DecoratedSurface.TransportDiffeo`

The transport has the universal property of an image, and its decoration is the only one for which
the diffeomorphism is one of decorated surfaces.
-/

namespace Published2.DecoratedSurfaceTransportDiffeoSanity

open scoped Manifold ContDiff
open AlgebraicTopology BordismB CGP DecoratedSurface

variable {r : ℕ} {S T : CGP.DecoratedSurface r} {M : BordismB.ClosedOrientedManifold 2}

/-- Property.  Diffeomorphisms of decorated surfaces out of the transport of `S` are those out of
`S`: every one of them factors through the map to the transport in exactly one way. -/
theorem existsUnique_toTransport_trans (f : S.surface.carrier ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ M.carrier)
    (hf : S.surface.orientation.Preserves M.orientation f) (g : Diffeo S T) :
    ∃! h : Diffeo (transport S f hf) T, (toTransport S f hf).trans h = g := by
  refine ⟨(toTransport S f hf).symm.trans g, ?_, fun h hh => ?_⟩
  · exact DecoratedSurfaceDiffeoOperationsSanity.diffeo_ext fun x =>
      congrArg g.toDiffeomorph (f.symm_apply_apply x)
  · rw [← hh]
    exact DecoratedSurfaceDiffeoOperationsSanity.diffeo_ext fun x =>
      (congrArg h.toDiffeomorph (f.apply_symm_apply x)).symm

/-- Property.  The decoration of the transport of `S` along a diffeomorphism `f` onto the surface of
`T` is that of `T`, but for the order of the base points, exactly when `f` is a diffeomorphism of
decorated surfaces from `S` to `T`. -/
theorem transport_eq_iff (f : S.surface.carrier ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ T.surface.carrier)
    (hf : S.surface.orientation.Preserves T.surface.orientation f) :
    (∃ e : Diffeo S T, e.toDiffeomorph = f) ↔
      (transport S f hf).lagrangian = T.lagrangian ∧ (transport S f hf).marks = T.marks ∧
        relativeCohomology.IsPullbackOn ℤ (ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) 1 id
          (transport S f hf).cohomologyClass T.cohomologyClass := by
  have h := (toTransport S f hf).carriesDecorations
  constructor
  · rintro ⟨e, rfl⟩
    refine ⟨e.carriesDecorations.comap_lagrangian, e.carriesDecorations.image_marks, ?_⟩
    have he := h.symm.isPullbackOn.trans e.carriesDecorations.isPullbackOn
    have hid : e.toDiffeomorph ∘ (toTransport S e.toDiffeomorph hf).toDiffeomorph.symm = id :=
      funext e.toDiffeomorph.apply_symm_apply
    rwa [hid] at he
  · rintro ⟨hL, hm, hc⟩
    exact ⟨⟨f, ⟨hf, hm, h.isPullbackOn.trans hc, hL⟩⟩, rfl⟩

end Published2.DecoratedSurfaceTransportDiffeoSanity
