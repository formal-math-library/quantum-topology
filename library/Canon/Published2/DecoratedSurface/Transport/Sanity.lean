/-
Tests for the transport of decorations.
-/
import Canon.Lemmas.CGP.TorusCylinder
import Canon.Published2.DecoratedSurface.Transport
import Canon.Published2.ExtendedSurface.Basic.Sanity

/-!
# Tests of `Canon.Published2.DecoratedSurface.Transport`

The points and the class of the transport are those of the surface, read through the
diffeomorphism.  Along the identity the Lagrangian subspace stays, and the Dehn twist carries the
line of `dx + dy` on the torus to the line of `dx`.
-/

namespace Published2.DecoratedSurfaceTransportSanity

open scoped Manifold ContDiff
open AlgebraicTopology BordismB CGP Manifold DecoratedSurface

variable {r : ℕ} {S : CGP.DecoratedSurface r} {M : _root_.BordismB.ClosedOrientedManifold 2}

/-- Value.  The points of the transport of `S`: its base points are the images of those of `S`, in
the same order, and its marked points are at the images of those of `S`. -/
theorem base_and_pt_transport (f : S.surface.carrier ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ M.carrier)
    (hf : S.surface.orientation.Preserves M.orientation f) (i : Fin S.numComponentsB) :
    (transport S f hf).base i = f (S.base i) ∧
      MarkedPoint.pt '' (transport S f hf).marks = f '' (MarkedPoint.pt '' S.marks) :=
  ⟨rfl, MarkedPoint.pt_image_map f _⟩

/-- Value.  The class of the transport of `S` takes on the image of a loop the value of the class of
`S` on the loop. -/
theorem evalLoop_transport (f : S.surface.carrier ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ M.carrier)
    (hf : S.surface.orientation.Preserves M.orientation f) {y : ↥(MarkedPoint.pt '' S.marks)ᶜ}
    (γ : Path y y) {y' : ↥(MarkedPoint.pt '' (transport S f hf).marks)ᶜ} (γ' : Path y' y')
    (h : ∀ t, (γ' t : (transport S f hf).surface.carrier) = f (γ t)) :
    relativeCohomology.evalLoop ℤ (ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) _ γ'
        (transport S f hf).cohomologyClass =
      relativeCohomology.evalLoop ℤ (ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) _ γ
        S.cohomologyClass := by
  obtain ⟨ι, hι, hf', hc⟩ := isPullbackOn_symm_transport S f hf
  have h1 := relativeCohomology.evalLoop_map (R := ℤ) ι hι γ' S.cohomologyClass
  have h2 := relativeCohomology.evalLoop_congr (R := ℤ) (Subtype.val ⁻¹' Set.range S.base)
    (γ'.map ι.continuous) γ (fun t => Subtype.ext ((hf' _).trans
      ((congrArg f.symm (h t)).trans (f.symm_apply_apply _)))) S.cohomologyClass
  exact (hc ▸ h1).trans h2

/-- Property.  Transport along the identity keeps the Lagrangian subspace. -/
theorem lagrangian_transport_refl :
    ∀ (r : ℕ) (S : CGP.DecoratedSurface r),
      (transport S (Diffeomorph.refl (𝓡 2) S.surface.carrier ∞)
        (Orientation.Preserves.id _)).lagrangian = S.lagrangian :=
  fun _ S => (ExtendedSurface.isIsomorphism_refl S.toExtendedSurface).comap_lagrangian

/-- Example.  Along the Dehn twist `(x, y) ↦ (x + y, y)`, the torus with the line of `dx + dy` is
carried to the torus with the line of `dx`. -/
theorem lagrangian_transport_dehnTwist :
    (transport (M := flatTorus) (lineTorus r _ windingClassSum_ne_zero)
      FlatTorus.dehnTwist FlatTorus.preserves_dehnTwist).lagrangian =
        Submodule.span ℝ {FlatTorus.windingClassOne ℝ} :=
  ExtendedSurface.BasicSanity.isIsomorphism_dehnTwist.comap_lagrangian

end Published2.DecoratedSurfaceTransportSanity
