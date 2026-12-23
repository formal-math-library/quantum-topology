/-
All S-moves of the standard marking of the one-holed torus turn the classes in the same way.
-/
import Canon.Surface.LegoGraph
import Canon.Lemmas.BordismPresentation.Markings.OneHoledTorus.SMoveRelations

/-!
# The direction of an S-move

An S-move of the standard marking of the one-holed torus is the image under the inverse of
`t_c t_b t_c` for left-handed twists about the curve and the closed seam, whatever chart and twists
are taken, and a homeomorphism with the same image differs by one which fixes the marking.  So it
turns every class `(a, b)` to `(b, -a)`.
-/

noncomputable section

namespace Surface.SMoveWitness

open BordismPresentation BordismPresentation.OneHoledTorus Set Surface.Planar

/-- Every homeomorphism which gives an S-move of the standard marking turns the class `(a, b)` to
`(b, -a)`. -/
theorem torusClass_of_isSMove {M' : Marking eSurface} (hM : marking.IsSMove M')
    (g : homeoGroup eSurface.orientation (∅ : Set Body))
    (hg : Marking.IsImage (g : Body ≃ₜ Body) marking M') (γ : C(Circle, Body)) :
    torusClass (((g : Body ≃ₜ Body) : C(Body, Body)).comp γ) =
      ![torusClass γ 1, -torusClass γ 0] := by
  obtain ⟨c, hc, φ, hφ, hh, tc, tb, h₀, htc, htb, hmk, hh₀⟩ := hM
  obtain rfl : c = curve := hc
  rw [image_longitude hφ hh] at htb
  exact torusClass_image_triple_symm htc htb hmk hh₀ hg γ

end Surface.SMoveWitness
