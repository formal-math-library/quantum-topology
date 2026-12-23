/-
The image of a framed link under a diffeomorphism.
-/
import Canon.Knot.Framed
import Mathlib.Geometry.Manifold.LocalDiffeomorph

/-!
# Images of framed links

A diffeomorphism carries a link to a link, and its derivative carries a normal field along the link
to a normal field along the image.  So diffeomorphisms act on framed links.  The stages of an
ambient isotopy carry a framed link through an isotopy of framed links.

## Main definition

* `Published3.framedImage f L`: the image of the framed link `L` under the diffeomorphism `f`.
-/

open scoped Manifold ContDiff

namespace Published3

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {F' : Type*} [NormedAddCommGroup F']
  [NormedSpace ℝ F'] {n : ℕ}

/-- The derivative of a diffeomorphism is injective at every point. -/
theorem fderiv_injective (f : F ≃ₘ⟮𝓘(ℝ, F), 𝓘(ℝ, F')⟯ F') (x : F) :
    Function.Injective (fderiv ℝ f x) := by
  have h := (f.mfderivToContinuousLinearEquiv (by simp) (x := x)).injective
  rw [← mfderiv_eq_fderiv]
  exact h

/-- The *image* of the framed link `L` under a diffeomorphism `f`.  Its components are the
components of `L` followed by `f`.  Its framing is pushed forward by the derivative of `f`: the
vector `v` of the field of `L` at the point `x` becomes the vector `df x v` at the point `f x`.

See more: standard textbooks
Convention: the diffeomorphism is one between real normed spaces, such as `ℝ³`; it may reverse the orientation, as a reflection does. -/
noncomputable def framedImage (f : F ≃ₘ⟮𝓘(ℝ, F), 𝓘(ℝ, F')⟯ F') (L : Knot.FramedLink F n) :
    Knot.FramedLink F' n where
  toLink := L.toLink.map f f.contMDiff f.injective fun x => by
    rw [mfderiv_eq_fderiv]
    exact fderiv_injective f x
  framing i t := fderiv ℝ f (L.toFun i t) (L.framing i t)
  contDiff_framing' i := (((f.contDiff.fderiv_right (by simp)).comp (L.toLink.contDiff i)).clm_apply
    (L.contDiff_framing' i))
  periodic_framing' i t := by
    simp only [L.toLink.periodic i t, L.periodic_framing' i t]
  not_tangent' i t c h := by
    have e : deriv (fun t => f (L.toFun i t)) t = fderiv ℝ f (L.toFun i t) (deriv (L.toFun i) t) :=
      fderiv_comp_deriv t (f.contDiff.differentiable (by simp) _)
        ((L.toLink.contDiff i).differentiable (by simp) t)
    exact L.not_tangent' i t c (fderiv_injective f _ (by rw [map_smul, ← e]; exact h))

end Published3
