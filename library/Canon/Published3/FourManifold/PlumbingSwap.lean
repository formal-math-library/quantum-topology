/-
The exchange of base and fibre in a plumbing.
-/
import Mathlib.Analysis.Complex.Basic

/-!
# The plumbing map

Two thickened surfaces in a 4-manifold are plumbed at a double point: near it the product of a disc
in the first surface with the normal directions is glued to such a product for the second surface,
the disc of one being the fibre of the other.

## Main definition

* `Published3.plumbingSwap s`: the gluing map of a plumbing of sign `s`, in complex coordinates.
-/

namespace Published3

/-- The **plumbing map** at a double point of sign `s`, in coordinates `(z, w)` with `z` along the
surface and `w` along the fibre. It exchanges base and fibre: a positive double point, `s = true`,
glues `(z, w)` to `(w, z)`, and a negative one glues it to the pair of complex conjugates.

See more: standard textbooks
Convention: the whole of `ℂ × ℂ` is mapped; plumbings use the product of two closed unit discs, which the map keeps. -/
noncomputable def plumbingSwap (s : Bool) : (ℂ × ℂ) ≃L[ℝ] ℂ × ℂ :=
  (ContinuousLinearEquiv.prodComm ℝ ℂ ℂ).trans
    (if s then .refl ℝ (ℂ × ℂ) else Complex.conjCLE.prodCongr Complex.conjCLE)

end Published3
