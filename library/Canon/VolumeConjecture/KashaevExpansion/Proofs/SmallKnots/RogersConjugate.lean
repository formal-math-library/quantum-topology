/-
The Rogers value of a flattening at the conjugate point.
-/
import Canon.VolumeConjecture.KashaevExpansion.Proofs.ChernSimons.Rogers
import Canon.VolumeConjecture.KashaevExpansion.Proofs.Dilogarithm.Rogers

/-!
# The Rogers value of a conjugate flattening

Off the real line the flattening `(z̄; -p, -q)` has the conjugate of the Rogers value of
`(z; p, q)`: the change of a gluing to its mirror image.

## Main results

* `VolumeConjecture.Expansion.rogersTerm_conj`
-/

noncomputable section

open Complex
open scoped Real ComplexConjugate

namespace VolumeConjecture.Expansion

/-- **The Rogers value of the conjugate flattening.** -/
theorem rogersTerm_conj {F G : FlattenedBloch.Flattening} (hz : G.z.1 = conj F.z.1)
    (hs : F.z.1 ∈ slitPlane) (hs' : 1 - F.z.1 ∈ slitPlane) (hp : G.p = -F.p) (hq : G.q = -F.q) :
    rogersTerm G = conj (rogersTerm F) := by
  have h0 := log_conj _ (slitPlane_arg_ne_pi hs)
  have h1 := log_conj _ (slitPlane_arg_ne_pi hs')
  rw [map_sub, map_one] at h1
  simp only [rogersTerm, hz, hp, hq, dilog_conj hs', h0, h1, map_sub, map_add, map_mul, map_div₀,
    map_pow, map_ofNat, conj_ofReal, conj_I, map_intCast, Int.cast_neg]
  ring

/-- A point off the real line and its complement avoid both cuts. -/
theorem mem_slitPlane_of_im_ne_zero {z : ℂ} (h : z.im ≠ 0) :
    z ∈ slitPlane ∧ 1 - z ∈ slitPlane := by
  simp [mem_slitPlane_iff, h]

end VolumeConjecture.Expansion

end
