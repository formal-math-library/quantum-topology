/-
The duality between the Khovanov complexes of a link diagram and of its mirror image.
-/
import Canon.Khovanov.Homology
import Canon.Lemmas.Khovanov.Torsion.Mirror

/-!
# The Khovanov complex of a mirror image

The mirror image of a link diagram is smoothed into the same circles as the diagram itself: the
`0`-smoothing of a crossing of the one is the `1`-smoothing of the same crossing of the other.  An
edge of the cube at which two circles merge becomes one at which a circle splits, and the
multiplication and the comultiplication of Khovanov's algebra are transposes of one another when
the labels `1` and `x` are exchanged.  So the Khovanov complex of the mirror image is the dual of
the Khovanov complex of the diagram.

## Main definitions

* `Published3.Khovanov.mirrorDual R D`: the isomorphism from the dual of the chains of `D` to the
  chains of the mirror image of `D`.
-/

open Diagram KhovanovB

namespace Published3.Khovanov

/-- The **duality of Khovanov complexes under mirror image**: the isomorphism from the dual of the
Khovanov chains of the diagram `D`, over the ring `R`, to the Khovanov chains of its mirror image.

Let `x` be an enhanced state of `D`, a basis element of the chains.  The mirror image has an
enhanced state `x'` with the other smoothing at every crossing, and so with the same circles, in
which every circle carries the other label, `x` for `1` and `1` for `x`
(`KhovanovB.mirrorState`).  The isomorphism takes the coordinate function of `x`, the element of
the dual basis, to the basis element of `x'`, up to a sign that depends on the smoothings of `x`
alone: the product of `(-1) ^ k` over the crossings `k` with the `1`-smoothing.  With these signs
the differential of the mirror image is the transpose of the differential of `D`.

See more: lawson-lipshitz-sarkar-burnside p.79
Convention: the source leaves the signs out; these are the ones with which the isomorphism turns the transpose of the differential of `D` into the differential of the mirror image for the edge signs of `KhovanovB.edgeSign`, the crossings being numbered from `0`. -/
noncomputable def mirrorDual (R : Type*) [CommRing R] (D : PD) :
    Module.Dual R (EnhancedState D → R) ≃ₗ[R] (EnhancedState D.mirror → R) where
  toFun φ y := mirrorSign ((mirrorStateEquiv D).symm y).state *
    φ (Pi.single ((mirrorStateEquiv D).symm y) 1)
  map_add' φ ψ := by
    funext y
    simp [mul_add]
  map_smul' r φ := by
    funext y
    simp [mul_left_comm]
  invFun z := ∑ x, (mirrorSign x.state * z (mirrorStateEquiv D x)) • LinearMap.proj x
  left_inv φ := by
    refine LinearMap.pi_ext' fun x => LinearMap.ext_ring ?_
    have h : (mirrorSign x.state : R) * mirrorSign x.state = 1 := by
      exact_mod_cast congrArg (Int.cast : ℤ → R) (mirrorSign_mul_self x.state)
    simp [Pi.single_apply, ← mul_assoc, h]
  right_inv z := by
    funext y
    obtain ⟨x, rfl⟩ := (mirrorStateEquiv D).surjective y
    have h : (mirrorSign x.state : R) * mirrorSign x.state = 1 := by
      exact_mod_cast congrArg (Int.cast : ℤ → R) (mirrorSign_mul_self x.state)
    simp [Pi.single_apply, ← mul_assoc, h]

end Published3.Khovanov
