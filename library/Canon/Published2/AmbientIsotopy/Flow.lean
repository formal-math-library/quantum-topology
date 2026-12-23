/-
The ambient isotopy of a flow.
-/
import Canon.Published2.AmbientIsotopy.Basic
import Mathlib.Dynamics.Flow

/-!
# The ambient isotopy of a smooth flow

A smooth flow on a manifold is a one-parameter group of diffeomorphisms.  It starts at the identity,
so it is an ambient isotopy.

## Main definitions

* `Published2.AmbientIsotopy.ofFlow`: the ambient isotopy of a smooth flow.
-/

open scoped Manifold ContDiff

noncomputable section

namespace Published2

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]

/-- The ambient isotopy of a smooth flow `φ` on a manifold `M`: at the time `t` it is the
diffeomorphism `x ↦ φ t x`, whose inverse is `x ↦ φ (-t) x`.

See more: Benedetti, Lectures on Differential Topology, arXiv:1907.10297, Section 7.1; Freed,
Differential geometry, Definition 2.9; Kirillov, Introduction to Lie Groups and Lie Algebras -/
def AmbientIsotopy.ofFlow (φ : Flow ℝ M)
    (hφ : ContMDiff (𝓘(ℝ, ℝ).prod I) I ∞ fun p : ℝ × M => φ p.1 p.2) : AmbientIsotopy I M where
  track :=
    { toFun := fun p => (p.1, φ p.1 p.2)
      invFun := fun p => (p.1, φ (-p.1) p.2)
      left_inv := fun p => by simp [← φ.map_add]
      right_inv := fun p => by simp [← φ.map_add]
      contMDiff_toFun := contMDiff_fst.prodMk hφ
      contMDiff_invFun := contMDiff_fst.prodMk
        (hφ.comp ((contDiff_neg.contMDiff.comp contMDiff_fst).prodMk contMDiff_snd)) }
  fst_track _ := rfl
  track_zero x := Prod.ext rfl (φ.map_zero_apply x)

end Published2
