/-
The framing of a link by the normal field of a surface that contains it.
-/
import Canon.Knot.Framed
import Canon.Published3.Surface.NormalPush
import Mathlib.Analysis.Calculus.FDeriv.Equiv

/-!
# The surface framing

A link that lies on an oriented surface in `ℝ³` gets a framing from the surface: at each point the
unit normal of the surface points away from the link.  The copy of a component pushed off along this
field is its push-off from the surface, whose linking number with the component is a diagonal entry
of the Seifert matrix.

## Main definition

* `Published3.surfaceFraming ν L hL hν`: the link `L` with the framing by the unit normal field `ν`
  of a surface that contains it.
-/

open Set
open scoped ContDiff Manifold

namespace Published3

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] {F : Set V} {n : ℕ}

/-- The **surface framing** of a link `L` that lies on the surface `F` in `ℝ³`, oriented by its unit
normal field `ν`: the framed link whose components are those of `L` and whose vector at a point of
the link is the normal vector of the surface there.  For a simple closed curve on the surface it is
a framed knot.

See more: klug-arf-proper-link p.11
See more: klug-arf-proper-link p.18
Convention: the framing vector is the normal of the surface, and the push-off along it leaves the surface; a framing by the normal of the curve in the surface turns equally often. The ambient space is any Euclidean space; the field is smooth along the link, as it is for a smooth surface. -/
def surfaceFraming (ν : UnitNormalField F) (L : Knot.Link 𝓘(ℝ, V) V n) (hL : ∀ i t, L i t ∈ F)
    (hν : ∀ i, ContDiff ℝ ∞ fun t => ν.toFun ⟨L i t, hL i t⟩) : Knot.FramedLink V n where
  toLink := L
  framing i t := ν.toFun ⟨L i t, hL i t⟩
  contDiff_framing' := hν
  periodic_framing' i t := by simp only [L.periodic i t]
  not_tangent' i t c h := by
    have hd : deriv (L i) t ∈ tangentConeAt ℝ F (L i t) := by
      have h1 := (((L.contMDiff i).contDiff.differentiable (by simp)
        t).hasDerivAt.hasFDerivAt.hasFDerivWithinAt (s := univ)).mapsTo_tangent_cone
          (show (1 : ℝ) ∈ tangentConeAt ℝ univ t by rw [tangentConeAt_univ]; trivial)
      rw [ContinuousLinearMap.toSpanSingleton_apply, one_smul] at h1
      exact tangentConeAt_mono (image_subset_iff.2 fun s _ => hL i s) h1
    have h1 := ν.norm_eq_one ⟨L i t, hL i t⟩
    have h2 := ν.inner_eq_zero ⟨L i t, hL i t⟩ _ hd
    have h3 : inner ℝ (ν.toFun ⟨L i t, hL i t⟩) (ν.toFun ⟨L i t, hL i t⟩) = 0 := by
      nth_rw 2 [h]
      rw [inner_smul_right, h2, mul_zero]
    rw [real_inner_self_eq_norm_sq, h1] at h3
    norm_num at h3

end Published3
