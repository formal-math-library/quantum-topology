/-
The automorphism of the skein algebra of the twice-punctured disc induced by its half-turn.
-/
import Canon.Skein.Algebra
import Canon.Skein.Functoriality
import Canon.Skein.TwicePuncturedDisc.Orientation
import Canon.Lemmas.Manifold.OrientationPreserves
import Canon.Lemmas.Skein.AlgebraMap
import Canon.Lemmas.Skein.TwicePuncturedDiscAlgebra

/-!
# The rotation automorphism of the skein algebra of the twice-punctured disc

The rotation of the plane by `180°` about the origin maps the twice-punctured disc onto itself
and exchanges its two holes.  It preserves the orientation, so its product with the identity of
the line of heights carries framed links of the thickened disc to framed links and respects
isotopy and the skein relations; it also commutes with stacking.  The induced map of the
Kauffman bracket skein algebra is therefore an automorphism of algebras, which Lê writes `σ`.

## Main definitions

* `Skein.TwicePuncturedDisc.homothety c hc`: the homothety `p ↦ c • p` of the interior of the
  disc, for a ratio `c` that is `1` or `-1`; the rotation by `180°` is the one of ratio `-1`.
* `Skein.TwicePuncturedDisc.rotation R A`: the automorphism `σ` of the skein algebra over `R`
  at the parameter `A`.
-/

open scoped Manifold ContDiff
open TopologicalSpace

noncomputable section

namespace Skein.TwicePuncturedDisc

/-- The homothety of the plane about the origin with a ratio `c` that is `1` or `-1` maps the
interior of the twice-punctured disc to itself. -/
theorem smul_mem_interior_twicePuncturedDisc {c : ℝ} (hc : c * c = 1)
    {p : EuclideanSpace ℝ (Fin 2)} (hp : p ∈ Opens.interior twicePuncturedDisc) :
    c • p ∈ Opens.interior twicePuncturedDisc := by
  rcases mul_self_eq_one_iff.1 hc with rfl | rfl
  · rwa [one_smul]
  · rw [neg_one_smul]
    exact neg_mem_interior_twicePuncturedDisc hp

/-- The homothety about the origin of ratio `c`, for a real number `c` with `c * c = 1`, that is
for `c = 1` or `c = -1`, as a diffeomorphism of the interior of the twice-punctured disc: it
sends the point `p` to `c • p`, and it is its own inverse.  The homothety of ratio `-1` is the
rotation of the plane by `180°` about the origin, which exchanges the two holes. -/
def homothety (c : ℝ) (hc : c * c = 1) :
    Opens.interior twicePuncturedDisc ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ Opens.interior twicePuncturedDisc where
  toFun p := ⟨c • (p : EuclideanSpace ℝ (Fin 2)), smul_mem_interior_twicePuncturedDisc hc p.2⟩
  invFun p := ⟨c • (p : EuclideanSpace ℝ (Fin 2)), smul_mem_interior_twicePuncturedDisc hc p.2⟩
  left_inv p := Subtype.ext (by simp [smul_smul, hc])
  right_inv p := Subtype.ext (by simp [smul_smul, hc])
  contMDiff_toFun := (ContMDiff.subtypeVal_comp_iff _ _).1
    ((contMDiff_iff_contDiff.2 (contDiff_const_smul c)).comp contMDiff_subtype_val)
  contMDiff_invFun := (ContMDiff.subtypeVal_comp_iff _ _).1
    ((contMDiff_iff_contDiff.2 (contDiff_const_smul c)).comp contMDiff_subtype_val)

/-- The homotheties of ratio `1` and `-1` preserve the orientation of the interior of the
twice-punctured disc: the first is the identity, the second the half-turn. -/
theorem preserves_homothety (c : ℝ) (hc : c * c = 1) :
    orientation.Preserves orientation (homothety c hc) := by
  rcases mul_self_eq_one_iff.1 hc with rfl | rfl
  · have h : (homothety 1 hc : Opens.interior twicePuncturedDisc →
        Opens.interior twicePuncturedDisc) = id := funext fun p => Subtype.ext (one_smul _ _)
    rw [h]
    exact Manifold.Orientation.Preserves.id _
  · have h : (homothety (-1) hc : Opens.interior twicePuncturedDisc →
        Opens.interior twicePuncturedDisc) = halfTurn :=
      funext fun p => Subtype.ext (neg_one_smul _ _)
    rw [h]
    exact preserves_halfTurn

/-- The automorphism `σ` of the Kauffman bracket skein algebra of the twice-punctured disc, over
the commutative ring `R` and at the unit `A`, induced by the rotation of the disc by `180°`
about its centre.  The rotation is the homothety of ratio `-1`, the diffeomorphism `p ↦ -p` of
the interior of the disc; it preserves the orientation of the disc, and `σ` is the isomorphism
of algebras given by the homomorphism of skein modules `Skein.SkeinModule.map` of the thickened
rotation `(p, t) ↦ (-p, t)`, which sends the class of a framed link to the class of its image.

See more: le-roots-of-unity p.11
Convention: the skein algebra is that of the interior of the disc, whose thickening is its product with the line of heights; the rotation acts on the disc and leaves the heights fixed. -/
def rotation (R : Type*) [CommRing R] (A : Rˣ) :
    SkeinAlgebra orientation R A ≃ₐ[R] SkeinAlgebra orientation R A :=
  SkeinAlgebra.mapAlgEquiv (homothety (-1) (by norm_num)) (preserves_homothety _ _)

end Skein.TwicePuncturedDisc
