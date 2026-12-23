/-
Diffeomorphisms between manifolds glued along collars.
-/
import Canon.Lemmas.Links2.CollarGluing.Map

/-!
# Diffeomorphisms of manifolds glued along collars

Two diffeomorphisms `e` and `e'` of the pieces that preserve the collars near the common piece fit
together to a diffeomorphism `e ∪ e'` of the glued manifolds.

## Main definition

* `Published2.CollarGluing.congr e e' g h`: the diffeomorphism `e ∪ e'`.
-/

open Manifold
open scoped ContDiff

noncomputable section

namespace Published2.CollarGluing

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] {H' : Type*} [TopologicalSpace H']
  {I : ModelWithCorners ℝ E H} {J : ModelWithCorners ℝ E' H'}
  {X X' Y : Type*} [TopologicalSpace X] [ChartedSpace H X] [IsManifold I ∞ X]
  [TopologicalSpace X'] [ChartedSpace H X'] [IsManifold I ∞ X']
  [TopologicalSpace Y] [ChartedSpace H' Y] [IsManifold J ∞ Y]
  {Z Z' W : Type*} [TopologicalSpace Z] [ChartedSpace H Z] [IsManifold I ∞ Z]
  [TopologicalSpace Z'] [ChartedSpace H Z'] [IsManifold I ∞ Z']
  [TopologicalSpace W] [ChartedSpace H' W] [IsManifold J ∞ W]

/-- The diffeomorphism `e ∪ e'` from `X ∪_Y X'` to `Z ∪_W Z'` **glued from two diffeomorphisms `e`
and `e'` that preserve the collars**: it is `e` on `X` and `e'` on `X'`.

See more: haioun-wrt-boundary-crane-yetter p.22 -/
def congr {c : CollarGluing I J X X' Y} {d : CollarGluing I J Z Z' W} (e : X ≃ₘ⟮I, I⟯ Z)
    (e' : X' ≃ₘ⟮I, I⟯ Z') (g : Y ≃ₘ⟮J, J⟯ W) (h : PreservesCollars c d e e' g) :
    c.Space ≃ₘ⟮I, I⟯ d.Space where
  toFun := map h
  invFun := map h.symm
  left_inv p := by
    rcases c.exists_inl_or_inr p with ⟨x, rfl⟩ | ⟨x, rfl⟩
    · exact congrArg c.inl (e.symm_apply_apply x)
    · exact congrArg c.inr (e'.symm_apply_apply x)
  right_inv p := by
    rcases d.exists_inl_or_inr p with ⟨x, rfl⟩ | ⟨x, rfl⟩
    · exact congrArg d.inl (e.apply_symm_apply x)
    · exact congrArg d.inr (e'.apply_symm_apply x)
  contMDiff_toFun := contMDiff_map h e.contMDiff e'.contMDiff g.contMDiff
  contMDiff_invFun := contMDiff_map h.symm e.symm.contMDiff e'.symm.contMDiff g.symm.contMDiff

end Published2.CollarGluing
