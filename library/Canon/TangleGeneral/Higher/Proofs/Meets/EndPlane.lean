import Canon.TangleGeneral.Higher.Proofs.Birth.OrthoCoordinates
import Canon.TangleGeneral.Higher.Proofs.Birth.PlaneGraph
import Canon.TangleGeneral.Higher.Proofs.Meets.EndForm
import Canon.TangleGeneral.Higher.Proofs.Meets.MeetForms
import Canon.TangleGeneral.Higher.Proofs.Meets.MeetPath
import Canon.TangleGeneral.Higher.Proofs.Morse.Straight.Smooth

/-!
# The planes of the ends of meets

The waiting turns of a meet shear after the projection onto the plane of the frame which is
orthogonal for the product of the chosen map.  Over the parameters of a family these projections
form a smooth natural field of planes.

## Main definitions

* `TangleGeneral.Higher.productPlane G V`: the projection onto a span orthogonal for a product.
* `TangleGeneral.Higher.meetEndPlane hone z`: **the planes over the parameters.**

## Main results

* `TangleGeneral.Higher.isPlaneField_meetEndPlane`, `meetEndPlane_eq_self_iff`,
  `meetEndPlane_symm`, `meetEndPlane_map`: **their properties.**
-/

open CategoryTheory Simplicial Opposite Matrix Set HigherBord HigherTangle
open scoped ContDiff

noncomputable section

namespace TangleGeneral.Higher

section Plane

variable {d j : ℕ}

/-- **The projection onto the span of vectors which is orthogonal for a product.** -/
def productPlane (G : Matrix (Fin d) (Fin d) ℝ) (V : Matrix (Fin d) (Fin j) ℝ) :
    (Fin d → ℝ) →L[ℝ] (Fin d → ℝ) :=
  LinearMap.toContinuousLinearMap (V * productRows G V).mulVecLin

variable {G : Matrix (Fin d) (Fin d) ℝ} {V : Matrix (Fin d) (Fin j) ℝ} (hG : G.PosDef)
  (hV : ∀ c, c ≠ 0 → V *ᵥ c ≠ 0)
include hG hV

/-- It fixes the span alone. -/
theorem productPlane_eq_self_iff (u : Fin d → ℝ) :
    productPlane G V u = u ↔ ∃ c, V *ᵥ c = u := by
  simp only [productPlane, LinearMap.coe_toContinuousLinearMap', mulVecLin_apply, ← mulVec_mulVec]
  refine ⟨fun h ↦ ⟨_, h⟩, ?_⟩
  rintro ⟨c, rfl⟩
  rw [mulVec_mulVec c (productRows G V), productRows_mul (isUnit_det_transpose_mul_mul hG hV),
    one_mulVec]

/-- It is idempotent. -/
theorem productPlane_idem (u : Fin d → ℝ) :
    productPlane G V (productPlane G V u) = productPlane G V u :=
  (productPlane_eq_self_iff hG hV _).2 ⟨productRows G V *ᵥ u, by
    simp [productPlane, mulVec_mulVec]⟩

/-- Its range has as many dimensions as the vectors. -/
theorem finrank_range_productPlane :
    Module.finrank ℝ (LinearMap.range (productPlane G V).toLinearMap) = j := by
  have hinj : Function.Injective V.mulVecLin := fun c c' e ↦ by
    by_contra hne
    exact hV _ (sub_ne_zero.2 hne) (by rw [mulVec_sub]; exact sub_eq_zero.2 e)
  rw [show LinearMap.range (productPlane G V).toLinearMap = LinearMap.range V.mulVecLin from
    Submodule.ext fun u ↦ ⟨by
      rintro ⟨w, rfl⟩
      exact (productPlane_eq_self_iff hG hV _).1 (productPlane_idem hG hV w),
      fun hu ↦ ⟨u, (productPlane_eq_self_iff hG hV u).2 hu⟩⟩,
    LinearMap.finrank_range_of_inj hinj]
  simp

omit hV in
/-- **It is symmetric for the product.** -/
theorem productPlane_symm (u u' : Fin d → ℝ) :
    productPlane G V u ⬝ᵥ G *ᵥ u' = u ⬝ᵥ G *ᵥ productPlane G V u' := by
  have hT : Gᵀ = G := (conjTranspose_eq_transpose_of_trivial G).symm.trans hG.isHermitian
  have e : (V * productRows G V)ᵀ * G = G * (V * productRows G V) := by
    simp only [productRows, transpose_mul, transpose_nonsing_inv, transpose_transpose,
      Matrix.mul_assoc, hT]
  simp only [productPlane, LinearMap.coe_toContinuousLinearMap', mulVecLin_apply, mulVec_mulVec]
  rw [← e, dotProduct_mulVec u, ← vecMul_vecMul, vecMul_transpose, ← dotProduct_mulVec]

end Plane

section Meet

variable {k n : ℕ} {p : Fin (n + 2)} {ι : Type*} [Finite ι]
  {g : ι → Matrix (Fin (k + (n + 1))) (Fin (k + (n + 1))) ℝ} (hone : ∃ a, g a = 1)
  {L L' : SimplexCategoryᵒᵖ} (z : (meetFrameSet p g : SSet.{0}).obj L)

/-- **The planes over the parameters**: those of the frames, orthogonal for the products of the
chosen maps. -/
def meetEndPlane (y : Fin (L.unop.len + 1) → ℝ) :
    (Fin (k + (n + 1)) → ℝ) →L[ℝ] (Fin (k + (n + 1)) → ℝ) :=
  let D := startDir (smoothPoint z (toSimplex y)).1
  productPlane (meetEndProduct D (meetFraming (p := p) hone D) (meetMapFactor p hone D))
    (LinearMap.toMatrix' D.toLinearMap)

omit [Finite ι] in
/-- The frames are independent. -/
theorem toMatrix'_startDir_mulVec_ne_zero (y : ExtSimplex L.unop.len) (c : Fin (n + 2) → ℝ)
    (hc : c ≠ 0) :
    LinearMap.toMatrix' (startDir (smoothPoint z y).1).toLinearMap *ᵥ c ≠ 0 := fun e ↦ by
  rw [LinearMap.toMatrix'_mulVec] at e
  exact hc (injective_of_horizontalIncl (horizontalIncl_comp_startDir (smoothPoint z y).1 ▸
    (smoothPoint z y).1.2.1 0) (e.trans (map_zero _).symm))

/-- The products are inner products. -/
theorem posDef_meetEndProduct_startDir (y : ExtSimplex L.unop.len) :
    let D := startDir (smoothPoint z y).1
    (meetEndProduct D (meetFraming (p := p) hone D) (meetMapFactor p hone D)).PosDef :=
  have ⟨a, ha⟩ := id hone
  have h := meetMap_spec hone (smoothPoint z y).2
  have h1 := ha ▸ h.1 a
  posDef_meetEndProduct h1 h.2.1

/-- **They fix the vectors of the frames alone.** -/
theorem meetEndPlane_eq_self_iff (s : ExtSimplex L.unop.len) (u : Fin (k + (n + 1)) → ℝ) :
    meetEndPlane hone z s.1 u = u ↔
      u ∈ LinearMap.range (startDir (smoothPoint z s).1).toLinearMap := by
  rw [meetEndPlane, toSimplex_val, productPlane_eq_self_iff
    (posDef_meetEndProduct_startDir hone z s) (toMatrix'_startDir_mulVec_ne_zero z s)]
  simp only [LinearMap.toMatrix'_mulVec]
  exact Iff.rfl

/-- **They are symmetric for the products.** -/
theorem meetEndPlane_symm (s : ExtSimplex L.unop.len) (u u' : Fin (k + (n + 1)) → ℝ) :
    let D := startDir (smoothPoint z s).1
    let G := meetEndProduct D (meetFraming (p := p) hone D) (meetMapFactor p hone D)
    meetEndPlane hone z s.1 u ⬝ᵥ G *ᵥ u' = u ⬝ᵥ G *ᵥ meetEndPlane hone z s.1 u' := by
  rw [meetEndPlane, toSimplex_val]
  exact productPlane_symm (posDef_meetEndProduct_startDir hone z s) u u'

/-- **They are natural.** -/
theorem meetEndPlane_map (φ : L ⟶ L') (s : ExtSimplex L'.unop.len) :
    meetEndPlane hone ((meetFrameSet p g : SSet.{0}).map φ z) s.1 =
      meetEndPlane hone z (ExtSimplex.map φ.unop.toOrderHom s).1 := by
  simp only [meetEndPlane, toSimplex_val, smoothPoint_map]

/-- **They form a field of planes.** -/
theorem isPlaneField_meetEndPlane : IsPlaneField (meetEndPlane hone z) where
  idem s u := productPlane_idem (posDef_meetEndProduct_startDir hone z _)
    (toMatrix'_startDir_mulVec_ne_zero z _) u
  finrank_range s := finrank_range_productPlane (posDef_meetEndProduct_startDir hone z _)
    (toMatrix'_startDir_mulVec_ne_zero z _)
  contDiff := by
    have hD : ContDiff ℝ ∞ fun y ↦ startDir (smoothPoint z (toSimplex y)).1 :=
      contDiff_startValue (isOpen_meetFrames p g) contDiff_id.contDiffOn z
    have hA := contDiff_meetValue hone z
    have hM : ∀ a b, ContDiff ℝ ∞ fun y ↦ LinearMap.toMatrix'
        ((meetValue hone z y).comp (axisShift (meetValue hone z y))).toLinearMap a b := fun a b ↦ by
      have hshift : ContDiff ℝ ∞ fun y ↦ axisShift (meetValue hone z y) :=
        contDiff_iff_contDiffAt.2 fun y ↦
          (contDiffAt_axisShift (exists_isRowPositive_meetValue hone z y).choose_spec).comp y
            hA.contDiffAt
      simpa only [LinearMap.toMatrix'_apply, ContinuousLinearMap.coe_coe, Function.comp_def] using
        (contDiff_apply ℝ ℝ a).comp ((hA.clm_comp hshift).clm_apply contDiff_const)
    have hV : ∀ a b, ContDiff ℝ ∞ fun y ↦
        LinearMap.toMatrix' (startDir (smoothPoint z (toSimplex y)).1).toLinearMap a b :=
      fun a b ↦ by
      simpa only [LinearMap.toMatrix'_apply, ContinuousLinearMap.coe_coe, Function.comp_def] using
        (contDiff_apply ℝ ℝ a).comp (hD.clm_apply contDiff_const)
    refine contDiff_toContinuousLinearMap_mulVecLin fun a b ↦ contDiff_iff_contDiffAt.2 fun y ↦ ?_
    obtain ⟨i, hi⟩ := id hone
    obtain ⟨hL, hδ, -⟩ := meetMap_spec hone (smoothPoint z (toSimplex y)).2
    have hinv := contDiffAt_inv_apply (fun a b ↦ (hM a b).contDiffAt)
      (isUnit_det_shearedMap (hi ▸ hL i) hδ)
    have hVt : ∀ a b, ContDiffAt ℝ ∞ (fun y ↦
        (LinearMap.toMatrix' (startDir (smoothPoint z (toSimplex y)).1).toLinearMap)ᵀ a b) y :=
      fun a b ↦ (hV b a).contDiffAt
    have hG := contDiffAt_mul_apply (fun a b ↦ hinv b a) hinv
    exact contDiffAt_mul_apply (fun a b ↦ (hV a b).contDiffAt)
      (contDiffAt_mul_apply (contDiffAt_mul_apply (contDiffAt_inv_apply
        (contDiffAt_mul_apply (contDiffAt_mul_apply hVt hG) fun a b ↦ (hV a b).contDiffAt)
        (isUnit_det_transpose_mul_mul (posDef_meetEndProduct_startDir hone z _)
          (toMatrix'_startDir_mulVec_ne_zero z _))) hVt) hG) a b

end Meet

end TangleGeneral.Higher

end
