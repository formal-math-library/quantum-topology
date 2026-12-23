/-
The trivialization of the fibration of the complement of the unknot.
-/
import Canon.Published.OpenBook.Unknot
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Topology.FiberBundle.Trivialization

/-!
# The complement of the unknot as a product

The angular fibration of the complement of the unknot in the 3-sphere is the trivial bundle over the
circle whose fibre is the open unit disc: on each page the complex coordinate `z₁ = x₀ + i x₁` is a
homeomorphism onto the disc.

## Main definition

* `Published.OpenBook.unknotTrivialization`: the trivialization `(z₂ / |z₂|, z₁)` of the angular
  fibration, over the whole circle.
-/

open Metric

noncomputable section

namespace Published.OpenBook

/-- On the unit sphere of `ℂ²` the squares of the moduli of the coordinates add up to one. -/
theorem sq_norm_add_sq_norm (x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :
    ‖(⟨x.1 0, x.1 1⟩ : ℂ)‖ ^ 2 + ‖(⟨x.1 2, x.1 3⟩ : ℂ)‖ ^ 2 = 1 := by
  have h : ‖x.1‖ ^ 2 = 1 := by rw [mem_sphere_zero_iff_norm.1 x.2, one_pow]
  rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_four] at h
  rw [Complex.sq_norm, Complex.sq_norm, Complex.normSq_mk, Complex.normSq_mk]
  linarith

/-- The second complex coordinate does not vanish off the unknot. -/
theorem snd_ne_zero (x : ↥(Knot.sphereUnknotᶜ)) : (⟨x.1.1 2, x.1.1 3⟩ : ℂ) ≠ 0 := fun h =>
  x.2 ⟨congrArg Complex.re h, congrArg Complex.im h⟩

/-- Off the unknot the first complex coordinate lies in the open unit disc. -/
theorem norm_fst_lt_one (x : ↥(Knot.sphereUnknotᶜ)) : ‖(⟨x.1.1 0, x.1.1 1⟩ : ℂ)‖ < 1 := by
  have h := sq_norm_add_sq_norm x.1
  have h2 := norm_pos_iff.2 (snd_ne_zero x)
  nlinarith [norm_nonneg (⟨x.1.1 0, x.1.1 1⟩ : ℂ)]

/-- The angular fibration is the direction of the second complex coordinate. -/
theorem norm_mul_unknotFibration (x : ↥(Knot.sphereUnknotᶜ)) :
    ‖(⟨x.1.1 2, x.1.1 3⟩ : ℂ)‖ * (unknotFibration x : ℂ) = ⟨x.1.1 2, x.1.1 3⟩ := by
  rw [unknotFibration, Circle.coe_exp, Complex.norm_mul_exp_arg_mul_I]

/-- The angular fibration is continuous. -/
theorem continuous_unknotFibration : Continuous unknotFibration := by
  have hi : ∀ i, Continuous fun x : ↥(Knot.sphereUnknotᶜ) => x.1.1 i := fun i => by fun_prop
  have h : Continuous fun x : ↥(Knot.sphereUnknotᶜ) => (⟨x.1.1 2, x.1.1 3⟩ : ℂ) :=
    Complex.equivRealProdCLM.symm.continuous.comp ((hi 2).prodMk (hi 3))
  have h0 := fun x => Complex.ofReal_ne_zero.2 (norm_ne_zero_iff.2 (snd_ne_zero x))
  refine (⟨rfl⟩ : Topology.IsInducing fun z : Circle => (z : ℂ)).continuous_iff.2 ?_
  refine (h.div (Complex.continuous_ofReal.comp h.norm) h0).congr fun x => ?_
  exact (div_eq_iff (h0 x)).2 ((norm_mul_unknotFibration x).symm.trans (mul_comm _ _))

/-- The point of `ℂ²` with first coordinate `w` and second coordinate `√(1 - |w|²) θ`. -/
def unknotTrivialization.point (θ : Circle) (w : ℂ) : EuclideanSpace ℝ (Fin 4) :=
  !₂[w.re, w.im, √(1 - ‖w‖ ^ 2) * (θ : ℂ).re, √(1 - ‖w‖ ^ 2) * (θ : ℂ).im]

/-- The second complex coordinate of `unknotTrivialization.point`. -/
theorem unknotTrivialization.snd_point (θ : Circle) (w : ℂ) :
    (⟨point θ w 2, point θ w 3⟩ : ℂ) = √(1 - ‖w‖ ^ 2) * (θ : ℂ) := by
  apply Complex.ext <;> simp [point]

/-- The square root in `unknotTrivialization.point` is positive on the open unit disc. -/
theorem unknotTrivialization.sqrt_pos (w : ball (0 : ℂ) 1) : 0 < √(1 - ‖w.1‖ ^ 2) :=
  Real.sqrt_pos.2 (by nlinarith [norm_nonneg w.1, mem_ball_zero_iff.1 w.2])

/-- For `w` in the open unit disc, `unknotTrivialization.point` lies on the unit sphere. -/
theorem unknotTrivialization.point_mem_sphere (θ : Circle) (w : ball (0 : ℂ) 1) :
    point θ w ∈ sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 := by
  have hs := Real.sq_sqrt (Real.sqrt_pos.1 (sqrt_pos w)).le
  have hθ := Circle.normSq_coe θ
  rw [Complex.normSq_apply] at hθ
  rw [Complex.sq_norm, Complex.normSq_apply] at hs
  rw [mem_sphere_zero_iff_norm, ← sq_eq_sq₀ (norm_nonneg _) zero_le_one,
    EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_four]
  simp only [point, Complex.sq_norm, Complex.normSq_apply]
  simp
  linear_combination hs + (√(1 - (w.1.re * w.1.re + w.1.im * w.1.im))) ^ 2 * hθ

/-- For `w` in the open unit disc, `unknotTrivialization.point` does not lie on the unknot. -/
theorem unknotTrivialization.point_mem_compl (θ : Circle) (w : ball (0 : ℂ) 1) :
    (⟨point θ w, point_mem_sphere θ w⟩ : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) ∈
      Knot.sphereUnknotᶜ := fun h => by
  have h2 := snd_point θ w
  rw [show point θ w 2 = 0 from h.1, show point θ w 3 = 0 from h.2] at h2
  exact mul_ne_zero (Complex.ofReal_ne_zero.2 (sqrt_pos w).ne') (Circle.coe_ne_zero θ) h2.symm

/-- The *trivialization* of the angular fibration of the unknot over the whole circle, with fibre
the open unit disc: it takes `(z₁, z₂)` to the pair of `z₂ / |z₂|` and `z₁`.  So the complement of
the unknot is the product of the circle and an open disc.

See more: standard textbooks
Convention: the coordinate on the pages is `z₁ = x₀ + i x₁`. -/
def unknotTrivialization : Bundle.Trivialization (ball (0 : ℂ) 1) unknotFibration where
  toFun x := (unknotFibration x, ⟨⟨x.1.1 0, x.1.1 1⟩, mem_ball_zero_iff.2 (norm_fst_lt_one x)⟩)
  invFun p := ⟨⟨unknotTrivialization.point p.1 p.2, unknotTrivialization.point_mem_sphere p.1 p.2⟩,
    unknotTrivialization.point_mem_compl p.1 p.2⟩
  source := Set.univ
  target := Set.univ
  map_source' _ _ := trivial
  map_target' _ _ := trivial
  left_inv' x _ := by
    have h : 1 - ‖(⟨x.1.1 0, x.1.1 1⟩ : ℂ)‖ ^ 2 = ‖(⟨x.1.1 2, x.1.1 3⟩ : ℂ)‖ ^ 2 := by
      linarith [sq_norm_add_sq_norm x.1]
    have h2 := unknotTrivialization.snd_point (unknotFibration x) ⟨x.1.1 0, x.1.1 1⟩
    rw [h, Real.sqrt_sq (norm_nonneg _), norm_mul_unknotFibration] at h2
    refine Subtype.ext (Subtype.ext (PiLp.ext fun i => ?_))
    fin_cases i
    exacts [rfl, rfl, congrArg Complex.re h2, congrArg Complex.im h2]
  right_inv' p _ := by
    refine Prod.ext ?_ rfl
    have h := unknotTrivialization.snd_point p.1 p.2
    show Circle.exp (Complex.arg _) = _
    rw [h, Complex.arg_real_mul _ (unknotTrivialization.sqrt_pos p.2), Circle.exp_arg]
  open_source := isOpen_univ
  open_target := isOpen_univ
  continuousOn_toFun := by
    refine (continuous_unknotFibration.prodMk (Continuous.subtype_mk ?_ _)).continuousOn
    have hi : ∀ i, Continuous fun x : ↥(Knot.sphereUnknotᶜ) => x.1.1 i := fun i => by fun_prop
    exact Complex.equivRealProdCLM.symm.continuous.comp ((hi 0).prodMk (hi 1))
  continuousOn_invFun := by
    refine Continuous.continuousOn (Continuous.subtype_mk (Continuous.subtype_mk ?_ _) _)
    unfold unknotTrivialization.point
    fun_prop
  baseSet := Set.univ
  open_baseSet := isOpen_univ
  source_eq := rfl
  target_eq := Set.univ_prod_univ.symm
  proj_toFun _ _ := rfl

end Published.OpenBook
