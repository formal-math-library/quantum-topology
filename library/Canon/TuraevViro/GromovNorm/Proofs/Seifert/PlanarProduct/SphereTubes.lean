/-
A great circle of the 3-sphere with parallel fibres about the opposite circle.
-/
import Canon.Bridge.Proofs.Knot.CircleTube
import Canon.Lemmas.Knot.SphereTube
import Canon.Other.Proofs.Lemmas.Manifold.Circle.Classification
import Canon.Other.Proofs.Lemmas.Manifold.OrientedSphereThree
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.TubesOffCompact
import Canon.Other.Proofs.Lemmas.Skein.Slide.CoreColour
import Canon.TuraevViro.GromovNorm.Proofs.Basic.TubeOrientation

/-!
# A great circle and fibres linking it

The two great circles of the 3-sphere have tubes `fibreTube` and `axisTube`, each the complement
of the other circle.  A circle `{p = c}` of the first, for real `c > 0`, is a meridian at the angle
zero of the axis of the second, and framed in the direction `i` it is framed along that axis.

## Main definitions

* `TuraevViro.PlanarProduct.fibreTube`, `TuraevViro.PlanarProduct.axisTube`: the two tubes.
* `TuraevViro.PlanarProduct.tubes`: a tube of the axis and tubes of `N` parallel fibres.

## Main results

* `TuraevViro.PlanarProduct.fibreTube_eq_axisTube`: the change between the two tubes.
* `TuraevViro.PlanarProduct.disjoint_tubes`: the tubes of the axis and of the fibres are disjoint.
-/

noncomputable section

open Set Function Metric Topology Real
open Canon (SphereThree squeeze)
open scoped Manifold ContDiff

namespace TuraevViro.PlanarProduct

/-- The tube of the great circle of the first complex coordinate:
`(a, p) ↦ (a, p) / √(1 + |p|²)`. -/
def fibreTube : Circle × ℂ → SphereThree := (Knot.SphereTube.tube 0).circleTube 0

/-- The exchange of the two complex coordinates of the sphere. -/
def swapSphere (y : SphereThree) : SphereThree :=
  Canon.SphereThree.mk' !₂[y.1 2, y.1 3, y.1 0, y.1 1] (by
    have := Canon.SphereThree.sq_sum_eq_one y
    simp only [Matrix.cons_val]
    linarith)

/-- The tube of the opposite great circle: `(a, z) ↦ (z, a) / √(1 + |z|²)`. -/
def axisTube : Circle × ℂ → SphereThree := swapSphere ∘ fibreTube

theorem swapSphere_involutive : Involutive swapSphere := fun y => by
  ext i
  fin_cases i <;> simp [swapSphere, Canon.SphereThree.mk']

theorem contMDiff_swapSphere : ContMDiff (𝓡 3) (𝓡 3) ∞ swapSphere := by
  have : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 4)) = 3 + 1) := ⟨finrank_euclideanSpace_fin⟩
  refine ContMDiff.codRestrict_sphere (ContDiff.comp_contMDiff
    (g := fun v : EuclideanSpace ℝ (Fin 4) => !₂[v 2, v 3, v 0, v 1]) ?_ contMDiff_coe_sphere) _
  rw [contDiff_euclidean]
  intro i
  fin_cases i <;> exact contDiff_piLp_apply (p := 2)

/-- The exchange of the coordinates is a diffeomorphism. -/
def swapDiffeo : SphereThree ≃ₘ⟮𝓡 3, 𝓡 3⟯ SphereThree where
  toFun := swapSphere
  invFun := swapSphere
  left_inv := swapSphere_involutive
  right_inv := swapSphere_involutive
  contMDiff_toFun := contMDiff_swapSphere
  contMDiff_invFun := contMDiff_swapSphere

theorem isLocalDiffeomorph_fibreTube :
    IsLocalDiffeomorph ((𝓡 1).prod 𝓘(ℝ, ℂ)) (𝓡 3) ∞ fibreTube :=
  (Knot.SphereTube.tube 0).isLocalDiffeomorph_circleTube 0

theorem isOpenEmbedding_fibreTube : IsOpenEmbedding fibreTube :=
  (Knot.SphereTube.tube 0).isOpenEmbedding_circleTube 0

theorem isLocalDiffeomorph_axisTube :
    IsLocalDiffeomorph ((𝓡 1).prod 𝓘(ℝ, ℂ)) (𝓡 3) ∞ axisTube := fun p =>
  (isLocalDiffeomorph_fibreTube p).comp _ _ (swapDiffeo.isLocalDiffeomorph _)

theorem isOpenEmbedding_axisTube : IsOpenEmbedding axisTube :=
  swapDiffeo.toHomeomorph.isOpenEmbedding.comp isOpenEmbedding_fibreTube

/-- The complex coordinates of a point of the first tube. -/
theorem coords_fibreTube (a : Circle) (p : ℂ) :
    (⟨(fibreTube (a, p)).1 0, (fibreTube (a, p)).1 1⟩ : ℂ) = (√(1 + ‖p‖ ^ 2))⁻¹ • (a : ℂ) ∧
      (⟨(fibreTube (a, p)).1 2, (fibreTube (a, p)).1 3⟩ : ℂ) = (√(1 + ‖p‖ ^ 2))⁻¹ • p := by
  obtain ⟨t, rfl⟩ := Circle.exp_surjective a
  rw [fibreTube, Knot.Tube.circleTube_exp]
  show (⟨Knot.SphereTube.tubeFun 0 (t, p) 0, Knot.SphereTube.tubeFun 0 (t, p) 1⟩ : ℂ) = _ ∧
    (⟨Knot.SphereTube.tubeFun 0 (t, p) 2, Knot.SphereTube.tubeFun 0 (t, p) 3⟩ : ℂ) = _
  constructor <;>
    refine Complex.ext ?_ ?_ <;>
    simp [Knot.SphereTube.tubeFun, Knot.SphereTube.rho, Knot.SphereTube.twist,
      Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im]

/-- Points of the sphere with equal complex coordinates are equal. -/
theorem ext_coords {y y' : SphereThree} (h : (⟨y.1 0, y.1 1⟩ : ℂ) = ⟨y'.1 0, y'.1 1⟩)
    (h' : (⟨y.1 2, y.1 3⟩ : ℂ) = ⟨y'.1 2, y'.1 3⟩) : y = y' := by
  ext i
  fin_cases i
  exacts [congrArg Complex.re h, congrArg Complex.im h, congrArg Complex.re h',
    congrArg Complex.im h']

/-- The complex coordinates of a point of the second tube. -/
theorem coords_axisTube (a : Circle) (z : ℂ) :
    (⟨(axisTube (a, z)).1 0, (axisTube (a, z)).1 1⟩ : ℂ) = (√(1 + ‖z‖ ^ 2))⁻¹ • z ∧
      (⟨(axisTube (a, z)).1 2, (axisTube (a, z)).1 3⟩ : ℂ) = (√(1 + ‖z‖ ^ 2))⁻¹ • (a : ℂ) :=
  (coords_fibreTube a z).symm

/-- The direction of a nonzero complex number as a point of the circle. -/
theorem coe_exp_arg {p : ℂ} (hp : p ≠ 0) : ((Circle.exp p.arg : Circle) : ℂ) = ‖p‖⁻¹ • p := by
  rw [Complex.real_smul, Complex.ofReal_inv, eq_inv_mul_iff_mul_eq₀
    (Complex.ofReal_ne_zero.2 (norm_ne_zero_iff.2 hp)), Circle.coe_exp,
    Complex.norm_mul_exp_arg_mul_I]

/-- Off its core the first tube is the second one with the coordinates exchanged. -/
theorem fibreTube_eq_axisTube (a : Circle) {p : ℂ} (hp : p ≠ 0) :
    fibreTube (a, p) = axisTube (Circle.exp p.arg, (‖p‖)⁻¹ • (a : ℂ)) := by
  have hn : 0 < ‖p‖ := norm_pos_iff.2 hp
  have hexp := coe_exp_arg hp
  have hs : √(1 + ‖‖p‖⁻¹ • (a : ℂ)‖ ^ 2) = ‖p‖⁻¹ * √(1 + ‖p‖ ^ 2) := by
    rw [norm_smul, Circle.norm_coe, mul_one, Real.norm_of_nonneg (by positivity)]
    rw [Real.sqrt_eq_iff_eq_sq (by positivity) (by positivity), mul_pow,
      Real.sq_sqrt (by positivity)]
    field_simp
    ring
  refine ext_coords ?_ ?_
  · rw [(coords_fibreTube a p).1, (coords_axisTube _ _).1, hs, smul_smul, mul_inv, inv_inv]
    congr 1
    field_simp
  · rw [(coords_fibreTube a p).2, (coords_axisTube _ _).2, hs, hexp, smul_smul, mul_inv, inv_inv]
    congr 1
    field_simp

/-- A point with nonzero first coordinate is on the first tube, at the quotient of the second
coordinate by the length of the first. -/
theorem exists_fibreTube_eq {y : SphereThree} (hy : (⟨y.1 0, y.1 1⟩ : ℂ) ≠ 0) :
    ∃ a, fibreTube (a, ‖(⟨y.1 0, y.1 1⟩ : ℂ)‖⁻¹ • (⟨y.1 2, y.1 3⟩ : ℂ)) = y := by
  set u : ℂ := ⟨y.1 0, y.1 1⟩ with hu
  set v : ℂ := ⟨y.1 2, y.1 3⟩ with hv
  have hn : 0 < ‖u‖ := norm_pos_iff.2 hy
  have hsum : ‖u‖ ^ 2 + ‖v‖ ^ 2 = 1 := by
    rw [Complex.sq_norm, Complex.sq_norm, Complex.normSq_apply, Complex.normSq_apply]
    have := Canon.SphereThree.sq_sum_eq_one y
    simp only [hu, hv]
    linarith
  have hs : √(1 + ‖‖u‖⁻¹ • v‖ ^ 2) = ‖u‖⁻¹ := by
    rw [norm_smul, Real.norm_of_nonneg (by positivity), Real.sqrt_eq_iff_eq_sq (by positivity)
      (by positivity)]
    field_simp
    linarith
  have hexp := coe_exp_arg hy
  refine ⟨Circle.exp u.arg, ext_coords ?_ ?_⟩
  · rw [(coords_fibreTube _ _).1, hs, inv_inv, hexp, smul_smul, mul_inv_cancel₀ hn.ne', one_smul]
  · rw [(coords_fibreTube _ _).2, hs, inv_inv, smul_smul, mul_inv_cancel₀ hn.ne', one_smul]

/-- The disc of radius one squeezed by `δ` is the disc of radius `δ / √2`. -/
theorem image_squeeze_ball {δ : ℝ} (hδ : 0 < δ) :
    squeeze δ '' {z | ‖z‖ < 1} = {z | ‖z‖ < δ / √2} := by
  have hs : ∀ z : ℂ, ‖squeeze δ z‖ = δ * ‖z‖ / √(1 + ‖z‖ ^ 2) := fun z => by
    rw [Canon.squeeze_eq hδ, norm_smul, Real.norm_of_nonneg (by positivity)]
    ring
  ext v
  constructor
  · rintro ⟨z, hz, rfl⟩
    show ‖squeeze δ z‖ < δ / √2
    rw [hs, div_lt_div_iff₀ (by positivity) (by positivity), mul_assoc]
    refine mul_lt_mul_of_pos_left ((pow_lt_pow_iff_left₀ (by positivity) (by positivity)
      two_ne_zero).1 ?_) hδ
    rw [mul_pow, Real.sq_sqrt (by norm_num), Real.sq_sqrt (by positivity)]
    have : ‖z‖ ^ 2 < 1 := pow_lt_one₀ (norm_nonneg z) hz two_ne_zero
    linarith
  · intro hv
    have hv' : ‖v‖ < δ := lt_of_lt_of_le hv (div_le_self hδ.le (by
      rw [Real.one_le_sqrt]; norm_num))
    refine ⟨(√(δ ^ 2 - ‖v‖ ^ 2))⁻¹ • v, ?_, ?_⟩
    · have h2 : 2 * ‖v‖ ^ 2 < δ ^ 2 := by
        have := pow_lt_pow_left₀ hv (norm_nonneg v) two_ne_zero
        rw [div_pow, Real.sq_sqrt (by norm_num), lt_div_iff₀ two_pos] at this
        linarith
      show ‖_‖ < (1 : ℝ)
      rw [norm_smul, Real.norm_of_nonneg (by positivity), inv_mul_lt_iff₀
        (Real.sqrt_pos.2 (by nlinarith)), mul_one, Real.lt_sqrt (norm_nonneg v)]
      linarith
    · have hpos : 0 < δ ^ 2 - ‖v‖ ^ 2 := by nlinarith [norm_nonneg v]
      have hr := Real.sq_sqrt hpos.le
      have h1 : 1 + ‖(√(δ ^ 2 - ‖v‖ ^ 2))⁻¹ • v‖ ^ 2 = (δ / √(δ ^ 2 - ‖v‖ ^ 2)) ^ 2 := by
        rw [norm_smul, mul_pow, Real.norm_of_nonneg (by positivity), div_pow, inv_pow, hr]
        field_simp
        ring
      rw [Canon.squeeze_eq hδ, h1, Real.sqrt_sq (by positivity), smul_smul]
      refine Eq.trans ?_ (one_smul ℝ v)
      congr 1
      have := Real.sqrt_pos.2 hpos
      field_simp

/-- The derivative of the squeeze at the origin. -/
theorem hasFDerivAt_squeeze {δ : ℝ} (hδ : 0 < δ) :
    HasFDerivAt (squeeze δ) (δ • ContinuousLinearMap.id ℝ ℂ) 0 := by
  have he : squeeze δ = fun z : ℂ => (√(1 + ‖z‖ ^ 2))⁻¹ • (δ • z) := funext fun z => by
    rw [Canon.squeeze_eq hδ, smul_smul, mul_comm]
  rw [he]
  have h1 : DifferentiableAt ℝ (fun z : ℂ => (√(1 + ‖z‖ ^ 2))⁻¹) 0 :=
    ((contDiff_const.add (contDiff_id.norm_sq ℝ (n := ∞))).sqrt fun z => by positivity).inv
      (fun z => by positivity) |>.differentiable (by simp) 0
  exact (h1.hasFDerivAt.smul ((hasFDerivAt_id (0 : ℂ)).fun_const_smul δ)).congr_fderiv (by simp)

theorem contDiff_squeeze {δ : ℝ} (hδ : 0 < δ) : ContDiff ℝ ∞ (squeeze δ) := by
  rw [show squeeze δ = fun z : ℂ => (δ * (√(1 + ‖z‖ ^ 2))⁻¹) • z from
    funext (Canon.squeeze_eq hδ)]
  exact (contDiff_const.mul (((contDiff_const.add (contDiff_id.norm_sq ℝ)).sqrt
    fun z => by positivity).inv fun z => by positivity)).smul contDiff_id

theorem norm_squeeze_lt {δ : ℝ} (hδ : 0 < δ) (z : ℂ) : ‖squeeze δ z‖ < δ := by
  rw [Canon.squeeze_eq hδ, norm_smul, Real.norm_of_nonneg (by positivity), mul_assoc]
  refine mul_lt_of_lt_one_right hδ ?_
  rw [inv_mul_lt_iff₀ (by positivity), mul_one, Real.lt_sqrt (norm_nonneg z)]
  linarith

/-- A map of the disc factor, as a local diffeomorphism of the solid torus. -/
theorem isLocalDiffeomorph_discMap {g : ℂ → ℂ} (hg : IsLocalDiffeomorph 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ g) :
    IsLocalDiffeomorph ((𝓡 1).prod 𝓘(ℝ, ℂ)) ((𝓡 1).prod 𝓘(ℝ, ℂ)) ∞
      fun q : Circle × ℂ => (q.1, g q.2) := fun p =>
  ((Diffeomorph.refl (𝓡 1) Circle ∞).isLocalDiffeomorph p.1).prodMap (hg p.2)

/-- Squeezing a disc is a local diffeomorphism. -/
theorem isLocalDiffeomorph_squeeze {δ : ℝ} (hδ : 0 < δ) :
    IsLocalDiffeomorph 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ (squeeze δ) := by
  have h : squeeze δ = Canon.BorromeanTubes.squeeze δ := funext fun z => by
    rw [Canon.squeeze_eq hδ, Canon.BorromeanTubes.squeeze,
      OpenPartialHomeomorph.univUnitBall_apply, smul_smul]
  rw [h]
  exact Canon.BorromeanTubes.isLocalDiffeomorph_squeeze hδ.ne'

variable (N : ℕ)

/-- The centres of the fibres: `N` points of the segment `(0, 1/3]`. -/
def centre (i : Fin N) : ℝ := ((i : ℕ) + 1) / (3 * (N + 1))

/-- The width of the tubes of the fibres. -/
def width : ℝ := 1 / (15 * (N + 1))

theorem width_pos : 0 < width N := by rw [width]; positivity

theorem centre_sub_pos (i : Fin N) : 0 < centre N i - width N := by
  have h : centre N i - width N = (5 * (i : ℕ) + 4) / (15 * (N + 1)) := by
    rw [centre, width]; field_simp; ring
  rw [h]; positivity

theorem centre_add_lt (i : Fin N) : centre N i + width N < 1 / 2 := by
  have hi : ((i : ℕ) : ℝ) + 1 ≤ N := by exact_mod_cast i.2
  rw [centre, width, div_add_div _ _ (by positivity) (by positivity), div_lt_div_iff₀
    (by positivity) two_pos]
  nlinarith

theorem width_add_lt {i j : Fin N} (h : i ≠ j) : 2 * width N < |centre N i - centre N j| := by
  have h1 : (1 : ℝ) ≤ |((i : ℕ) : ℝ) - (j : ℕ)| := by
    rcases lt_or_gt_of_ne h with h | h
    · rw [abs_sub_comm]
      exact le_trans (by
          rw [le_sub_iff_add_le]; exact_mod_cast (by omega : 1 + (i : ℕ) ≤ j))
        (le_abs_self _)
    · exact le_trans (by
          rw [le_sub_iff_add_le]; exact_mod_cast (by omega : 1 + (j : ℕ) ≤ i))
        (le_abs_self _)
  rw [centre, centre, ← sub_div, abs_div, abs_of_pos (by positivity : (0 : ℝ) < 3 * (N + 1)),
    show ((i : ℕ) : ℝ) + 1 - ((j : ℕ) + 1) = (i : ℕ) - (j : ℕ) by ring, width,
    lt_div_iff₀ (by positivity)]
  field_simp
  linarith

/-- The point of the plane over a point of a disc about the centre of a fibre. -/
def fibrePoint (i : Fin N) (z : ℂ) : ℂ := (centre N i : ℂ) + Complex.I * squeeze (width N) z

theorem norm_fibrePoint_sub_lt (i : Fin N) (z : ℂ) : ‖fibrePoint N i z - centre N i‖ < width N := by
  rw [fibrePoint, add_sub_cancel_left, norm_mul, Complex.norm_I, one_mul]
  exact norm_squeeze_lt (width_pos N) z

theorem re_fibrePoint_pos (i : Fin N) (z : ℂ) : 0 < (fibrePoint N i z).re := by
  have h := (Complex.abs_re_le_norm _).trans (norm_fibrePoint_sub_lt N i z).le
  rw [Complex.sub_re, Complex.ofReal_re] at h
  linarith [abs_le.1 h, centre_sub_pos N i]

/-- A tube of the axis and tubes of the parallel fibres over the centres. -/
def tubes : Fin (N + 1) → Circle × ℂ → SphereThree :=
  Fin.cons (fun q => axisTube (q.1, squeeze √2 q.2))
    fun i q => fibreTube (q.1, fibrePoint N i q.2)

theorem isLocalDiffeomorph_tubes (j : Fin (N + 1)) :
    IsLocalDiffeomorph ((𝓡 1).prod 𝓘(ℝ, ℂ)) (𝓡 3) ∞ (tubes N j) := by
  induction j using Fin.cases with
  | zero => exact fun p => (isLocalDiffeomorph_discMap (isLocalDiffeomorph_squeeze
      (by positivity)) p).comp _ _ (isLocalDiffeomorph_axisTube _)
  | succ i =>
    have hrot : IsLocalDiffeomorph 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞
        fun z : ℂ => (centre N i : ℂ) + Complex.I * z :=
      Canon.isLocalDiffeomorph_of_bijective_mfderiv
        ((contDiff_const.add (contDiff_const.mul contDiff_id)).contMDiff) fun z => by
        have h : HasFDerivAt (fun z : ℂ => (centre N i : ℂ) + Complex.I * z)
            (Complex.I • ContinuousLinearMap.id ℝ ℂ) z :=
          (((hasFDerivAt_id z).const_smul Complex.I).const_add _)
        rw [mfderiv_eq_fderiv, h.fderiv]
        have hI : Bijective fun v : ℂ => Complex.I * v :=
          ⟨fun u v e => mul_left_cancel₀ Complex.I_ne_zero e,
            fun v => ⟨-Complex.I * v, by simp [← mul_assoc]⟩⟩
        exact hI
    exact fun p => (((isLocalDiffeomorph_discMap (isLocalDiffeomorph_squeeze (width_pos N))) p).comp
      _ _ (isLocalDiffeomorph_discMap hrot _)).comp _ _ (isLocalDiffeomorph_fibreTube _)

theorem injective_tubes (j : Fin (N + 1)) : Injective (tubes N j) := by
  induction j using Fin.cases with
  | zero =>
    intro p q h
    have h' := Prod.ext_iff.1 (isOpenEmbedding_axisTube.injective h)
    exact Prod.ext h'.1 (Canon.squeeze_injective h'.2)
  | succ i =>
    intro p q h
    have h' := Prod.ext_iff.1 (isOpenEmbedding_fibreTube.injective h)
    exact Prod.ext h'.1 (Canon.squeeze_injective (mul_left_cancel₀ Complex.I_ne_zero
      (add_left_cancel h'.2)))

theorem isOpenEmbedding_tubes (j : Fin (N + 1)) : IsOpenEmbedding (tubes N j) :=
  .of_continuous_injective_isOpenMap (isLocalDiffeomorph_tubes N j).contMDiff.continuous
    (injective_tubes N j) (isLocalDiffeomorph_tubes N j).isOpenMap

/-- A point of the first tube near the axis lies over a small point. -/
theorem lt_norm_of_axisTube_eq {a b : Circle} {z p : ℂ}
    (h : axisTube (a, z) = fibreTube (b, p)) : ‖z‖ * ‖p‖ = 1 := by
  have h1 := congrArg (fun y : SphereThree => ‖(⟨y.1 0, y.1 1⟩ : ℂ)‖) h
  have h2 := congrArg (fun y : SphereThree => ‖(⟨y.1 2, y.1 3⟩ : ℂ)‖) h
  simp only [(coords_axisTube a z).1, (coords_fibreTube b p).1, (coords_axisTube a z).2,
    (coords_fibreTube b p).2, norm_smul, Circle.norm_coe, mul_one,
    Real.norm_of_nonneg (inv_nonneg.2 (Real.sqrt_nonneg _))] at h1 h2
  have hz : 0 < (√(1 + ‖z‖ ^ 2))⁻¹ := by positivity
  rw [← h1] at h2
  refine mul_left_cancel₀ hz.ne' ?_
  linear_combination -h2

theorem disjoint_tubes :
    Pairwise fun i j => Disjoint (range (tubes N i)) (range (tubes N j)) := by
  have h0 : ∀ i : Fin N, Disjoint (range (tubes N 0)) (range (tubes N i.succ)) := fun i => by
    rw [disjoint_left]
    rintro _ ⟨p, rfl⟩ ⟨q, hq⟩
    have h : ‖squeeze √2 p.2‖ * ‖fibrePoint N i q.2‖ = 1 :=
      lt_norm_of_axisTube_eq (hq.symm : axisTube (p.1, squeeze √2 p.2) =
        fibreTube (q.1, fibrePoint N i q.2))
    have h1 : ‖fibrePoint N i q.2‖ < 1 / 2 := by
      have := norm_le_norm_add_norm_sub' (fibrePoint N i q.2) (centre N i : ℂ)
      rw [Complex.norm_real, Real.norm_of_nonneg (by
        linarith [centre_sub_pos N i, width_pos N])] at this
      linarith [norm_fibrePoint_sub_lt N i q.2, centre_add_lt N i]
    have h2 := norm_squeeze_lt (by positivity : 0 < √2) p.2
    have h3 := mul_le_mul h2.le h1.le (norm_nonneg _) (Real.sqrt_nonneg 2)
    nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num), Real.sqrt_nonneg 2]
  intro i j hij
  induction i using Fin.cases with
  | zero =>
    induction j using Fin.cases with
    | zero => exact absurd rfl hij
    | succ j => exact h0 j
  | succ i =>
    induction j using Fin.cases with
    | zero => exact (h0 i).symm
    | succ j =>
      show Disjoint (range (tubes N i.succ)) (range (tubes N j.succ))
      rw [disjoint_left]
      rintro _ ⟨p, rfl⟩ ⟨q, hq⟩
      have h := (Prod.ext_iff.1 (isOpenEmbedding_fibreTube.injective hq)).2
      refine absurd (width_add_lt N (fun e => hij (congrArg Fin.succ e))) (not_lt.2 ?_)
      calc |centre N i - centre N j| = ‖((centre N i : ℂ) - fibrePoint N i p.2) +
            (fibrePoint N j q.2 - centre N j)‖ := by
              simp only at h
              rw [h, sub_add_sub_cancel, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
        _ ≤ 2 * width N := by
              refine (norm_add_le _ _).trans ?_
              rw [norm_sub_rev]
              linarith [norm_fibrePoint_sub_lt N i p.2, norm_fibrePoint_sub_lt N j q.2]

end TuraevViro.PlanarProduct

end
