/-
Tests for Hamilton's Harnack quantities.
-/
import Canon.Lemmas.Links3.Riemannian.FlatMetric
import Canon.Lemmas.Links3.Riemannian.IndexNotation
import Canon.Lemmas.Links3.Riemannian.RevolutionSurface
import Canon.Lemmas.Riemannian.Coordinate.RicciEvolution
import Canon.Published3.Riemannian.CurvatureOperator
import Canon.Published3.Riemannian.Harnack
import Canon.Published3.Riemannian.RoughLaplacian.Sanity
import Canon.Published3.Riemannian.TwoTensor.Sanity

/-!
# Tests for Hamilton's Harnack quantities

* On a Ricci flow the tensor `M` is `∂_t R_ij + R_i^k R_kj − ½ ∇_i ∇_j R + R_ij / (2t)`.
* The tensor `P` is antisymmetric in two indices, its cyclic sum vanishes, and its trace is half of
  the derivative of the scalar curvature.
* On an Einstein metric with `Ric = c g` the tensor `P` vanishes and `M = c (c + 1 / (2t)) g`, which
  is zero on the expanding Einstein metrics.
* The Harnack tensor has the symmetries of a curvature operator, and its quadratic form is
  Hamilton's `M_ij Wⁱ Wʲ + 2 P_ijk U^ij Wᵏ + R_ijkl U^ij U^lk`.
* For a metric with constant coefficients all of them vanish. For the metric
  `dr² + r⁴ dμ² + dλ²`, whose Ricci tensor is not parallel, their components are computed.
-/

namespace Published3.Riemannian.HarnackSanity

open _root_.Riemannian (IsMetricOn E3)
open _root_.Riemannian.Coord

variable {n : ℕ} {g : Space n → Space n →L[ℝ] Space n →L[ℝ] ℝ} {U : Set (Space n)} {y : Space n}

/-- The tensor `P` is antisymmetric in the first two indices. -/
theorem harnackP_antisymm (i j k : Fin n) :
    harnackP g ![j, i, k] y = -harnackP g ![i, j, k] y := by
  simp [harnackP]

/-- The tensor `P` in index notation. -/
theorem harnackP_eq (i j k : Fin n) :
    harnackP g ![i, j, k] y = cov2 g (ric g) i j k y - cov2 g (ric g) j i k y := by
  have h := fun a b => congrFun
    (IndexNotation.connectionDerivative_eq_cov2 (g := g) (ricciComponents g) a b k) y
  exact congrArg₂ (· - ·) (h i j) (h j i)

/-- The sum of `P` over the cyclic permutations of its indices vanishes. -/
theorem harnackP_cyclic (hg : IsMetricOn g U) (hy : y ∈ U) (i j k : Fin n) :
    harnackP g ![i, j, k] y + harnackP g ![j, k, i] y + harnackP g ![k, i, j] y = 0 := by
  have h := fun a b c => cov2_symm hg hy (fun z hz p q => ric_symm hg hz p q) a b c
  rw [harnackP_eq, harnackP_eq, harnackP_eq, h j k i, h k j i, h i k j]
  ring

/-- The trace of `P` is half of the derivative of the scalar curvature: the contracted second
Bianchi identity. -/
theorem trace_harnackP (hg : IsMetricOn g U) (hy : y ∈ U) (i : Fin n) :
    ∑ j, ∑ k, inverseMetric g y j k * harnackP g ![i, j, k] y =
      fderiv ℝ (scalarCurvature g) y (EuclideanSpace.single i 1) / 2 := by
  have hs : scalarCurvature g =ᶠ[nhds y] scal g :=
    Filter.eventually_of_mem (hg.isOpen.mem_nhds hy) fun z hz =>
      IndexNotation.scalarCurvature_eq_scal hg hz
  have h1 := sum_ginv_cov2 hg hy (S := ric g)
    (fun a b => differentiableAt_of_contDiffOn hg.isOpen (contDiffOn_ric hg a b) hy) i
  have h2 := contracted_bianchi hg hy i
  have h3 : ∀ j k, harnackP g ![i, j, k] y = cov2 g (ric g) i j k y - cov2 g (ric g) j k i y :=
    fun j k => by
      rw [harnackP_eq, cov2_symm hg hy (fun z hz p q => ric_symm hg hz p q) j i k]
  simp only [h3, mul_sub, Finset.sum_sub_distrib]
  rw [hs.fderiv_eq]
  exact (congrArg₂ (· - ·) h1 h2).trans (sub_half _)

/-- The Hessian of the scalar curvature in index notation. -/
theorem hessian_scalarCurvature_eq (hg : IsMetricOn g U) (hy : y ∈ U) (i j : Fin n) :
    hessian g (scalarCurvature g) y (vec i) (vec j) = hess g (scal g) i j y := by
  have hs : scalarCurvature g =ᶠ[nhds y] scal g :=
    Filter.eventually_of_mem (hg.isOpen.mem_nhds hy) fun z hz =>
      IndexNotation.scalarCurvature_eq_scal hg hz
  rw [← IndexNotation.hessian_eq_hess (((contDiffOn_scal hg).contDiffAt
    (hg.isOpen.mem_nhds hy)).of_le (WithTop.coe_le_coe.2 le_top)), hessian, hessian, hs.fderiv_eq,
    hs.fderiv.fderiv_eq]

/-- The tensor `M` in index notation. -/
theorem harnackM_eq (hg : IsMetricOn g U) (hy : y ∈ U) (t : ℝ) (i j : Fin n) :
    harnackM g t ![i, j] y = lap2 g (ric g) i j y - hess g (scal g) i j y / 2 +
      2 * riemRic g i j y - ricSq g i j y + ric g i j y / (2 * t) := by
  rw [harnackM, congrFun (IndexNotation.roughLaplacian_eq_lap2 _ i j) y]
  exact congrArg (fun x => lap2 g (ric g) i j y - x / 2 + _ - _ + _)
    (hessian_scalarCurvature_eq hg hy i j)

/-- The action of the curvature tensor on a symmetric tensor is symmetric. -/
theorem curvatureAction_symm (hg : IsMetricOn g U) (hy : y ∈ U) {S : CovariantTensor n 2}
    (hS : ∀ j k, S ![j, k] y = S ![k, j] y) (j k : Fin n) :
    curvatureAction g S ![j, k] y = curvatureAction g S ![k, j] y := by
  set L : Fin n → Fin n → Matrix (Fin n) (Fin n) ℝ := fun j k => Matrix.of fun i b =>
    ∑ m, riem g i j k m y * gram g y m b with hL
  set H := inverseMetric g y
  set A : Matrix (Fin n) (Fin n) ℝ := Matrix.of fun m l => S ![m, l] y with hA
  have h : ∀ j k, curvatureAction g S ![j, k] y = (L j k * (H * A * H)).trace := fun j k => by
    have h1 : ∀ i m, _root_.Riemannian.curvature g y (EuclideanSpace.single i 1)
        (EuclideanSpace.single j 1) (EuclideanSpace.single k 1) m = (L j k * H) i m := fun i m =>
      riem_eq_sum_lowered hg hy i j k m
    have h2 : ∀ i l, H i l = H l i := fun i l => inverseMetric_comm (hg.symm y) i l
    have h3 : L j k * (H * A * H) = L j k * H * A * H := by simp only [Matrix.mul_assoc]
    rw [h3, Matrix.trace]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Matrix.diag_apply, Matrix.mul_apply]
    refine Finset.sum_congr rfl fun l _ => ?_
    exact (mul_comm _ _).trans (congrArg₂ (· * ·)
      (Finset.sum_congr rfl fun m _ => congrArg (· * A m l) (h1 i m)) (h2 i l))
  have hLt : L k j = (L j k).transpose := by
    ext i b
    simp only [hL, Matrix.of_apply, Matrix.transpose_apply]
    rw [sum_riem_gram_pair hg hy, sum_riem_gram_swap hg hy, neg_eq_iff_eq_neg,
      ← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun m _ => by rw [riem_swap g j b k m y, neg_mul]
  have hs : (H * A * H).transpose = H * A * H := by
    have hA' : A.transpose = A := by
      ext a b
      exact hS b a
    have hH : H.transpose = H := by
      ext a b
      exact inverseMetric_comm (hg.symm y) b a
    rw [Matrix.transpose_mul, Matrix.transpose_mul, hA', hH, Matrix.mul_assoc]
  rw [h, h, hLt, ← Matrix.trace_transpose, Matrix.transpose_mul, hs, Matrix.trace_mul_comm]
/-- The rough Laplacian of a symmetric tensor is symmetric. -/
theorem lap2_symm (hg : IsMetricOn g U) (hy : y ∈ U) {S : Fin n → Fin n → Space n → ℝ}
    (hS : ∀ z ∈ U, ∀ j k, S j k z = S k j z) (j k : Fin n) : lap2 g S j k y = lap2 g S k j y := by
  have h2 : ∀ z ∈ U, ∀ a p q, cov2 g S a p q z = cov2 g S a q p z :=
    fun z hz a p q => cov2_symm hg hz hS a p q
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => congrArg _ ?_
  have hp : pd a (cov2 g S b j k) y = pd a (cov2 g S b k j) y :=
    pd_congr (Filter.eventually_of_mem (hg.isOpen.mem_nhds hy) fun z hz => h2 z hz b j k) a
  simp only [cov3, hp, fun m => h2 y hy m j k, fun m => h2 y hy b m k, fun m => h2 y hy b j m]
  exact sub_right_comm _ _ _

/-- The tensor `M` is symmetric. -/
theorem harnackM_symm (hg : IsMetricOn g U) (hy : y ∈ U) (t : ℝ) (i j : Fin n) :
    harnackM g t ![i, j] y = harnackM g t ![j, i] y := by
  have hr : ∀ z ∈ U, ∀ p q, ric g p q z = ric g q p z := fun z hz p q => ric_symm hg hz p q
  have h1 : riemRic g i j y = riemRic g j i y := curvatureAction_symm hg hy (S := ricciComponents g)
    (fun p q => hr y hy p q) i j
  have h2 : ricSq g i j y = ricSq g j i y := by
    rw [ricSq, ricSq, Finset.sum_comm]
    refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => ?_
    rw [ginv_symm hg y q p, hr y hy i q, hr y hy p j, mul_comm (ric g q i y)]
  rw [harnackM_eq hg hy, harnackM_eq hg hy, lap2_symm hg hy hr,
    hess_symm hg (contDiffOn_scal hg) hy, h1, h2, hr y hy i j]

/-- **The evolution of the Ricci tensor.** On a Ricci flow that starts at the time `0`, the tensor
`M` is `∂_t R_ij + R_i^k R_kj − ½ ∇_i ∇_j R + R_ij / (2t)`. -/
theorem hasDerivAt_ricciComponents {G : ℝ → Space n → Space n →L[ℝ] Space n →L[ℝ] ℝ}
    {T : ℝ} (hG : IsFlowOn G (Set.Ioo 0 T) U) {t : ℝ} (ht : t ∈ Set.Ioo 0 T) (hy : y ∈ U)
    (i j : Fin n) :
    HasDerivAt (fun s => ricciComponents (G s) ![i, j] y)
      (harnackM (G t) t ![i, j] y -
        composeTwoTensors (G t) (ricciComponents (G t)) (ricciComponents (G t)) ![i, j] y +
        hessian (G t) (scalarCurvature (G t)) y (EuclideanSpace.single i 1)
          (EuclideanSpace.single j 1) / 2 - ricciComponents (G t) ![i, j] y / (2 * t)) t := by
  have hg := hG.isMetricOn t
  have h := (hG.hasDerivWithinAt_ric Set.ordConnected_Ioo (Set.Ioo_infinite
    (ht.1.trans ht.2)).nontrivial ht hy i j).hasDerivAt (Ioo_mem_nhds ht.1 ht.2)
  have hs : riemRic (G t) j i y = riemRic (G t) i j y :=
    curvatureAction_symm hg hy (S := ricciComponents (G t)) (fun p q => ric_symm hg hy p q) j i
  refine h.congr_deriv ?_
  rw [harnackM_eq hg hy, hessian_scalarCurvature_eq hg hy, ricRate, hs]
  change _ = _ - ricSq (G t) i j y + _ - ric (G t) i j y / (2 * t)
  ring

section Einstein

variable {c : ℝ}

/-- The Ricci tensor of an Einstein metric is parallel. -/
theorem cov2_ric_of_einstein (hg : IsMetricOn g U) (hy : y ∈ U)
    (hE : ∀ z ∈ U, ∀ u v, _root_.Riemannian.ricci g z u v = c * g z u v) (a i j : Fin n) :
    cov2 g (ric g) a i j y = 0 := by
  have hE' : ∀ z ∈ U, ∀ i j, ric g i j z = c * gram g z i j := fun z hz i j => hE z hz _ _
  have h1 : pd a (ric g i j) y = c * pd a (fun z => gram g z i j) y := by
    rw [pd_congr (Filter.eventually_of_mem (hg.isOpen.mem_nhds hy) fun z hz => hE' z hz i j) a]
    exact pd_const_mul (differentiableAt_of_contDiffOn hg.isOpen (contDiffOn_gram hg i j) hy) ..
  have h2 := congrArg (c * ·) (cov2_gram hg hy a i j)
  simp only [cov2, mul_sub, Finset.mul_sum, mul_zero] at h2
  rw [← h2, cov2, h1]
  refine congrArg₂ (· - ·) (congrArg₂ (· - ·) rfl ?_) ?_ <;>
    exact Finset.sum_congr rfl fun m _ => by rw [hE' y hy]; ring

/-- On an Einstein metric `P` vanishes. -/
theorem harnackP_of_einstein (hg : IsMetricOn g U) (hy : y ∈ U)
    (hE : ∀ z ∈ U, ∀ u v, _root_.Riemannian.ricci g z u v = c * g z u v) (i j k : Fin n) :
    harnackP g ![i, j, k] y = 0 := by
  rw [harnackP_eq, cov2_ric_of_einstein hg hy hE, cov2_ric_of_einstein hg hy hE, sub_zero]

/-- On an Einstein metric with `Ric = c g` the tensor `M` is `c (c + 1 / (2t)) g`. It vanishes on
the expanding Einstein metrics, where `Ric = -g / (2t)`. -/
theorem harnackM_of_einstein (hg : IsMetricOn g U) (hy : y ∈ U)
    (hE : ∀ z ∈ U, ∀ u v, _root_.Riemannian.ricci g z u v = c * g z u v) (t : ℝ) (i j : Fin n) :
    harnackM g t ![i, j] y = c * (c + 1 / (2 * t)) * gram g y i j := by
  have hE' : ∀ z ∈ U, ∀ i j, ric g i j z = c * gram g z i j := fun z hz i j => hE z hz _ _
  have h0 : ∀ a p q, cov2 g (ric g) a p q =ᶠ[nhds y] fun _ => 0 := fun a p q =>
    Filter.eventually_of_mem (hg.isOpen.mem_nhds hy) fun z hz => cov2_ric_of_einstein hg hz hE a p q
  have h1 : lap2 g (ric g) i j y = 0 := by
    refine Finset.sum_eq_zero fun a _ => Finset.sum_eq_zero fun b _ => ?_
    simp only [cov3, pd_congr (h0 _ _ _), (h0 _ _ _).self_of_nhds]
    simp [pd]
  have h2 : scal g =ᶠ[nhds y] fun _ => ∑ _i : Fin n, c :=
    Filter.eventually_of_mem (hg.isOpen.mem_nhds hy) fun z hz => Finset.sum_congr rfl fun i _ => by
      simp only [hE' z hz, mul_left_comm _ c, ← Finset.mul_sum]
      have : ∀ j, gram g z i j = gram g z j i := fun j => hg.symm z _ _
      simp only [this, sum_ginv_mul_gram hg hz, if_true, mul_one]
  have h3 : hess g (scal g) i j y = 0 := by
    have hp : ∀ j, pd j (scal g) =ᶠ[nhds y] fun _ => 0 := fun j =>
      h2.eventuallyEq_nhds.mono fun z hz => by rw [pd_congr hz]; simp [pd]
    rw [hess, cov1, pd_congr (hp j)]
    simp only [fun k => (hp k).self_of_nhds]
    simp [pd]
  have h4 : riemRic g i j y = c * ric g i j y := by
    rw [riemRic, show ric g i j y = _ from (TwoTensorSanity.curvatureAction_metric (hg.symm y)
      (hg.pos y hy) i j).symm]
    simp only [hE' y hy, mul_left_comm _ c, ← Finset.mul_sum]
    rfl
  have h5 : ricSq g i j y = c ^ 2 * gram g y i j :=
    TwoTensorSanity.ricci_square_of_einstein (hg.symm y) (hg.pos y hy) (hE y hy) i j
  rw [harnackM_eq hg hy, h1, h3, h4, h5, hE' y hy]
  ring

end Einstein

/-- The Harnack tensor of a metric has the symmetries of a curvature operator. -/
theorem isCurvatureOperator_harnackTensor (hg : IsMetricOn g U) (hy : y ∈ U) (t : ℝ) :
    IsCurvatureOperator (harnackTensor g t y) := by
  have hp := harnackP_antisymm (g := g) (y := y)
  have hm := harnackM_symm hg hy t
  constructor <;> intro i j k l <;> induction i using Fin.cases <;> induction j using Fin.cases <;>
    induction k using Fin.cases <;> induction l using Fin.cases <;> simp [harnackTensor] <;>
    first
      | exact Or.inl (hm _ _)
      | exact hg.apply_curvature_pair hy _ _ _ _
      | (rw [hp]; ring)
      | (rw [_root_.Riemannian.curvature_swap]; simp)

/-- **Hamilton's quadratic form.** At the bivector with the space components `U` and with the
components `Wₖ / (2t)` in the planes of the time direction, the quadratic form of the Harnack tensor
is `M_ij Wⁱ Wʲ + 2 P_ijk U^ij Wᵏ + R_ijkl U^ij U^lk`. -/
theorem curvatureQuadraticForm_harnackTensor {t : ℝ} (ht : t ≠ 0) {V : Matrix (Fin n) (Fin n) ℝ}
    (hV : V.transpose = -V) (W : Fin n → ℝ) :
    curvatureQuadraticForm (harnackTensor g t y)
        (Matrix.of (Fin.cons (Fin.cons 0 fun k => W k / (2 * t))
          fun i => Fin.cons (-(W i / (2 * t))) (V i))) =
      ∑ i, ∑ j, harnackM g t ![i, j] y * W i * W j +
        2 * ∑ i, ∑ j, ∑ k, harnackP g ![i, j, k] y * V i j * W k +
        ∑ i, ∑ j, ∑ k, ∑ l, g y (_root_.Riemannian.curvature g y (EuclideanSpace.single i 1)
          (EuclideanSpace.single j 1) (EuclideanSpace.single k 1)) (EuclideanSpace.single l 1) *
            V i j * V l k := by
  have hV' : ∀ i j, V j i = -V i j := fun i j => congrFun (congrFun hV i) j
  have h1 : ∑ i, ∑ j, t ^ 2 * harnackM g t ![i, j] y * (W i / (2 * t)) * (W j / (2 * t)) =
      (∑ i, ∑ j, harnackM g t ![i, j] y * W i * W j) / 4 := by
    simp only [Finset.sum_div]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    field_simp
    ring
  have h2 : ∑ i, ∑ j, ∑ k, t * harnackP g ![i, j, k] y * V i j * (W k / (2 * t)) =
      (∑ i, ∑ j, ∑ k, harnackP g ![i, j, k] y * V i j * W k) / 2 := by
    simp only [Finset.sum_div]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
      Finset.sum_congr rfl fun k _ => ?_
    field_simp
  have h3 : ∑ k, ∑ i, ∑ j, t * harnackP g ![i, j, k] y * (W k / (2 * t)) * V j i =
      -((∑ i, ∑ j, ∑ k, harnackP g ![i, j, k] y * V i j * W k) / 2) := by
    rw [← h2, Finset.sum_comm, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_comm, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [hV' i j]
    ring
  simp only [curvatureQuadraticForm, Fin.sum_univ_succ]
  simp only [harnackTensor, Finset.sum_add_distrib, Matrix.cons_val, Matrix.of_apply, Fin.cons_zero,
    Fin.cons_succ, finSuccEquiv_zero, finSuccEquiv_succ, zero_mul, mul_zero, Finset.sum_const_zero,
    zero_add, add_zero, neg_mul, mul_neg, neg_neg, Finset.sum_neg_distrib, h1, h2, h3]
  ring

/-- For a metric with constant coefficients the Harnack quantities vanish. -/
theorem harnackTensor_const (B : Space n →L[ℝ] Space n →L[ℝ] ℝ) (t : ℝ) :
    harnackTensor (fun _ => B) t y = 0 := by
  have h0 : ricciComponents (fun _ => B) = 0 :=
    funext fun I => funext fun z => FlatMetric.ricci_eq_zero B z _ _
  have h1 : scalarCurvature (fun _ => B) = fun _ => 0 :=
    funext fun z => FlatMetric.scalarCurvature_eq_zero B z
  have h2 : ∀ {m : ℕ} (Γ : Space n → Space n → Space n → Space n),
      connectionDerivative Γ (0 : CovariantTensor n m) = 0 := fun Γ => by
    funext I z
    simp [connectionDerivative]
  have h3 : covariantDerivative (fun _ => B) (0 : CovariantTensor n 2) = 0 := h2 _
  have hP : harnackP (fun _ => B) = 0 := by
    funext I z
    simp [harnackP, h0, h3]
  have hM : harnackM (fun _ => B) t = 0 := by
    funext I z
    simp [harnackM, h0, h1, h2, roughLaplacian, curvatureAction, composeTwoTensors,
      FlatMetric.hessian_const]
  funext I
  simp only [harnackTensor, hP, hM]
  split <;> simp [_root_.Riemannian.curvature, FlatMetric.christoffel_eq_zero]

/-- For the metric `dr² + r⁴ dμ² + dλ²` the tensor `P` has the components `P_rμμ = 4 r` and
`P_μrμ = -4 r`. -/
theorem harnackP_revolutionSurface (z : E3) (hz : z 0 ≠ 0) :
    harnackP RevolutionSurface.metric ![0, 1, 1] z = 4 * z 0 ∧
      harnackP RevolutionSurface.metric ![1, 0, 1] z = -(4 * z 0) := by
  have h := fun i j => RevolutionSurface.connectionDerivative_ricci hz i j 1
  exact ⟨(congrArg₂ (· - ·) (h 0 1) (h 1 0)).trans (by simp),
    (congrArg₂ (· - ·) (h 1 0) (h 0 1)).trans (by simp)⟩

/-- For the metric `dr² + r⁴ dμ² + dλ²` the tensor `M` has the components
`M_rr = 12 / r⁴ - 1 / (r² t)` and `M_μμ = -8 - r² / t`, and is zero in the direction of the line. -/
theorem harnackM_revolutionSurface (z : E3) (hz : z 0 ≠ 0) (t : ℝ) (i j : Fin 3) :
    harnackM RevolutionSurface.metric t ![i, j] z =
      !![12 / z 0 ^ 4 - 1 / (z 0 ^ 2 * t), 0, 0; 0, -8 - z 0 ^ 2 / t, 0; 0, 0, 0] i j := by
  have h : hessian RevolutionSurface.metric (scalarCurvature RevolutionSurface.metric) z
      (EuclideanSpace.single (![i, j] 0) 1) (EuclideanSpace.single (![i, j] 1) 1) = _ :=
    RevolutionSurface.hessian_scalarCurvature hz i j
  rw [harnackM, RevolutionSurface.roughLaplacian_ricci hz, h,
    RevolutionSurface.curvatureAction_ricci hz, RevolutionSurface.composeTwoTensors_ricci hz,
    RevolutionSurface.ricciComponents_eq hz]
  fin_cases i <;> fin_cases j <;> simp <;> field_simp <;> ring

/-- For the metric `dr² + r⁴ dμ² + dλ²` the Harnack tensor has the components `S_rμμr = -2 r²`,
`S_rμμ0 = 4 r t` and `S_0rr0 = 12 t² / r⁴ - t / r²`. -/
theorem harnackTensor_revolutionSurface (z : E3) (hz : z 0 ≠ 0) (t : ℝ) :
    harnackTensor RevolutionSurface.metric t z ![1, 2, 2, 1] = -(2 * z 0 ^ 2) ∧
      harnackTensor RevolutionSurface.metric t z ![1, 2, 2, 0] = 4 * z 0 * t ∧
      harnackTensor RevolutionSurface.metric t z ![0, 1, 1, 0] =
        12 * t ^ 2 / z 0 ^ 4 - t / z 0 ^ 2 := by
  have h1 : finSuccEquiv 3 1 = some 0 := finSuccEquiv_succ 0
  have h2 : finSuccEquiv 3 2 = some 1 := finSuccEquiv_succ 1
  have hP := (harnackP_revolutionSurface z hz).1
  have hM := harnackM_revolutionSurface z hz t 0 0
  refine ⟨?_, ?_, ?_⟩ <;> simp [harnackTensor, h1, h2, hP, hM]
  · simp [RevolutionSurface.curvature_eq hz, RevolutionSurface.metric_apply]
  · ring
  · by_cases ht : t = 0
    · simp [ht]
    · field_simp

end Published3.Riemannian.HarnackSanity
