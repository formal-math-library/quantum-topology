import Canon.VolumeConjecture.HyperbolicKnots.Proofs.DoubleTwist.SimplexAngles
import Canon.VolumeConjecture.HyperbolicKnots.Proofs.DoubleTwist.SimplexHessian
import Canon.VolumeConjecture.HyperbolicKnots.Proofs.LatticeSaddle.ConvexSaddle

/-!
# The saddle of a double twist knot above its simplex

In the part of the simplex in which the rate of the invariants of a double twist knot is large the
rate is concave, also at the height of the saddle.  So the saddle dominates the sum over the
simplex.

## Main definitions

* `KashaevVolumeConjecture.DoubleTwist.shrunkSimplex`: the points whose corners are at least `η`.
* `KashaevVolumeConjecture.DoubleTwist.highPart`: the points with a large rate.

## Main results

* `KashaevVolumeConjecture.DoubleTwist.re_iteratedDeriv_simplexPotential`: the second derivatives.
* `KashaevVolumeConjecture.DoubleTwist.IsCritical.exists_isSaddleAbove`: the saddle dominates.
-/

noncomputable section

open Complex Finset Filter Topology
open WRT.FigureEightAsymptotics (lob lobDeriv hasDerivAt_lobDeriv)
open Hyperbolic VolumeConjecture.Expansion
open scoped Real

namespace KashaevVolumeConjecture.DoubleTwist

open TwistKnots LatticeSaddle

variable {k l : ℤ} {z : Fin 3 → ℂ} {x y : Fin 3 → ℝ}

/-- The barycentric coordinates of a real point. -/
def realCorner (x : Fin 3 → ℝ) : Fin 4 → ℝ := ![x 2 - x 0, x 2 - x 1, x 0 + x 1 - x 2, 1 - x 2]

/-- The barycentric coordinates of a real direction. -/
def cornerMap (y : Fin 3 → ℝ) : Fin 4 → ℝ := ![y 2 - y 0, y 2 - y 1, y 0 + y 1 - y 2, -y 2]

/-- The corners change linearly along a real line. -/
theorem corner_add_smul_realVec (z : Fin 3 → ℂ) (t : ℂ) (u : Fin 3 → ℝ) (i : Fin 4) :
    corner (z + t • realVec u) i = corner z i + t * cornerMap u i := by
  rw [corner_add_smul]
  fin_cases i <;> simp [cornerMap, realVec]

/-- The real and imaginary parts of the corners. -/
theorem corner_complexPoint (x y : Fin 3 → ℝ) (i : Fin 4) :
    corner (complexPoint x y) i = realCorner x i + cornerMap y i * I := by
  fin_cases i <;> simp [corner, cornerMap, realCorner, complexPoint_apply] <;> ring

/-- The second derivatives of the potential in the real directions. -/
theorem re_iteratedDeriv_simplexPotential (hz : z ∈ simplexDomain) (u : Fin 3 → ℝ) :
    (iteratedDeriv 2 (fun t : ℂ => simplexPotential k l (z + t • realVec u) -
      2 * π * I * ((z + t • realVec u) 0 + (z + t • realVec u) 1)) 0).re =
        -(2 * π * ∑ i, (cot (π * corner z i)).re * cornerMap u i ^ 2) := by
  have hcoord : ∀ (i : Fin 3) (t : ℂ), HasDerivAt (fun t : ℂ => (z + t • realVec u) i) (u i) t :=
    fun i t => by
      simpa [realVec] using ((hasDerivAt_id t).mul_const (u i : ℂ)).const_add (z i)
  have hmem : ∀ᶠ t : ℂ in 𝓝 0, z + t • realVec u ∈ simplexDomain := by
    have hc : Continuous fun t : ℂ => z + t • realVec u := by fun_prop
    exact hc.continuousAt.eventually_mem (isOpen_simplexDomain.mem_nhds (by simpa using hz))
  have h1 : ∀ᶠ t : ℂ in 𝓝 0, deriv (fun t : ℂ => simplexPotential k l (z + t • realVec u) -
      2 * π * I * ((z + t • realVec u) 0 + (z + t • realVec u) 1)) t =
        ∑ i, lobDeriv (π * corner (z + t • realVec u) i) * cornerMap u i +
          (2 * π * I * (k * u 0 * ((z + t • realVec u) 0 - 1 / 2) +
            l * u 1 * ((z + t • realVec u) 1 - 1 / 2)) - 2 * π * I * (u 0 + u 1)) := by
    filter_upwards [hmem] with t ht
    have h := HasDerivAt.comp_of_eq t (hasDerivAt_simplexPotential (k := k) (l := l) ht (realVec u))
      ((hasDerivAt_id' t).sub_const t) (sub_self t).symm
    refine ((h.sub (((hcoord 0 t).add (hcoord 1 t)).const_mul (2 * π * I))).congr_of_eventuallyEq
      (.of_forall fun s => ?_)).deriv.trans ?_
    · simp [add_assoc, ← add_smul]
    · have e : ![realVec u 2 - realVec u 0, realVec u 2 - realVec u 1,
          realVec u 0 + realVec u 1 - realVec u 2, -realVec u 2] =
            fun i => (cornerMap u i : ℂ) := by
        ext i
        fin_cases i <;> simp [cornerMap, realVec]
      rw [e]
      simp only [realVec]
      ring
  rw [iteratedDeriv_succ, iteratedDeriv_one, EventuallyEq.deriv_eq h1]
  have hline : ∀ i, HasDerivAt (fun t : ℂ => π * corner (z + t • realVec u) i)
      (π * cornerMap u i) 0 := fun i => by
      simp only [corner_add_smul_realVec]
      simpa using (((hasDerivAt_id (0 : ℂ)).mul_const (cornerMap u i : ℂ)).const_add
        (corner z i)).const_mul (π : ℂ)
  have h2 : HasDerivAt (fun t : ℂ => ∑ i, lobDeriv (π * corner (z + t • realVec u) i) *
      cornerMap u i) (∑ i, -2 * cot (π * corner z i) * (π * cornerMap u i) * cornerMap u i) 0 := by
    refine .fun_sum fun i _ => HasDerivAt.mul_const ?_ _
    have h := hasDerivAt_lobDeriv (pi_mul_corner_mem hz i).1 (pi_mul_corner_mem hz i).2
    exact HasDerivAt.comp_of_eq (h := fun t => π * corner (z + t • realVec u) i) (0 : ℂ) h
      (hline i) (by simp)
  have h3 := h2.add ((((((hcoord 0 0).sub_const (1 / 2)).const_mul (k * u 0 : ℂ)).add
    (((hcoord 1 0).sub_const (1 / 2)).const_mul (l * u 1 : ℂ))).const_mul (2 * π * I)).sub_const
      (2 * π * I * (u 0 + u 1)))
  refine (congrArg re h3.deriv).trans ?_
  rw [add_re, re_sum, mul_sum, ← sum_neg_distrib]
  have e : (2 * π * I * (k * u 0 * u 0 + l * u 1 * u 1) : ℂ).re = 0 := by
    rw [show (2 * π * I * (k * u 0 * u 0 + l * u 1 * u 1) : ℂ) =
      ((2 * π * (k * u 0 * u 0 + l * u 1 * u 1) : ℝ) : ℂ) * I by push_cast; ring, re_ofReal_mul,
      I_re, mul_zero]
  rw [e, add_zero]
  refine sum_congr rfl fun i _ => ?_
  rw [show -2 * cot (π * corner z i) * (π * cornerMap u i) * cornerMap u i =
    ((-2 * π * cornerMap u i ^ 2 : ℝ) : ℂ) * cot (π * corner z i) by push_cast; ring,
    re_ofReal_mul]
  ring

/-- The barycentric coordinates of a point have the sum `1`. -/
theorem sum_realCorner (x : Fin 3 → ℝ) : ∑ i, realCorner x i = 1 := by
  simp only [realCorner, Fin.sum_univ_four, Matrix.cons_val]
  ring

/-- The barycentric coordinates of a direction have the sum `0`. -/
theorem sum_cornerMap (y : Fin 3 → ℝ) : ∑ i, cornerMap y i = 0 := by
  simp only [cornerMap, Fin.sum_univ_four, Matrix.cons_val]
  ring

/-- The barycentric coordinates of a direction are linear. -/
theorem cornerMap_smul (s : ℝ) (y : Fin 3 → ℝ) (i : Fin 4) :
    cornerMap (s • y) i = s * cornerMap y i := by
  fin_cases i <;> simp [cornerMap] <;> ring

/-- The barycentric coordinates are continuous. -/
@[fun_prop]
theorem continuous_realCorner (i : Fin 4) : Continuous fun x => realCorner x i := by
  fin_cases i <;>
    simp only [realCorner, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Matrix.cons_val] <;> fun_prop

/-- The part of the simplex in which the corners are at least `η`. -/
def shrunkSimplex (η : ℝ) : Set (Fin 3 → ℝ) := {x | ∀ i, η ≤ realCorner x i}

/-- The part of the simplex with a large rate. -/
def highPart : Set (Fin 3 → ℝ) :=
  {x | (∀ i, 0 ≤ realCorner x i) ∧ 47 / 40 ≤ ∑ i, lobachevsky (π * realCorner x i)}

/-- The shrunk simplex is compact. -/
theorem isCompact_shrunkSimplex {η : ℝ} (hη : 0 ≤ η) : IsCompact (shrunkSimplex η) := by
  refine (isCompact_Icc (a := (0 : Fin 3 → ℝ)) (b := 1)).of_isClosed_subset ?_ fun x hx => ?_
  · simp only [shrunkSimplex, Set.ofPred_forall]
    exact isClosed_iInter fun i => isClosed_le continuous_const (continuous_realCorner i)
  · have h0 := hη.trans (hx 0)
    have h1 := hη.trans (hx 1)
    have h2 := hη.trans (hx 2)
    have h3 := hη.trans (hx 3)
    simp only [realCorner, Matrix.cons_val] at h0 h1 h2 h3
    refine ⟨fun i => ?_, fun i => ?_⟩ <;> fin_cases i <;>
      simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Pi.zero_apply, Pi.one_apply] <;>
      linarith

/-- The part with a large rate is compact. -/
theorem isCompact_highPart : IsCompact highPart := by
  refine (isCompact_shrunkSimplex le_rfl).of_isClosed_subset (IsClosed.inter ?_ ?_) fun x hx => hx.1
  · exact (isCompact_shrunkSimplex le_rfl).isClosed
  · exact isClosed_le continuous_const (continuous_finsetSum _ fun i _ =>
      lobachevsky_continuous.comp ((continuous_realCorner i).const_mul π))

/-- The part with a large rate does not meet the faces. -/
theorem realCorner_pos (hx : x ∈ highPart) (i : Fin 4) : 0 < realCorner x i :=
  (apply_mem_Ioo ⟨hx.1, sum_realCorner x⟩ hx.2 i).1

/-- The part with a large rate does not come near the faces. -/
theorem eventually_highPart_subset : ∀ᶠ η : ℝ in 𝓝[>] 0, highPart ⊆ shrunkSimplex η := by
  have h : ∀ i, ∀ᶠ η : ℝ in 𝓝[>] 0, ∀ x ∈ highPart, η ≤ realCorner x i := fun i => by
    obtain ⟨η, hη, h⟩ := isCompact_highPart.exists_forall_le' (continuous_realCorner i).continuousOn
      fun x hx => realCorner_pos hx i
    filter_upwards [Ioo_mem_nhdsGT hη] with η' hη' x hx using hη'.2.le.trans (h x hx)
  filter_upwards [eventually_all.2 h] with η hη x hx i using hη i x hx

/-- The points above the interior of the simplex. -/
theorem complexPoint_mem_simplexDomain (hx : ∀ i, 0 < realCorner x i) (y : Fin 3 → ℝ) :
    complexPoint x y ∈ simplexDomain := fun i => by
  rw [corner_complexPoint]
  simpa using hx i

/-- The corners of a real point. -/
theorem corner_complexPoint_zero (x : Fin 3 → ℝ) (i : Fin 4) :
    corner (complexPoint x 0) i = realCorner x i := by
  fin_cases i <;> simp [corner, realCorner, complexPoint_apply]

/-- At the real points the real part of the potential is a sum of values of Lobachevsky's
function. -/
theorem re_simplexPotential_zero (hx : ∀ i, 0 < realCorner x i) :
    (simplexPotential k l (complexPoint x 0) -
      2 * π * I * (complexPoint x 0 0 + complexPoint x 0 1)).re =
        2 / π * ∑ i, lobachevsky (π * realCorner x i) := by
  have h1 : ∀ i, (lob (π * corner (complexPoint x 0) i)).re =
      2 * lobachevsky (π * realCorner x i) := fun i => by
    have h := pi_mul_corner_mem (complexPoint_mem_simplexDomain hx 0) i
    rw [corner_complexPoint_zero, ← ofReal_mul] at h ⊢
    exact WRT.FigureEightAsymptotics.re_lob_ofReal h.1 h.2
  have h2 : simplexPotential k l (complexPoint x 0) -
      2 * π * I * (complexPoint x 0 0 + complexPoint x 0 1) =
        (∑ i, lob (π * corner (complexPoint x 0) i)) / π + ((π * (k * (x 0 - 1 / 2) ^ 2 +
          l * (x 1 - 1 / 2) ^ 2) - 2 * π * (x 0 + x 1) : ℝ) : ℂ) * I := by
    rw [simplexPotential, simplexRate]
    simp only [complexPoint_apply, Pi.zero_apply]
    push_cast
    ring
  rw [h2, add_re, re_ofReal_mul, I_re, mul_zero, add_zero, div_ofReal_re, re_sum,
    sum_congr rfl fun i _ => h1 i, ← mul_sum]
  ring

/-- The barycentric coordinates of a direction bound its coordinates. -/
theorem norm_sq_le_sum_cornerMap (u : Fin 3 → ℝ) : ‖u‖ ^ 2 ≤ 2 * ∑ i, cornerMap u i ^ 2 := by
  have h : ‖u‖ ≤ √(2 * ∑ i, cornerMap u i ^ 2) := by
    refine (pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)).2 fun i => Real.abs_le_sqrt ?_
    simp only [Fin.sum_univ_four, cornerMap, Matrix.cons_val]
    fin_cases i <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk] <;>
      nlinarith [sq_nonneg (u 2 - u 0 - -u 2), sq_nonneg (u 2 - u 0 + -u 2),
        sq_nonneg (u 2 - u 1 - u 2), sq_nonneg (u 2 - u 1 + u 2), sq_nonneg (u 0 + u 1 - u 2),
        sq_nonneg (u 2 - u 1), sq_nonneg (u 2 - u 0), sq_nonneg (u 2)]
  calc ‖u‖ ^ 2 ≤ √(2 * ∑ i, cornerMap u i ^ 2) ^ 2 := by gcongr
    _ = _ := Real.sq_sqrt (by positivity)

/-- The interior of the part with a large rate. -/
theorem mem_interior_highPart (hx : ∀ i, 0 < realCorner x i)
    (hx' : 47 / 40 < ∑ i, lobachevsky (π * realCorner x i)) : x ∈ interior highPart := by
  refine mem_interior_iff_mem_nhds.2 ?_
  have h1 : ∀ᶠ x' in 𝓝 x, ∀ i, 0 < realCorner x' i := eventually_all.2 fun i =>
    (continuous_realCorner i).continuousAt.eventually_const_lt (hx i)
  have h2 : Continuous fun x => ∑ i, lobachevsky (π * realCorner x i) :=
    continuous_finsetSum _ fun i _ =>
      lobachevsky_continuous.comp ((continuous_realCorner i).const_mul π)
  filter_upwards [h1, h2.continuousAt.eventually_const_lt hx'] with x' h3 h4
    using ⟨fun i => (h3 i).le, h4.le⟩

/-- The part with a large rate is convex. -/
theorem convex_highPart : Convex ℝ highPart := by
  intro x hx x' hx' a b ha hb hab
  have e : realCorner (a • x + b • x') = a • realCorner x + b • realCorner x' := by
    obtain rfl : b = 1 - a := by linarith
    ext i
    fin_cases i <;> simp [realCorner] <;> ring
  have h := concaveOn_sum_lobachevsky.convex_ge (47 / 40) ⟨⟨hx.1, sum_realCorner x⟩, hx.2⟩
    ⟨⟨hx'.1, sum_realCorner x'⟩, hx'.2⟩ ha hb hab
  rw [← e] at h
  exact ⟨h.1.1, h.2⟩

/-- **The saddle of a double twist knot** is above the part of the simplex with a large rate. -/
theorem IsCritical.exists_isSaddleAbove {w₁ w₂ : ℂ} (hw : IsCritical k l 1 1 w₁ w₂)
    (hv : π * (3 / 4) ≤ shapeValue w₁ + shapeValue w₂)
    (hy : ∑ i, (corner (simplexPoint w₁ w₂) i).im ^ 2 ≤ 1 / 50) :
    ∃ c, ∀ᶠ η in 𝓝[>] 0,
      IsSaddleAbove (fun z => simplexPotential k l z - 2 * π * I * (z 0 + z 1)) simplexDomain
        (shrunkSimplex η) highPart 0 (fun i => (simplexPoint w₁ w₂ i).im)
        (fun i => (simplexPoint w₁ w₂ i).re) c := by
  have hπ := Real.pi_pos
  set p := simplexPoint w₁ w₂ with hp
  have hpt : complexPoint (fun i => (p i).re) (fun i => (p i).im) = p := funext fun i => re_add_im _
  have hcorner : ∀ i, realCorner (fun i => (p i).re) i = (corner p i).re ∧
      cornerMap (fun i => (p i).im) i = (corner p i).im := fun i => by
    rw [← hpt, corner_complexPoint]
    simp
  have hmem := simplexPoint_mem hw.re_mem_fst hw.re_mem_snd
  have hx₀ : ∀ i, 0 < realCorner (fun i => (p i).re) i := fun i => by
    rw [(hcorner i).1]
    exact hmem i
  have hval := hw.re_simplexPotential
  obtain ⟨c, hc, hH⟩ := exists_hessian_bound
  refine ⟨π * c / 2, ?_⟩
  filter_upwards [eventually_highPart_subset, self_mem_nhdsWithin] with η hsub hη
  have hη : 0 < η := hη
  refine isSaddleAbove_of_convex isOpen_simplexDomain
    ((differentiableOn_simplexPotential k l).fun_sub (by fun_prop))
    (isCompact_shrunkSimplex hη.le) isCompact_highPart convex_highPart hsub
    (fun x hx => complexPoint_mem_simplexDomain (fun i => hη.trans_le (hx i)) _)
    (fun x hx s _ => complexPoint_mem_simplexDomain (realCorner_pos hx) _)
    (mem_interior_highPart hx₀ ?_) ?_ (by positivity) ?_ ?_
  · simp only [fun i => (hcorner i).1]
    exact hw.lt_sum_lobachevsky hv
  · rw [hpt]
    exact hw.fderiv_simplexPotential
  · intro x hx s hs u
    rw [re_iteratedDeriv_simplexPotential (complexPoint_mem_simplexDomain (realCorner_pos hx) _)]
    simp only [corner_complexPoint]
    have h1 : ∑ i, cornerMap (s • fun i => (p i).im) i ^ 2 ≤ 1 / 50 := by
      refine le_trans (sum_le_sum fun i _ => ?_) hy
      rw [cornerMap_smul, mul_pow, (hcorner i).2]
      exact mul_le_of_le_one_left (sq_nonneg _) (pow_le_one₀ hs.1 hs.2)
    have h2 := hH _ _ (realCorner_pos hx) (sum_realCorner x) hx.2 h1 _ (sum_cornerMap u)
    have h3 := mul_le_mul_of_nonneg_left (norm_sq_le_sum_cornerMap u) (mul_pos hπ hc).le
    linarith [mul_le_mul_of_nonneg_left h2 hπ.le]
  · intro x hx hxD
    have h := not_lt.1 fun h => hxD (mem_interior_highPart (fun i => hη.trans_le (hx i)) h)
    rw [re_simplexPotential_zero fun i => hη.trans_le (hx i), hpt]
    refine lt_of_mul_lt_mul_left ?_ hπ.le
    rw [hval, ← mul_assoc, mul_div_cancel₀ _ hπ.ne']
    linarith [Real.pi_gt_d2]

end KashaevVolumeConjecture.DoubleTwist

end
