/-
A thickened pair of pants in space.
-/
import Canon.Lemmas.Manifold.OutwardOfNegative
import Canon.Lemmas.Manifold.SphereTangent
import Canon.Lemmas.Sutured.DiagramOfField.Frames
import Canon.Sutured.Models.ShellManifold

/-!
# A thickened pair of pants

The three circles of radius about `5` around the origin and about `1` around `± 2` are the walls.
Each wall `i` has a level `level i x`, affine in the squared horizontal distance from its centre
and positive only near its side of the plane, and `wall` turns the level into a height that
reaches one at the level `1 / 2`.  The points where the squared vertical coordinate and the three
heights add up to at most one form `Sutured.ThickPants`, a disc with two holes times an interval
with its edges rounded: a handlebody of genus two.

## Main results

* `Sutured.ThickPants.eq_of_level_pos`: the walls are apart.
* `Sutured.ThickPants.isBoundaryPoint_iff`: its boundary.
* `Sutured.ThickPants.isOutwardPointing_iff`: its outward vectors.
-/

open scoped Manifold ContDiff Topology
open Module Set Manifold Filter

noncomputable section

namespace Sutured

namespace ThickPants

open Shell (Space)

/-- The first coordinate of the centre of a wall. -/
def centre : Fin 3 → ℝ := ![0, 2, -2]

/-- The squared radius of a wall at level zero. -/
def base : Fin 3 → ℝ := ![16, 9 / 4, 9 / 4]

/-- The rate of the squared radius of a wall in its level. -/
def rate : Fin 3 → ℝ := ![20, -2, -2]

theorem rate_ne_zero (i : Fin 3) : rate i ≠ 0 := by
  fin_cases i <;> simp [rate]

/-- The squared horizontal distance from the centre of a wall. -/
def distSq (i : Fin 3) (x : Space) : ℝ := (x 0 - centre i) ^ 2 + x 1 ^ 2

/-- The level of a point at a wall. -/
def level (i : Fin 3) (x : Space) : ℝ := (distSq i x - base i) / rate i

theorem distSq_eq (i : Fin 3) (x : Space) : distSq i x = base i + rate i * level i x := by
  rw [level, mul_div_cancel₀ _ (rate_ne_zero i)]
  ring

theorem level_zero_eq (x : Space) : level 0 x = (x 0 ^ 2 + x 1 ^ 2 - 16) / 20 := by
  simp [level, distSq, centre, base, rate]

theorem level_one_eq (x : Space) : level 1 x = (9 / 4 - ((x 0 - 2) ^ 2 + x 1 ^ 2)) / 2 := by
  simp [level, distSq, centre, base, rate]
  ring

theorem level_two_eq (x : Space) : level 2 x = (9 / 4 - ((x 0 + 2) ^ 2 + x 1 ^ 2)) / 2 := by
  simp [level, distSq, centre, base, rate]
  ring

/-- At most one level is positive. -/
theorem eq_of_level_pos {i j : Fin 3} {x : Space} (hi : 0 < level i x) (hj : 0 < level j x) :
    i = j := by
  fin_cases i <;> fin_cases j <;>
    simp [level_zero_eq, level_one_eq, level_two_eq] at hi hj ⊢ <;> nlinarith

theorem level_nonpos_of_ne {i j : Fin 3} {x : Space} (hi : 0 < level i x) (h : j ≠ i) :
    level j x ≤ 0 :=
  not_lt.1 fun hj => h (eq_of_level_pos hj hi)

/-- The squared radii are positive up to the level one. -/
theorem base_add_rate_mul_pos (i : Fin 3) {l : ℝ} (h0 : 0 ≤ l) (h1 : l ≤ 1) :
    0 < base i + rate i * l := by
  fin_cases i <;> simp [base, rate] <;> linarith

theorem continuous_level (i : Fin 3) : Continuous (level i) := by
  unfold level distSq; fun_prop

theorem contDiff_level (i : Fin 3) : ContDiff ℝ ∞ (level i) := by
  have hc : ∀ k : Fin 3, ContDiff ℝ ∞ fun x : Space => x k := fun k =>
    (EuclideanSpace.proj k : Space →L[ℝ] ℝ).contDiff
  exact ((((hc 0).sub contDiff_const).pow 2).add ((hc 1).pow 2) |>.sub contDiff_const).div_const _

/-- The height of a wall at a level. -/
def wall (l : ℝ) : ℝ := Real.exp 2 * expNegInvGlue l

theorem wall_nonneg (l : ℝ) : 0 ≤ wall l :=
  mul_nonneg (Real.exp_pos 2).le (expNegInvGlue.nonneg l)

theorem wall_of_nonpos {l : ℝ} (h : l ≤ 0) : wall l = 0 := by
  rw [wall, expNegInvGlue.zero_of_nonpos h, mul_zero]

theorem wall_of_pos {l : ℝ} (h : 0 < l) : wall l = Real.exp (2 - l⁻¹) := by
  rw [wall, expNegInvGlue, if_neg (not_le.2 h), ← Real.exp_add, sub_eq_add_neg]

theorem wall_pos {l : ℝ} (h : 0 < l) : 0 < wall l := wall_of_pos h ▸ Real.exp_pos _

theorem wall_half : wall (1 / 2) = 1 := by
  rw [wall_of_pos (by norm_num)]
  norm_num

theorem monotone_wall : Monotone wall := fun _ _ h =>
  mul_le_mul_of_nonneg_left (expNegInvGlue.monotone h) (Real.exp_pos 2).le

theorem wall_lt_wall {l m : ℝ} (hl : l < m) (hm : 0 < m) : wall l < wall m := by
  rcases le_or_gt l 0 with h | h
  · rw [wall_of_nonpos h]
    exact wall_pos hm
  · rw [wall_of_pos h, wall_of_pos hm, Real.exp_lt_exp]
    have := inv_strictAnti₀ h hl
    linarith

theorem wall_lt_one {l : ℝ} (h : l < 1 / 2) : wall l < 1 :=
  wall_half ▸ wall_lt_wall h (by norm_num)

theorem le_half_of_wall_le_one {l : ℝ} (h : wall l ≤ 1) : l ≤ 1 / 2 := by
  by_contra hl
  push Not at hl
  exact absurd h (not_le.2 (wall_half ▸ wall_lt_wall hl (by linarith)))

theorem contDiff_wall : ContDiff ℝ ∞ wall := contDiff_const.mul expNegInvGlue.contDiff

/-- The derivative of the height of a wall. -/
theorem hasDerivAt_wall (l : ℝ) : HasDerivAt wall (wall l / l ^ 2) l := by
  have h := (expNegInvGlue.hasDerivAt_polynomial_eval_inv_mul 1 l).const_mul (Real.exp 2)
  simp only [Polynomial.eval_one, one_mul, sub_zero, mul_one, Polynomial.eval_pow,
    Polynomial.eval_X, Polynomial.derivative_one] at h
  refine h.congr_deriv ?_
  rw [wall, inv_pow]
  ring

/-- The function which is at most one on the thickened pants. -/
def total (x : Space) : ℝ := x 2 ^ 2 + ∑ i, wall (level i x)

/-- The function whose superlevel set is the thickened pants. -/
def gauge (x : Space) : ℝ := 1 - total x

/-- The points of the thickened pants in space. -/
def carrier : Set Space := {x | 0 ≤ gauge x}

theorem contDiff_gauge : ContDiff ℝ ∞ gauge :=
  contDiff_const.sub (((EuclideanSpace.proj (2 : Fin 3) : Space →L[ℝ] ℝ).contDiff.pow 2).add
    (ContDiff.sum fun i _ => contDiff_wall.comp (contDiff_level i)))

theorem continuous_gauge : Continuous gauge := contDiff_gauge.continuous

theorem sq_add_wall_le_total (i : Fin 3) (x : Space) :
    x 2 ^ 2 + wall (level i x) ≤ total x := by
  have := Finset.single_le_sum (f := fun j => wall (level j x)) (fun j _ => wall_nonneg _)
    (Finset.mem_univ i)
  unfold total
  linarith

theorem mem_carrier_iff {x : Space} : x ∈ carrier ↔ total x ≤ 1 :=
  show 0 ≤ 1 - total x ↔ _ from sub_nonneg

theorem level_le_half {x : Space} (hx : x ∈ carrier) (i : Fin 3) : level i x ≤ 1 / 2 :=
  le_half_of_wall_le_one (by
    nlinarith [sq_add_wall_le_total i x, mem_carrier_iff.1 hx, sq_nonneg (x 2)])

theorem sq_two_le_one {x : Space} (hx : x ∈ carrier) : x 2 ^ 2 ≤ 1 := by
  linarith [sq_add_wall_le_total 0 x, wall_nonneg (level 0 x), mem_carrier_iff.1 hx]

/-- At a wall only its own height counts. -/
theorem total_eq_of_level_pos {i : Fin 3} {x : Space} (hi : 0 < level i x) :
    total x = x 2 ^ 2 + wall (level i x) := by
  rw [total, Finset.sum_eq_single i (fun j _ h => wall_of_nonpos (level_nonpos_of_ne hi h))
    (fun h => absurd (Finset.mem_univ i) h)]

theorem total_eq_of_level_nonpos {x : Space} (h : ∀ i, level i x ≤ 0) : total x = x 2 ^ 2 := by
  rw [total, Finset.sum_eq_zero fun i _ => wall_of_nonpos (h i), add_zero]

theorem distSq_pos {x : Space} (hx : x ∈ carrier) {i : Fin 3} (hi : 0 ≤ level i x) :
    0 < distSq i x := by
  rw [distSq_eq]
  exact base_add_rate_mul_pos i hi ((level_le_half hx i).trans (by norm_num))

theorem isCompact_carrier : IsCompact carrier := by
  refine Metric.isCompact_of_isClosed_isBounded
    (isClosed_le continuous_const continuous_gauge) ?_
  refine (Metric.isBounded_closedBall (x := (0 : Space)) (r := 6)).subset fun x hx => ?_
  have h := level_le_half hx 0
  rw [level_zero_eq] at h
  rw [mem_closedBall_zero_iff, EuclideanSpace.norm_eq, Fin.sum_univ_three,
    Real.sqrt_le_left (by norm_num)]
  simp only [Real.norm_eq_abs, sq_abs]
  linarith [sq_two_le_one hx]

/-- The differential of the gauge. -/
theorem fderiv_gauge (x v : Space) : fderiv ℝ gauge x v = -(2 * x 2 * v 2 +
    ∑ i, wall (level i x) / level i x ^ 2 *
      (2 * ((x 0 - centre i) * v 0 + x 1 * v 1) / rate i)) := by
  have hc : ∀ k : Fin 3, HasDerivAt (fun s : ℝ => (x + s • v) k) (v k) 0 := fun k => by
    simpa using ((hasDerivAt_id (0 : ℝ)).mul_const (v k)).const_add (x k)
  have hl : ∀ i, HasDerivAt (fun s : ℝ => level i (x + s • v))
      (2 * ((x 0 - centre i) * v 0 + x 1 * v 1) / rate i) 0 := fun i => by
    refine (((((hc 0).sub_const (centre i)).pow 2).add ((hc 1).pow 2)).sub_const
      (base i) |>.div_const (rate i)).congr_deriv ?_
    simp
    ring
  have hs : HasDerivAt (fun s : ℝ => gauge (x + s • v)) (-(2 * x 2 * v 2 +
      ∑ i, wall (level i x) / level i x ^ 2 *
        (2 * ((x 0 - centre i) * v 0 + x 1 * v 1) / rate i))) 0 := by
    have hw : ∀ i ∈ (Finset.univ : Finset (Fin 3)),
        HasDerivAt (fun s : ℝ => wall (level i (x + s • v)))
          (wall (level i x) / level i x ^ 2 *
            (2 * ((x 0 - centre i) * v 0 + x 1 * v 1) / rate i)) 0 := fun i _ => by
      have h := (hasDerivAt_wall (level i (x + (0 : ℝ) • v))).comp (0 : ℝ) (hl i)
      simpa [Function.comp_def] using h
    have h := (((hc 2).pow 2).add (HasDerivAt.fun_sum hw)).const_sub 1
    refine h.congr_deriv ?_
    simp
  have hf : HasDerivAt (fun s : ℝ => gauge (x + s • v)) (fderiv ℝ gauge x v) 0 := by
    have hline : HasDerivAt (fun s : ℝ => x + s • v) v 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add x
    exact ((contDiff_gauge.differentiable (by simp) x).hasFDerivAt).comp_hasDerivAt_of_eq
      (0 : ℝ) hline (by simp)
  exact hf.unique hs

/-- The differential of the gauge at a wall. -/
theorem fderiv_gauge_of_level_pos {i : Fin 3} {x : Space} (hi : 0 < level i x) (v : Space) :
    fderiv ℝ gauge x v = -(2 * x 2 * v 2 + wall (level i x) / level i x ^ 2 *
      (2 * ((x 0 - centre i) * v 0 + x 1 * v 1) / rate i)) := by
  rw [fderiv_gauge, Finset.sum_eq_single i
    (fun j _ h => by rw [wall_of_nonpos (level_nonpos_of_ne hi h)]; simp)
    (fun h => absurd (Finset.mem_univ i) h)]

theorem exists_fderiv_gauge_ne_zero {x : Space} (hx : gauge x = 0) :
    ∃ v, fderiv ℝ gauge x v ≠ 0 := by
  by_cases h2 : x 2 = 0
  · obtain ⟨i, hi⟩ : ∃ i, 0 < level i x := by
      by_contra h
      push Not at h
      rw [gauge, total_eq_of_level_nonpos h, h2] at hx
      norm_num at hx
    refine ⟨!₂[x 0 - centre i, x 1, 0], ?_⟩
    have hd := distSq_pos (show x ∈ carrier from hx.symm.le) hi.le
    rw [fderiv_gauge_of_level_pos hi]
    simp only [distSq, sq] at hd
    simp only [neg_ne_zero]
    have hw := div_pos (wall_pos hi) (pow_pos hi 2)
    simpa [h2] using mul_ne_zero hw.ne' (div_ne_zero (mul_ne_zero two_ne_zero hd.ne')
      (rate_ne_zero i))
  · refine ⟨EuclideanSpace.single 2 1, ?_⟩
    rw [fderiv_gauge]
    simp [h2]

theorem regular (x : Space) (hx : gauge x = 0) :
    Function.Surjective (mfderiv (𝓡 3) 𝓘(ℝ, ℝ) gauge x) := by
  rw [mfderiv_eq_fderiv]
  show Function.Surjective (fun v => (fderiv ℝ gauge x v : ℝ))
  obtain ⟨v, hv⟩ := exists_fderiv_gauge_ne_zero hx
  intro (r : ℝ)
  refine ⟨(r / fderiv ℝ gauge x v) • v, ?_⟩
  show fderiv ℝ gauge x ((r / fderiv ℝ gauge x v) • v) = r
  rw [map_smul, smul_eq_mul, div_mul_cancel₀ _ hv]

end ThickPants

/-- The disc with two holes times an interval, its edges rounded. -/
def ThickPants : Type := ThickPants.carrier

namespace ThickPants

open Shell (Space)

theorem mem_interior_of_pos {x : Space} (hx : 0 < gauge x) : x ∈ interior carrier :=
  mem_interior.2 ⟨{y | 0 < gauge y}, fun y (hy : 0 < gauge y) => (le_of_lt hy : 0 ≤ gauge y),
    isOpen_lt continuous_const continuous_gauge, hx⟩

theorem exists_chart (x : carrier) :
    ∃ c : SubdomainChart 3 carrier, (x : Space) ∈ c.toFlat.source := by
  rcases (show 0 ≤ gauge x from x.2).lt_or_eq with h | h
  · exact SubdomainChart.exists_of_mem_interior (mem_interior_of_pos h)
  · exact (exists_subdomainChart_superlevel (m := 2) contDiff_gauge.contMDiff
      (fun _ => Iff.rfl) regular h.symm).imp fun c hc => hc.1

instance : TopologicalSpace ThickPants := inferInstanceAs (TopologicalSpace carrier)

instance : T2Space ThickPants := inferInstanceAs (T2Space carrier)

instance : SecondCountableTopology ThickPants :=
  inferInstanceAs (SecondCountableTopology carrier)

instance instChartedSpace : ChartedSpace (EuclideanHalfSpace 3) ThickPants :=
  SubdomainChart.chartedSpace exists_chart

instance : IsManifold (𝓡∂ 3) ∞ ThickPants := SubdomainChart.isManifold exists_chart

instance : CompactSpace ThickPants := isCompact_iff_compactSpace.1 isCompact_carrier

/-- The point of space underlying a point of the thickened pants. -/
def val (p : ThickPants) : Space := Subtype.val p

/-- The point of the thickened pants given by a point of space in them. -/
def mk (x : Space) (hx : x ∈ carrier) : ThickPants := ⟨x, hx⟩

@[simp]
theorem val_mk (x : Space) (hx : x ∈ carrier) : (mk x hx).val = x := rfl

theorem ext {p q : ThickPants} (h : p.val = q.val) : p = q := Subtype.ext h

theorem val_mem (p : ThickPants) : p.val ∈ carrier := p.2

theorem isEmbedding_val : Topology.IsEmbedding val := Topology.IsEmbedding.subtypeVal

theorem continuous_val : Continuous val := continuous_subtype_val

theorem contMDiff_val : ContMDiff (𝓡∂ 3) 𝓘(ℝ, Space) ∞ val :=
  SubdomainChart.contMDiff_val exists_chart

theorem bijective_mfderiv_val (p : ThickPants) :
    Function.Bijective (mfderiv (𝓡∂ 3) (𝓡 3) val p) :=
  SubdomainChart.bijective_mfderiv_val exists_chart p

theorem bijective_mvfderiv_val (p : ThickPants) :
    Function.Bijective (mvfderiv (𝓡∂ 3) val p) := bijective_mfderiv_val p

/-- A map into the thickened pants is smooth when it is smooth into space. -/
theorem contMDiff_mk {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*}
    [TopologicalSpace H] {J : ModelWithCorners ℝ E H} {X : Type*} [TopologicalSpace X]
    [ChartedSpace H X] {f : X → ThickPants} (hf : ContMDiff J 𝓘(ℝ, Space) ∞ fun x => (f x).val) :
    ContMDiff J (𝓡∂ 3) ∞ f :=
  fun x => SubdomainChart.contMDiffWithinAt_of_comp_val exists_chart (hf x)

/-- The boundary is the zero set of the gauge. -/
theorem isBoundaryPoint_iff (p : ThickPants) :
    (𝓡∂ 3).IsBoundaryPoint p ↔ gauge p.val = 0 := by
  rcases (show 0 ≤ gauge p.val from p.2).lt_or_eq with h | h
  · refine iff_of_false (fun hb => ?_) h.ne'
    exact ((𝓡∂ 3).isInteriorPoint_iff_not_isBoundaryPoint p).1
      (SubdomainChart.isInteriorPoint_of_mem_interior exists_chart (mem_interior_of_pos h)) hb
  · obtain ⟨c, hcp, hc⟩ := exists_subdomainChart_superlevel (m := 2) contDiff_gauge.contMDiff
      (fun _ => Iff.rfl) regular h.symm
    refine (SubdomainChart.isBoundaryPoint_iff exists_chart c p hcp).trans ?_
    show c.toFlat p.val 0 = 0 ↔ _
    exact iff_of_eq (congrArg (· = 0) (hc _ hcp))

theorem mem_boundary_iff (p : ThickPants) :
    p ∈ (𝓡∂ 3).boundary ThickPants ↔ total p.val = 1 := by
  refine (isBoundaryPoint_iff p).trans ?_
  rw [gauge, sub_eq_zero, eq_comm]

/-- The orientation of space. -/
def orientation : Manifold.Orientation (𝓡∂ 3) ThickPants :=
  (Manifold.Orientation.euclidean 3).comap val (contMDiff_val.of_le (by simp))
    bijective_mfderiv_val

/-- Outward vectors are those in whose direction the gauge decreases. -/
theorem isOutwardPointing_iff {p : ThickPants} (hp : gauge p.val = 0)
    (v : TangentSpace (𝓡∂ 3) p) :
    IsOutwardPointing (𝓡∂ 3) p v ↔ fderiv ℝ gauge p.val (mvfderiv (𝓡∂ 3) val p v) < 0 := by
  have hg : MDifferentiableAt 𝓘(ℝ, Space) 𝓘(ℝ, ℝ) gauge p.val :=
    (contDiff_gauge.contMDiff p.val).mdifferentiableAt (by simp)
  have hval : MDifferentiableAt (𝓡∂ 3) 𝓘(ℝ, Space) val p :=
    (contMDiff_val p).mdifferentiableAt (by simp)
  have happ : ∀ u : TangentSpace (𝓡∂ 3) p,
      @id ℝ (mfderiv (𝓡∂ 3) 𝓘(ℝ, ℝ) (gauge ∘ val) p u) =
        fderiv ℝ gauge p.val (mvfderiv (𝓡∂ 3) val p u) := fun u => by
    rw [mfderiv_comp p hg hval, mfderiv_eq_fderiv]
    rfl
  have hne : mfderiv (𝓡∂ 3) 𝓘(ℝ, ℝ) (gauge ∘ val) p ≠ 0 := fun h => by
    have hs := regular p.val hp
    rw [mfderiv_eq_fderiv] at hs
    obtain ⟨u, hu⟩ := hs (1 : ℝ)
    obtain ⟨u', rfl⟩ := (bijective_mvfderiv_val p).2 u
    have h1 := happ u'
    rw [h] at h1
    exact one_ne_zero (α := ℝ) (hu.symm.trans h1.symm)
  rw [isOutwardPointing_iff_mfderiv_neg (f := gauge ∘ val) ((isBoundaryPoint_iff p).2 hp)
    (hg.comp p hval) (fun x => hp.le.trans x.2) hne, happ]

/-- Three tangent vectors make a positive frame when their images in space have positive
determinant. -/
theorem isPositiveFrame_of_det_pos {p : ThickPants} (v : Fin 3 → TangentSpace (𝓡∂ 3) p)
    (h : 0 < spaceDet fun i => mvfderiv (𝓡∂ 3) val p (v i)) :
    IsPositiveFrame orientation p v := by
  have hli := ((EuclideanSpace.basisFun (Fin 3) ℝ).toBasis.is_basis_iff_det.2
    (isUnit_iff_ne_zero.2 h.ne')).1
  have : Nonempty (Fin (finrank ℝ Space)) := ⟨Fin.cast finrank_euclideanSpace_fin.symm 0⟩
  let b : Basis (Fin (finrank ℝ Space)) ℝ (TangentSpace (𝓡∂ 3) p) :=
    basisOfLinearIndependentOfCardEqFinrank
      ((LinearIndependent.of_comp (mvfderiv (𝓡∂ 3) val p).toLinearMap hli).comp
        (Fin.cast finrank_euclideanSpace_fin) (Fin.cast_injective _))
      (Fintype.card_fin _)
  have hb : ∀ i, b i = v (Fin.cast finrank_euclideanSpace_fin i) := fun i =>
    congrFun (coe_basisOfLinearIndependentOfCardEqFinrank _ _) i
  refine ⟨b, hb, ?_⟩
  obtain ⟨A, hA, hAo⟩ :=
    Manifold.Orientation.preserves_comap (Manifold.Orientation.euclidean 3) val
      (contMDiff_val.of_le (by simp)) bijective_mfderiv_val p
  have hAo' : _root_.Orientation.map (Fin (finrank ℝ Space)) A (orientation.toFun p) =
      (Manifold.Orientation.euclidean 3).toFun p.val :=
    (Manifold.Orientation.reindex_finCongr_self _ _).symm.trans hAo
  obtain ⟨bE, hbE1, hbE2⟩ : ∃ bE : Basis (Fin (finrank ℝ Space)) ℝ Space,
      (∀ k, bE k = A (b k)) ∧
        bE.orientation = _root_.Orientation.map (Fin (finrank ℝ Space)) A b.orientation :=
    ⟨b.map A, fun k => Basis.map_apply _ _ _, Basis.orientation_map _ _⟩
  have hdet : spaceDet (fun i => mvfderiv (𝓡∂ 3) val p (v i)) =
      (Matrix.of fun a c : Fin 3 =>
        bE (finCongr (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := 3)).symm c) a).det := by
    rw [spaceDet, Basis.det_apply]
    congr 1
    ext a c
    rw [Basis.toMatrix_apply, Matrix.of_apply, hbE1, hA, hb]
    rfl
  rw [hdet, ← Manifold.orientation_eq_euclidean_iff bE p.val] at h
  exact (_root_.Orientation.map (Fin (finrank ℝ Space)) A).injective
    ((hbE2.symm.trans h).trans hAo'.symm)

/-- The velocity of a curve, seen in space. -/
theorem mvfderiv_val_velocity {c : ℝ → ThickPants} {s₀ : ℝ} {p : ThickPants} (hc0 : c s₀ = p)
    (hc : MDifferentiableAt 𝓘(ℝ, ℝ) (𝓡∂ 3) c s₀) {w : Space}
    (hw : HasDerivAt (fun s => (c s).val) w s₀) :
    mvfderiv (𝓡∂ 3) val p (mfderiv 𝓘(ℝ, ℝ) (𝓡∂ 3) c s₀ (1 : ℝ)) = w := by
  have h1 := mvfderiv_comp_mfderiv ((contMDiff_val (c s₀)).mdifferentiableAt (by simp)) hc
  have h2 : mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, Space) (val ∘ c) s₀ = fderiv ℝ (val ∘ c) s₀ := mfderiv_eq_fderiv
  have h3 := congrArg (fun L => L (1 : ℝ)) h1
  simp only [mvfderiv] at h3
  rw [hc0] at h3
  refine h3.symm.trans ?_
  rw [h2]
  exact congrArg (fun L : ℝ →L[ℝ] _ => L 1) hw.hasFDerivAt.fderiv |>.trans (by simp)

end ThickPants

end Sutured
