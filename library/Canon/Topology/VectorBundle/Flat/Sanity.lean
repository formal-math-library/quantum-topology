import Canon.Topology.VectorBundle.Flat
import Mathlib.Analysis.Complex.Circle
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Topology.LocallyConstant.Basic

/-!
# Tests for flat vector bundle cores

Examples: the product bundle with one chart, a line bundle over `ℝ` whose two charts differ by
the constant factor `2`, and the Möbius line bundle over the circle, whose coordinate change is
`1` on the upper and `-1` on the lower half. Non-examples: two charts on a line bundle over `ℝ`
that differ by the factor `exp x`, and a near miss whose factor is constant on the negative half
line only. Properties: on each overlap the coordinate change is a locally constant map in
Mathlib's sense, it is constant on preconnected subsets, it takes invertible values, and it is
free off the overlap; flat cores pull back along continuous maps.
-/

namespace FlatVectorBundleCore.Sanity

open Filter Topology
open scoped Classical

noncomputable section

variable {R B F ι : Type*} [NontriviallyNormedField R] [TopologicalSpace B]
  [NormedAddCommGroup F] [NormedSpace R F]

/-! ### General properties -/

/-- The flatness law in Mathlib's vocabulary: restricted to the overlap of two charts, the
coordinate change of a flat core is a locally constant map. -/
theorem isLocallyConstant_coordChange (Z : FlatVectorBundleCore R B F ι) (i j : ι) :
    IsLocallyConstant fun x : ↥(Z.baseSet i ∩ Z.baseSet j) => Z.coordChange i j x := by
  rw [IsLocallyConstant.iff_eventually_eq]
  intro x
  exact (continuous_subtype_val.tendsto x).eventually
    (Z.eventually_coordChange_eq i j x x.2)

/-- A coordinate covering, given as a `VectorBundleCore`, underlies a flat core exactly when each
coordinate change restricts to a locally constant map on the overlap of its two charts. -/
theorem exists_toVectorBundleCore_eq_iff (Z : VectorBundleCore R B F ι) :
    (∃ Z' : FlatVectorBundleCore R B F ι, Z'.toVectorBundleCore = Z) ↔
      ∀ i j, IsLocallyConstant fun x : ↥(Z.baseSet i ∩ Z.baseSet j) => Z.coordChange i j x := by
  constructor
  · rintro ⟨Z', rfl⟩ i j
    exact isLocallyConstant_coordChange Z' i j
  · intro h
    refine ⟨{ Z with eventually_coordChange_eq := fun i j x hx => ?_ }, rfl⟩
    have hopen : IsOpen (Z.baseSet i ∩ Z.baseSet j) :=
      (Z.isOpen_baseSet i).inter (Z.isOpen_baseSet j)
    have h' := (IsLocallyConstant.iff_eventually_eq _).1 (h i j) ⟨x, hx⟩
    rw [← map_nhds_subtype_coe_eq_nhds hx (hopen.mem_nhds hx)]
    exact eventually_map.2 h'

/-- On a preconnected subset of the overlap of two charts, the coordinate change of a flat core
takes one value. -/
theorem coordChange_eq_of_isPreconnected (Z : FlatVectorBundleCore R B F ι) (i j : ι) {S : Set B}
    (hS : IsPreconnected S) (hsub : S ⊆ Z.baseSet i ∩ Z.baseSet j) {x y : B} (hx : x ∈ S)
    (hy : y ∈ S) : Z.coordChange i j x = Z.coordChange i j y := by
  have hpre : IsPreconnected ((fun s : ↥(Z.baseSet i ∩ Z.baseSet j) => (s : B)) ⁻¹' S) :=
    (Topology.IsInducing.subtypeVal.isPreconnected_image).1 <| by
      rwa [Subtype.image_preimage_coe, Set.inter_eq_right.2 hsub]
  exact (isLocallyConstant_coordChange Z i j).apply_eq_of_isPreconnected hpre
    (x := ⟨x, hsub hx⟩) (y := ⟨y, hsub hy⟩) hx hy

/-- On the overlap of two charts, the coordinate changes in the two directions are inverse to
each other, so the values of a coordinate change there are invertible. -/
theorem coordChange_comp_coordChange_symm (Z : FlatVectorBundleCore R B F ι) (i j : ι) {x : B}
    (hx : x ∈ Z.baseSet i ∩ Z.baseSet j) :
    (Z.coordChange i j x).comp (Z.coordChange j i x) = ContinuousLinearMap.id R F := by
  ext v
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply]
  rw [Z.coordChange_comp j i j x ⟨⟨hx.2, hx.1⟩, hx.2⟩ v, Z.coordChange_self j x hx.2 v]

/-- The coordinate change of a flat core as a map from the overlap of two charts into the group
of invertible continuous linear maps of the fibre: it is locally constant there too. -/
theorem exists_isLocallyConstant_equiv (Z : FlatVectorBundleCore R B F ι) (i j : ι) :
    ∃ g : ↥(Z.baseSet i ∩ Z.baseSet j) → F ≃L[R] F, IsLocallyConstant g ∧
      ∀ x, (g x : F →L[R] F) = Z.coordChange i j x := by
  have hinv : ∀ (a b : ι) (x : B), x ∈ Z.baseSet a ∩ Z.baseSet b → ∀ v,
      Z.coordChange a b x (Z.coordChange b a x v) = v := fun a b x hx v => by
    rw [Z.coordChange_comp b a b x ⟨⟨hx.2, hx.1⟩, hx.2⟩ v, Z.coordChange_self b x hx.2 v]
  refine ⟨fun x => ContinuousLinearEquiv.equivOfInverse (Z.coordChange i j x)
    (Z.coordChange j i x) (fun v => hinv j i x ⟨x.2.2, x.2.1⟩ v) (fun v => hinv i j x x.2 v),
    ?_, fun _ => rfl⟩
  rw [IsLocallyConstant.iff_eventually_eq]
  intro x
  filter_upwards [(IsLocallyConstant.iff_eventually_eq _).1
    (isLocallyConstant_coordChange Z i j) x] with y hy
  exact ContinuousLinearEquiv.coe_injective hy

/-- Flat cores pull back along continuous maps: the preimages of the charts, with the composed
coordinate changes, again form a flat core. -/
theorem exists_pullback {B' : Type*} [TopologicalSpace B'] (Z : FlatVectorBundleCore R B F ι)
    (f : C(B', B)) :
    ∃ Z' : FlatVectorBundleCore R B' F ι, (∀ i, Z'.baseSet i = f ⁻¹' Z.baseSet i) ∧
      ∀ i j x, Z'.coordChange i j x = Z.coordChange i j (f x) := by
  refine ⟨{ baseSet := fun i => f ⁻¹' Z.baseSet i
            isOpen_baseSet := fun i => (Z.isOpen_baseSet i).preimage f.continuous
            indexAt := fun x => Z.indexAt (f x)
            mem_baseSet_at := fun x => Z.mem_baseSet_at (f x)
            coordChange := fun i j x => Z.coordChange i j (f x)
            coordChange_self := fun i x hx v => Z.coordChange_self i (f x) hx v
            continuousOn_coordChange := fun i j =>
              (Z.continuousOn_coordChange i j).comp f.continuous.continuousOn fun _ hx => hx
            coordChange_comp := fun i j k x hx v => Z.coordChange_comp i j k (f x) hx v
            eventually_coordChange_eq := fun i j x hx =>
              (f.continuous.tendsto x).eventually (Z.eventually_coordChange_eq i j (f x) hx) },
    fun _ => rfl, fun _ _ _ => rfl⟩

/-! ### The product bundle -/

/-- The product bundle `B × F` with its single global chart. -/
def product (R B F : Type*) [NontriviallyNormedField R] [TopologicalSpace B]
    [NormedAddCommGroup F] [NormedSpace R F] : FlatVectorBundleCore R B F Unit where
  baseSet _ := Set.univ
  isOpen_baseSet _ := isOpen_univ
  indexAt _ := ()
  mem_baseSet_at _ := Set.mem_univ _
  coordChange _ _ _ := ContinuousLinearMap.id R F
  coordChange_self _ _ _ _ := rfl
  continuousOn_coordChange _ _ := continuousOn_const
  coordChange_comp _ _ _ _ _ _ := rfl
  eventually_coordChange_eq _ _ _ _ := Eventually.of_forall fun _ => rfl

/-- The single chart of the product bundle is the whole base, and its coordinate change is the
identity. -/
theorem product_baseSet_coordChange (x : B) :
    (product R B F).baseSet () = Set.univ ∧
      (product R B F).coordChange () () x = ContinuousLinearMap.id R F :=
  ⟨rfl, rfl⟩

/-! ### Two global charts on a line bundle over the real line -/

/-- The weight of a chart: `0` for `false` and `1` for `true`. -/
def weight (b : Bool) : ℝ := if b then 1 else 0

/-- Two global charts on the line bundle `ℝ × ℝ` over `ℝ`: passing from the chart `false` to
the chart `true` multiplies the fibre coordinate by `exp (f x)`, and passing back divides by
it. -/
def expCore (f : C(ℝ, ℝ)) : VectorBundleCore ℝ ℝ ℝ Bool where
  baseSet _ := Set.univ
  isOpen_baseSet _ := isOpen_univ
  indexAt _ := false
  mem_baseSet_at _ := Set.mem_univ _
  coordChange i j x := Real.exp ((weight j - weight i) * f x) • ContinuousLinearMap.id ℝ ℝ
  coordChange_self i x _ v := by simp
  continuousOn_coordChange i j := by
    have h : Continuous fun x : ℝ => Real.exp ((weight j - weight i) * f x) := by fun_prop
    exact (h.smul continuous_const).continuousOn
  coordChange_comp i j k x _ v := by
    simp only [FunLike.coe_smul, Pi.smul_apply, ContinuousLinearMap.id_apply,
      smul_eq_mul]
    rw [← mul_assoc, ← Real.exp_add]
    congr 2
    ring

/-- The coordinate change of `expCore f` from the chart `false` to the chart `true`. -/
theorem expCore_coordChange_false_true (f : C(ℝ, ℝ)) (x : ℝ) :
    (expCore f).coordChange false true x = Real.exp (f x) • ContinuousLinearMap.id ℝ ℝ := by
  simp [expCore, weight]

/-- The two charts of `expCore f` are the charts of a flat core exactly when `f` is constant:
over the connected base `ℝ`, a flat structure on two global charts forces a constant ratio. -/
theorem exists_toVectorBundleCore_eq_expCore_iff (f : C(ℝ, ℝ)) :
    (∃ Z : FlatVectorBundleCore ℝ ℝ ℝ Bool, Z.toVectorBundleCore = expCore f) ↔
      ∀ x y, f x = f y := by
  constructor
  · rintro ⟨Z, hZ⟩ x y
    have hconst := coordChange_eq_of_isPreconnected Z false true isPreconnected_univ
      (by rw [show Z.baseSet = (expCore f).baseSet from congrArg VectorBundleCore.baseSet hZ]
          exact fun _ _ => ⟨Set.mem_univ _, Set.mem_univ _⟩)
      (Set.mem_univ x) (Set.mem_univ y)
    rw [show Z.coordChange = (expCore f).coordChange from
      congrArg VectorBundleCore.coordChange hZ, expCore_coordChange_false_true,
      expCore_coordChange_false_true] at hconst
    have h1 := congrArg (fun g : ℝ →L[ℝ] ℝ => g 1) hconst
    simpa using h1
  · intro h
    refine ⟨{ expCore f with
      eventually_coordChange_eq := fun i j x _ => Eventually.of_forall fun y => ?_ }, rfl⟩
    change Real.exp ((weight j - weight i) * f y) • ContinuousLinearMap.id ℝ ℝ =
      Real.exp ((weight j - weight i) * f x) • ContinuousLinearMap.id ℝ ℝ
    rw [h y x]

/-- Two charts that differ by the factor `exp x` are not the charts of a flat core. -/
theorem not_exists_toVectorBundleCore_eq_expCore_id :
    ¬ ∃ Z : FlatVectorBundleCore ℝ ℝ ℝ Bool,
      Z.toVectorBundleCore = expCore (ContinuousMap.id ℝ) := by
  rw [exists_toVectorBundleCore_eq_expCore_iff]
  intro h
  exact zero_ne_one (h 0 1)

/-- The continuous function `x ↦ max x 0`: it vanishes on the negative half line and grows on
the positive one. -/
def ramp : C(ℝ, ℝ) := ⟨fun x => max x 0, by fun_prop⟩

/-- A near miss: the charts that differ by the factor `exp (max x 0)` satisfy the flatness law at
every negative point, and still they are not the charts of a flat core, since the law fails on
the positive half line. -/
theorem eventually_eq_and_not_exists_toVectorBundleCore_eq_expCore_ramp :
    (∀ x < 0, ∀ᶠ y in 𝓝 x,
      (expCore ramp).coordChange false true y = (expCore ramp).coordChange false true x) ∧
      ¬ ∃ Z : FlatVectorBundleCore ℝ ℝ ℝ Bool, Z.toVectorBundleCore = expCore ramp := by
  constructor
  · intro x hx
    filter_upwards [gt_mem_nhds hx] with y hy
    simp [expCore_coordChange_false_true, ramp, max_eq_right hx.le, max_eq_right hy.le]
  · rw [exists_toVectorBundleCore_eq_expCore_iff]
    intro h
    have h01 := h 0 1
    simp [ramp] at h01

/-- A flat core whose coordinate change is not an involution: two global charts on a line bundle
over `ℝ` that differ by the constant factor `2`. -/
theorem exists_coordChange_eq_two_smul_id :
    ∃ Z : FlatVectorBundleCore ℝ ℝ ℝ Bool, ∃ x ∈ Z.baseSet false ∩ Z.baseSet true,
      Z.coordChange false true x = (2 : ℝ) • ContinuousLinearMap.id ℝ ℝ := by
  obtain ⟨Z, hZ⟩ := (exists_toVectorBundleCore_eq_expCore_iff
    (ContinuousMap.const ℝ (Real.log 2))).2 fun _ _ => rfl
  refine ⟨Z, 0, ?_, ?_⟩
  · rw [show Z.baseSet = (expCore _).baseSet from congrArg VectorBundleCore.baseSet hZ]
    exact ⟨Set.mem_univ _, Set.mem_univ _⟩
  · rw [show Z.coordChange = (expCore _).coordChange from
      congrArg VectorBundleCore.coordChange hZ, expCore_coordChange_false_true]
    simp [Real.exp_log]

/-! ### Coordinate changes are free off the overlap -/

/-- Two half lines as charts of the product line bundle over `ℝ`: `false` over `(-∞, 1)` and
`true` over `(-1, ∞)`. Between distinct charts the coordinate change is the identity on the
overlap `(-1, 1)` and multiplication by `x` off it. -/
def halfLines : FlatVectorBundleCore ℝ ℝ ℝ Bool where
  baseSet b := if b then Set.Ioi (-1) else Set.Iio 1
  isOpen_baseSet b := by cases b <;> simp [isOpen_Ioi, isOpen_Iio]
  indexAt x := if x < 1 then false else true
  mem_baseSet_at x := by
    by_cases hx : x < 1
    · simp [hx]
    · simp only [hx, if_false, if_true, Set.mem_Ioi]
      linarith
  coordChange i j x := if i = j ∨ x ∈ Set.Ioo (-1 : ℝ) 1 then ContinuousLinearMap.id ℝ ℝ
    else x • ContinuousLinearMap.id ℝ ℝ
  coordChange_self i x _ v := by simp
  continuousOn_coordChange i j := by
    refine (continuousOn_const (c := ContinuousLinearMap.id ℝ ℝ)).congr fun x hx => ?_
    obtain ⟨hi, hj⟩ := hx
    by_cases hij : i = j
    · simp [hij]
    · have hx' : x ∈ Set.Ioo (-1 : ℝ) 1 := by cases i <;> cases j <;> simp_all
      simp [hx']
  coordChange_comp i j k x hx v := by
    obtain ⟨⟨hi, hj⟩, hk⟩ := hx
    by_cases h : x ∈ Set.Ioo (-1 : ℝ) 1
    · simp [h]
    · have e : ∀ a b : Bool, x ∈ (if a then Set.Ioi (-1) else Set.Iio 1) →
          x ∈ (if b then Set.Ioi (-1) else Set.Iio 1) → a = b := by
        intro a b ha hb
        cases a <;> cases b <;> simp only [Bool.false_eq_true, if_true, if_false, Set.mem_Iio,
          Set.mem_Ioi] at ha hb
        · rfl
        · exact absurd ⟨hb, ha⟩ h
        · exact absurd ⟨ha, hb⟩ h
        · rfl
      obtain rfl := e i j hi hj
      obtain rfl := e i k hi hk
      simp
  eventually_coordChange_eq i j x hx := by
    by_cases hij : i = j
    · exact Eventually.of_forall fun y => by simp [hij]
    · have hx' : x ∈ Set.Ioo (-1 : ℝ) 1 := by
        obtain ⟨hi, hj⟩ := hx
        cases i <;> cases j <;> simp_all
      filter_upwards [isOpen_Ioo.mem_nhds hx'] with y hy
      simp [hy, hx']

/-- The flatness law binds a coordinate change on the overlap of its two charts only: there is a
flat core with a point in one of the two charts, off the overlap, near which the coordinate
change is not constant. -/
theorem exists_not_eventually_coordChange_eq :
    ∃ Z : FlatVectorBundleCore ℝ ℝ ℝ Bool, ∃ x ∈ Z.baseSet true,
      ¬ ∀ᶠ y in 𝓝 x, Z.coordChange true false y = Z.coordChange true false x := by
  refine ⟨halfLines, 2, show (2 : ℝ) ∈ Set.Ioi (-1) by norm_num, fun h => ?_⟩
  have h2 : ∀ᶠ y in 𝓝 (2 : ℝ), y ∈ Set.Ioi (1 : ℝ) := isOpen_Ioi.mem_nhds (by norm_num)
  obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff.1 (h.and h2)
  have hdist : dist (2 + ε / 2) (2 : ℝ) < ε := by
    rw [Real.dist_eq, add_sub_cancel_left, abs_of_pos (half_pos hε)]
    exact half_lt_self hε
  obtain ⟨heq, -⟩ := hball hdist
  have hv := congrArg (fun g : ℝ →L[ℝ] ℝ => g 1) heq
  have h1 : ¬ ((-1 : ℝ) < 2 + ε / 2 ∧ 2 + ε / 2 < 1) := fun hh => by linarith [hh.2]
  simp [halfLines, h1] at hv
  linarith

/-! ### The Möbius line bundle over the circle -/

/-- A point of the circle other than `1` and `-1` has nonzero imaginary part. -/
theorem im_ne_zero_of_ne {z : Circle} (h1 : z ≠ 1) (h2 : z ≠ -1) : (z : ℂ).im ≠ 0 := by
  intro h
  have hn : (z : ℂ).re * (z : ℂ).re + (z : ℂ).im * (z : ℂ).im = 1 := by
    have := Circle.normSq_coe z
    rwa [Complex.normSq_apply] at this
  rw [h, mul_zero, add_zero] at hn
  rcases mul_self_eq_one_iff.1 hn with hr | hr
  · exact h1 (Circle.ext (Complex.ext (by simpa using hr) (by simpa using h)))
  · exact h2 (Circle.ext (Complex.ext (by simp [hr]) (by simp [h])))

/-- Near a point of the circle off the real axis, the sign of the imaginary part is constant. -/
theorem eventually_im_pos_iff {z : Circle} (hz : (z : ℂ).im ≠ 0) :
    ∀ᶠ w : Circle in 𝓝 z, (0 < (w : ℂ).im ↔ 0 < (z : ℂ).im) := by
  have hcont : Continuous fun w : Circle => (w : ℂ).im :=
    Complex.continuous_im.comp continuous_subtype_val
  rcases lt_or_gt_of_ne hz with h | h
  · filter_upwards [hcont.continuousAt.eventually (gt_mem_nhds h)] with w hw
    exact iff_of_false (not_lt.2 hw.le) (not_lt.2 h.le)
  · filter_upwards [hcont.continuousAt.eventually (lt_mem_nhds h)] with w hw
    exact iff_of_true hw h

/-- The Möbius line bundle over the circle: the chart `false` is the complement of `1`, the chart
`true` is the complement of `-1`, and between the two the coordinate change is the identity on
the upper half of the circle and `-1` on the lower half. -/
def mobius : FlatVectorBundleCore ℝ Circle ℝ Bool where
  baseSet b := if b then {z | z ≠ -1} else {z | z ≠ 1}
  isOpen_baseSet b := by cases b <;> simp [isOpen_ne]
  indexAt z := decide (z = 1)
  mem_baseSet_at z := by
    by_cases h : z = 1
    · subst h
      simpa using (Circle.neg_ne_self 1).symm
    · simp [h]
  coordChange i j z := if i = j ∨ 0 < (z : ℂ).im then ContinuousLinearMap.id ℝ ℝ
    else -ContinuousLinearMap.id ℝ ℝ
  coordChange_self i z _ v := by simp
  continuousOn_coordChange i j := by
    intro z hz
    by_cases hij : i = j
    · exact (continuousWithinAt_const (b := ContinuousLinearMap.id ℝ ℝ)).congr
        (fun w _ => by simp [hij]) (by simp [hij])
    · have hz' : (z : ℂ).im ≠ 0 := by
        obtain ⟨hi, hj⟩ := hz
        cases i <;> cases j <;> simp_all [im_ne_zero_of_ne]
      refine ContinuousAt.continuousWithinAt ?_
      refine (continuousAt_const (y := if i = j ∨ 0 < (z : ℂ).im then ContinuousLinearMap.id ℝ ℝ
        else -ContinuousLinearMap.id ℝ ℝ)).congr ?_
      filter_upwards [eventually_im_pos_iff hz'] with w hw
      simp [hw]
  coordChange_comp i j k z _ v := by
    by_cases h : 0 < (z : ℂ).im
    · simp [h]
    · cases i <;> cases j <;> cases k <;> simp [h]
  eventually_coordChange_eq i j z hz := by
    by_cases hij : i = j
    · exact Eventually.of_forall fun w => by simp [hij]
    · have hz' : (z : ℂ).im ≠ 0 := by
        obtain ⟨hi, hj⟩ := hz
        cases i <;> cases j <;> simp_all [im_ne_zero_of_ne]
      filter_upwards [eventually_im_pos_iff hz'] with w hw
      simp [hw]

/-- The two charts of the Möbius bundle are the complements of `1` and of `-1`. -/
theorem mobius_baseSet :
    mobius.baseSet false = {z | z ≠ 1} ∧ mobius.baseSet true = {z | z ≠ -1} :=
  ⟨rfl, rfl⟩

/-- On the upper half of the circle the two charts of the Möbius bundle agree. -/
theorem mobius_coordChange_of_im_pos {z : Circle} (hz : 0 < (z : ℂ).im) :
    mobius.coordChange false true z = ContinuousLinearMap.id ℝ ℝ := by
  simp [mobius, hz]

/-- On the lower half of the circle the two charts of the Möbius bundle differ by `-1`. -/
theorem mobius_coordChange_of_im_neg {z : Circle} (hz : (z : ℂ).im < 0) :
    mobius.coordChange false true z = -ContinuousLinearMap.id ℝ ℝ := by
  simp [mobius, not_lt.2 hz.le]

/-- The points `i` and `-i` of the circle. -/
def circleI : Circle := ⟨Complex.I, by simp [Submonoid.unitSphere]⟩

/-- Locally constant is not constant: there is a flat core, over the circle, with a coordinate
change that takes two values on the overlap of its charts. -/
theorem exists_coordChange_ne :
    ∃ Z : FlatVectorBundleCore ℝ Circle ℝ Bool, ∃ z ∈ Z.baseSet false ∩ Z.baseSet true,
      ∃ w ∈ Z.baseSet false ∩ Z.baseSet true,
        Z.coordChange false true z ≠ Z.coordChange false true w := by
  have hI : (circleI : ℂ).im = 1 := Complex.I_im
  have hI' : ((-circleI : Circle) : ℂ).im = -1 := by
    rw [Circle.coe_neg, Complex.neg_im, hI]
  have hmem : ∀ z : Circle, (z : ℂ).im ≠ 0 → z ∈ mobius.baseSet false ∩ mobius.baseSet true := by
    intro z hz
    refine ⟨fun h => hz ?_, fun h => hz ?_⟩
    · rw [h, Circle.coe_one, Complex.one_im]
    · rw [h, Circle.coe_neg, Circle.coe_one, Complex.neg_im, Complex.one_im, neg_zero]
  refine ⟨mobius, circleI, hmem _ (by rw [hI]; exact one_ne_zero), -circleI,
    hmem _ (by rw [hI']; norm_num), ?_⟩
  rw [mobius_coordChange_of_im_pos (by rw [hI]; exact one_pos),
    mobius_coordChange_of_im_neg (by rw [hI']; norm_num)]
  intro h
  have h1 := congrArg (fun g : ℝ →L[ℝ] ℝ => g 1) h
  norm_num at h1

end

end FlatVectorBundleCore.Sanity
