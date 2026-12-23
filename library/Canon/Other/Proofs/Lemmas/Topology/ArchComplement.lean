import Canon.Other.Proofs.Lemmas.Topology.FirstCohomologyExtension
import Canon.Other.Proofs.Lemmas.Topology.GluedCohomology
import Canon.Other.Proofs.Lemmas.Topology.TubeClassExtension
import Mathlib.Topology.Homotopy.Contractible

/-!
# The complement of arches in a product with the interval

In the product of a space with the interval, take away vertical lines and, over finitely many
disjoint open planes off the lines, one arch each, standing on the bottom. Away from the half
discs under the arches everything moves up to the top, and about each arch the complement shrinks
to a small circle round it. So a homomorphism on first homology is known from the top and from
these circles.

## Main definitions

* `Canon.Arch.height`, `Canon.Arch.obstacle`, `Canon.Arch.circle`.

## Main results

* `Canon.Arch.hom_ext`
-/

noncomputable section

open Set Function Topology Canon.Manifold.CollarGluing
open scoped unitInterval

namespace Canon.Arch

private abbrev E2 := EuclideanSpace ℝ (Fin 2)

/-- The height of an arch over `b`, non-negative on `[-1, 1]`. -/
def height (b : ℝ) : ℝ := (1 - b ^ 2) / 2

lemma height_le_half (b : ℝ) : height b ≤ 1 / 2 := by
  have := sq_nonneg b
  rw [height]; linarith

lemma abs_le_one_of_height_nonneg {b : ℝ} (h : 0 ≤ height b) : |b| ≤ 1 := by
  rw [← sq_le_one_iff_abs_le_one]
  rw [height] at h
  linarith

/-- An arch over the plane: `a = 0` and the height is that of the arch over `b`. -/
def curve : Set (E2 × I) := {p | p.1 0 = 0 ∧ (p.2 : ℝ) = height (p.1 1)}

/-- The half disc under the arch. -/
def shadow : Set (E2 × I) := {p | p.1 0 = 0 ∧ (p.2 : ℝ) ≤ height (p.1 1)}

lemma curve_subset_shadow : curve ⊆ shadow := fun _ h ↦ ⟨h.1, h.2.le⟩

lemma continuous_height : Continuous height := by
  unfold height; fun_prop

lemma isCompact_shadow : IsCompact shadow := by
  refine ((isCompact_closedBall (0 : E2) 1).prod isCompact_univ).of_isClosed_subset ?_ ?_
  · exact (isClosed_eq (by fun_prop) continuous_const).inter
      (isClosed_le (by fun_prop : Continuous fun p : E2 × I ↦ (p.2 : ℝ))
        (continuous_height.comp (by fun_prop : Continuous fun p : E2 × I ↦ p.1 1)))
  · rintro p ⟨h0, h⟩
    refine ⟨mem_closedBall_zero_iff.2 ?_, trivial⟩
    have h1 := (sq_le_one_iff_abs_le_one _).2
      (abs_le_one_of_height_nonneg (p.2.2.1.trans h))
    rw [← sq_le_sq₀ (norm_nonneg _) zero_le_one, EuclideanSpace.real_norm_sq_eq,
      Fin.sum_univ_two, h0]
    simpa using h1

/-- Moving up, as a homotopy to the top. -/
def rise {X : Type*} (t : I) (p : X × I) : X × I :=
  (p.1, Set.projIcc 0 1 zero_le_one ((p.2 : ℝ) + (t : ℝ) * (1 - (p.2 : ℝ))))

lemma coe_rise {X : Type*} (t : I) (p : X × I) :
    ((rise t p).2 : ℝ) = (p.2 : ℝ) + (t : ℝ) * (1 - (p.2 : ℝ)) := by
  rw [rise, Set.projIcc_of_mem]
  exact ⟨by nlinarith [t.2.1, p.2.2.1, p.2.2.2], by nlinarith [t.2.2, p.2.2.1, p.2.2.2]⟩

lemma le_rise {X : Type*} (t : I) (p : X × I) : (p.2 : ℝ) ≤ ((rise t p).2 : ℝ) := by
  rw [coe_rise]
  nlinarith [t.2.1, p.2.2.2]

lemma rise_zero {X : Type*} (p : X × I) : rise 0 p = p :=
  Prod.ext rfl (Subtype.ext (by simp [coe_rise]))

lemma rise_one {X : Type*} (p : X × I) : rise 1 p = (p.1, 1) :=
  Prod.ext rfl (Subtype.ext (by simp [coe_rise]))

lemma rise_notMem_shadow (t : I) {p : E2 × I} (h : p ∉ shadow) : rise t p ∉ shadow :=
  fun h' ↦ h ⟨h'.1, (le_rise t p).trans h'.2⟩

variable {X : Type} [TopologicalSpace X] (P : Set X) {n : ℕ} (κ : Fin n → E2 → X)

/-- An arch planted over the plane `κ i`. -/
def planted (i : Fin n) : E2 × I → X × I := Prod.map (κ i) id

/-- The vertical lines and the arches. -/
def obstacle : Set (X × I) := P ×ˢ univ ∪ ⋃ i, planted κ i '' curve

/-- The radius of the circle round an arch. -/
def radius : ℝ := 1 / 6

/-- The place of the circle round an arch, across the middle of the plane. -/
def circlePoint (z : Circle) : E2 × I :=
  (!₂[radius * (z : ℂ).re, 0],
    Set.projIcc 0 1 zero_le_one (1 / 2 - radius * (z : ℂ).im))

lemma coe_circlePoint (z : Circle) :
    ((circlePoint z).2 : ℝ) = 1 / 2 - radius * (z : ℂ).im := by
  rw [circlePoint, Set.projIcc_of_mem]
  have := abs_le.1 ((Complex.abs_im_le_norm (z : ℂ)).trans_eq (Circle.norm_coe z))
  simp only [radius]
  constructor <;> linarith

lemma continuous_circlePoint : Continuous circlePoint := by
  unfold circlePoint; fun_prop

lemma circlePoint_notMem_curve (z : Circle) : circlePoint z ∉ curve := fun ⟨h0, h⟩ ↦ by
  have h1 := Circle.normSq_coe z
  rw [Complex.normSq_apply] at h1
  rw [coe_circlePoint] at h
  simp [circlePoint, height, radius] at h0 h
  simp [h0, h] at h1

variable {P κ} (hκ : ∀ i, IsOpenEmbedding (κ i)) (hP : ∀ i, Disjoint (range (κ i)) P)
  (hd : Pairwise fun i j ↦ Disjoint (range (κ i)) (range (κ j)))

include hκ in
lemma isOpenEmbedding_planted (i : Fin n) : IsOpenEmbedding (planted κ i) :=
  (hκ i).prodMap IsOpenEmbedding.id

include hκ hP hd in
lemma planted_mem_obstacle {i : Fin n} {p : E2 × I} :
    planted κ i p ∈ obstacle P κ ↔ p ∈ curve := by
  refine ⟨?_, fun h ↦ .inr (mem_iUnion.2 ⟨i, p, h, rfl⟩)⟩
  rintro (⟨h, -⟩ | h)
  · exact absurd h ((hP i).notMem_of_mem_left ⟨p.1, rfl⟩)
  · obtain ⟨j, q, hq, e⟩ := mem_iUnion.1 h
    obtain rfl : i = j := by
      by_contra hne
      exact (hd hne).notMem_of_mem_left ⟨p.1, rfl⟩ ⟨q.1, congrArg Prod.fst e⟩
    exact (isOpenEmbedding_planted hκ i).injective e ▸ hq

include hκ hP hd in
lemma planted_circlePoint_notMem (i : Fin n) (z : Circle) :
    planted κ i (circlePoint z) ∉ obstacle P κ := fun h ↦
  circlePoint_notMem_curve z ((planted_mem_obstacle hκ hP hd).1 h)

/-- The circle round an arch, in the complement. -/
def circle (i : Fin n) : C(Circle, ↥(obstacle P κ)ᶜ) :=
  ⟨fun z ↦ ⟨planted κ i (circlePoint z), planted_circlePoint_notMem hκ hP hd i z⟩,
    ((isOpenEmbedding_planted hκ i).continuous.comp continuous_circlePoint).subtype_mk _⟩

/-- The complement of the lines and of the half discs under the arches outside `J`. -/
def shaded (J : Finset (Fin n)) : Set ↥(obstacle P κ)ᶜ :=
  {p | ∀ j ∉ J, (p : X × I) ∉ planted κ j '' shadow}

include hκ in
lemma isOpen_shaded [T2Space X] (J : Finset (Fin n)) : IsOpen (shaded (P := P) (κ := κ) J) := by
  rw [show shaded (P := P) (κ := κ) J =
      Subtype.val ⁻¹' (⋃ j, ⋃ (_ : j ∉ J), planted κ j '' shadow)ᶜ by
    ext p; simp [shaded]]
  exact (isClosed_iUnion_of_finite fun j ↦ isClosed_iUnion_of_finite fun _ ↦
    (isCompact_shadow.image
      (isOpenEmbedding_planted hκ j).continuous).isClosed).isOpen_compl.preimage
      continuous_subtype_val

section Plane

/-- The arch subtracted from the height, the positive part scaled to the middle of the plane as
`b` is sent there. -/
def shear (t : I) (p : E2 × I) : E2 × I :=
  let b := p.1 1
  let b' := (1 - (t : ℝ)) * b
  let q := (p.2 : ℝ) - height b
  (!₂[p.1 0, b'], Set.projIcc 0 1 zero_le_one
    (height b' + (max q 0 * ((1 - height b') / (1 - height b)) + min q 0)))

lemma continuous_shear : Continuous fun q : I × (E2 × I) ↦ shear q.1 q.2 := by
  have hh := continuous_height
  have hr : Continuous fun q : I × (E2 × I) ↦
      (1 - height ((1 - (q.1 : ℝ)) * q.2.1 1)) / (1 - height (q.2.1 1)) :=
    Continuous.div (by fun_prop) (by fun_prop) fun q ↦ by
      linarith [height_le_half (q.2.1 1)]
  unfold shear
  simp only []
  fun_prop

lemma shear_spec (t : I) (p : E2 × I) :
    (shear t p).1 0 = p.1 0 ∧ (shear t p).1 1 = (1 - (t : ℝ)) * p.1 1 ∧
      ((shear t p).2 : ℝ) - height ((1 - (t : ℝ)) * p.1 1) =
        max ((p.2 : ℝ) - height (p.1 1)) 0 *
            ((1 - height ((1 - (t : ℝ)) * p.1 1)) / (1 - height (p.1 1))) +
          min ((p.2 : ℝ) - height (p.1 1)) 0 := by
  set b := p.1 1
  set b' := (1 - (t : ℝ)) * b
  set q := (p.2 : ℝ) - height b with hq
  have hb : height b ≤ height b' := by
    have h1 : b' ^ 2 ≤ b ^ 2 := by
      rw [mul_pow]
      exact mul_le_of_le_one_left (sq_nonneg b)
        (by nlinarith [t.2.1, t.2.2])
    simp only [height]; linarith
  have hpos : 0 < 1 - height b := by have := height_le_half b; linarith
  have hpos' : 0 ≤ 1 - height b' := by have := height_le_half b'; linarith
  have hmem : height b' + (max q 0 * ((1 - height b') / (1 - height b)) + min q 0) ∈ I := by
    rcases le_total 0 q with h | h
    · rw [max_eq_left h, min_eq_right h, add_zero]
      have hq1 : q * ((1 - height b') / (1 - height b)) ≤ 1 - height b' := by
        rw [← mul_div_assoc, div_le_iff₀ hpos]
        nlinarith [p.2.2.2]
      have hq0 : 0 ≤ q * ((1 - height b') / (1 - height b)) :=
        mul_nonneg h (div_nonneg hpos' hpos.le)
      refine ⟨?_, by linarith⟩
      have hnum : -height b' * (1 - height b) ≤ q * (1 - height b') := by
        nlinarith [p.2.2.1]
      have := (le_div_iff₀ hpos).2 hnum
      rw [mul_div_assoc] at this
      linarith
    · rw [max_eq_right h, min_eq_left h, zero_mul, zero_add]
      exact ⟨by linarith [p.2.2.1], by linarith [height_le_half b']⟩
  refine ⟨by simp [shear], by simp [shear, b', b], ?_⟩
  rw [shear, Set.projIcc_of_mem _ hmem]
  simp [b', b, q]

lemma shear_notMem_curve (t : I) {p : E2 × I} (h : p ∉ curve) : shear t p ∉ curve := by
  obtain ⟨h0, h1, h2⟩ := shear_spec t p
  rintro ⟨e0, e⟩
  rw [h1] at e
  rw [e, sub_self] at h2
  have hr : 0 < (1 - height ((1 - (t : ℝ)) * p.1 1)) / (1 - height (p.1 1)) :=
    div_pos (by linarith [height_le_half ((1 - (t : ℝ)) * p.1 1)])
      (by linarith [height_le_half (p.1 1)])
  refine h ⟨h0 ▸ e0, ?_⟩
  rcases le_total 0 ((p.2 : ℝ) - height (p.1 1)) with hq | hq
  · rw [max_eq_left hq, min_eq_right hq, add_zero] at h2
    linarith [(mul_eq_zero.1 h2.symm).resolve_right hr.ne']
  · rw [max_eq_right hq, min_eq_left hq, zero_mul, zero_add] at h2
    linarith

lemma shear_zero (p : E2 × I) : shear 0 p = p := by
  obtain ⟨h0, h1, h2⟩ := shear_spec 0 p
  have hb : ((1 : ℝ) - ((0 : I) : ℝ)) * p.1 1 = p.1 1 := by simp
  rw [hb] at h1 h2
  rw [div_self (by linarith [height_le_half (p.1 1)] : (1 : ℝ) - height (p.1 1) ≠ 0), mul_one,
    max_add_min, add_zero, sub_left_inj] at h2
  refine Prod.ext ?_ (Subtype.ext h2)
  ext i; fin_cases i <;> assumption

/-- The middle slice scaled towards the circle round the arch. -/
def shrink (t : I) (p : ↥curveᶜ) : E2 × I :=
  let a := p.1.1 0
  let q := (p.1.2 : ℝ) - 1 / 2
  let c := (1 - (t : ℝ)) + (t : ℝ) * radius / Real.sqrt (a ^ 2 + q ^ 2)
  (!₂[c * a, 0], Set.projIcc 0 1 zero_le_one (1 / 2 + c * q))

lemma middle_sq_pos {p : ↥curveᶜ} (h1 : p.1.1 1 = 0) :
    0 < p.1.1 0 ^ 2 + ((p.1.2 : ℝ) - 1 / 2) ^ 2 := by
  refine lt_of_le_of_ne (by positivity) fun h ↦ p.2 ?_
  have h' := (add_eq_zero_iff_of_nonneg (sq_nonneg _) (sq_nonneg _)).1 h.symm
  exact ⟨pow_eq_zero_iff two_ne_zero |>.1 h'.1, by
    rw [h1, height]; linarith [pow_eq_zero_iff two_ne_zero |>.1 h'.2]⟩

lemma coe_shrink (t : I) {p : ↥curveᶜ} (h1 : p.1.1 1 = 0) :
    ∃ c : ℝ, 0 < c ∧
      c = (1 - (t : ℝ)) + (t : ℝ) * radius /
        Real.sqrt (p.1.1 0 ^ 2 + ((p.1.2 : ℝ) - 1 / 2) ^ 2) ∧
      (shrink t p).1 0 = c * p.1.1 0 ∧ (shrink t p).1 1 = 0 ∧
        ((shrink t p).2 : ℝ) = 1 / 2 + c * ((p.1.2 : ℝ) - 1 / 2) := by
  set q := (p.1.2 : ℝ) - 1 / 2 with hq
  set N := Real.sqrt (p.1.1 0 ^ 2 + q ^ 2)
  have hN : 0 < N := Real.sqrt_pos.2 (middle_sq_pos h1)
  have hqN : |q| ≤ N := Real.abs_le_sqrt (by nlinarith [sq_nonneg (p.1.1 0)])
  set c := (1 - (t : ℝ)) + (t : ℝ) * radius / N
  have hc : 0 < c := by
    rcases t.2.1.eq_or_lt with h | h
    · simp [c, ← h]
    · have : 0 < (t : ℝ) * radius / N := div_pos (mul_pos h (by norm_num [radius])) hN
      have := t.2.2
      simp only [c]; linarith
  refine ⟨c, hc, rfl, by simp [shrink, c, N, q], by simp [shrink], ?_⟩
  have hq2 : |q| ≤ 1 / 2 := abs_le.2 ⟨by linarith [p.1.2.2.1], by linarith [p.1.2.2.2]⟩
  have hb : |c * q| ≤ 1 / 2 := by
    rw [abs_mul, abs_of_pos hc]
    have h2 : (t : ℝ) * radius / N * |q| ≤ (t : ℝ) * radius := by
      rw [div_mul_eq_mul_div, div_le_iff₀ hN]
      exact mul_le_mul_of_nonneg_left hqN (mul_nonneg t.2.1 (by norm_num [radius]))
    have := mul_le_mul_of_nonneg_left hq2 (sub_nonneg.2 t.2.2)
    simp only [c, radius] at *
    nlinarith [t.2.1]
  have hb' := abs_le.1 hb
  simp only [c, N, q] at hb'
  rw [shrink, Set.projIcc_of_mem]
  exact ⟨by linarith [hb'.1], by linarith [hb'.2]⟩

lemma shrink_notMem_curve (t : I) {p : ↥curveᶜ} (h1 : p.1.1 1 = 0) : shrink t p ∉ curve := by
  obtain ⟨c, hc, -, e0, e1, e2⟩ := coe_shrink t h1
  rintro ⟨h0, h⟩
  rw [e1, e2, height] at h
  rw [e0] at h0
  refine p.2 ⟨(mul_eq_zero.1 h0).resolve_left hc.ne', ?_⟩
  have : c * ((p.1.2 : ℝ) - 1 / 2) = 0 := by linarith
  rw [h1, height]
  linarith [(mul_eq_zero.1 this).resolve_left hc.ne']

/-- The middle slice of the complement of an arch. -/
def middle : C(↥curveᶜ, ↥curveᶜ) :=
  ⟨fun p ↦ ⟨shear 1 p, shear_notMem_curve 1 p.2⟩,
    (continuous_shear.comp (continuous_const.prodMk continuous_subtype_val)).subtype_mk _⟩

lemma middle_one (p : ↥curveᶜ) : (middle p).1.1 1 = 0 := by
  simp [middle, shear]

/-- The circle, in the complement of one arch. -/
def planeCircle : C(Circle, ↥curveᶜ) :=
  ⟨fun z ↦ ⟨circlePoint z, circlePoint_notMem_curve z⟩, continuous_circlePoint.subtype_mk _⟩

/-- The direction from the middle of the arch, the height reversed. -/
def direction : C(↥curveᶜ, Circle) :=
  ⟨fun p ↦
    let v : ℂ := ⟨(middle p).1.1 0, 1 / 2 - ((middle p).1.2 : ℝ)⟩
    ⟨(‖v‖⁻¹ : ℝ) • v, mem_sphere_zero_iff_norm.2 (norm_smul_inv_norm (fun h ↦ by
      have h0 := congrArg Complex.re h
      have h2 := congrArg Complex.im h
      refine (middle p).2 ⟨h0, ?_⟩
      rw [middle_one, height]
      change 1 / 2 - ((middle p).1.2 : ℝ) = 0 at h2
      linarith))⟩, by
    have hv : Continuous fun p : ↥curveᶜ ↦
        (⟨(middle p).1.1 0, 1 / 2 - ((middle p).1.2 : ℝ)⟩ : ℂ) :=
      Complex.equivRealProdCLM.symm.continuous.comp
        (((by fun_prop : Continuous fun q : E2 × I ↦ q.1 0).comp
          (continuous_subtype_val.comp middle.continuous)).prodMk
        ((by fun_prop : Continuous fun q : E2 × I ↦ 1 / 2 - (q.2 : ℝ)).comp
          (continuous_subtype_val.comp middle.continuous)))
    refine ((hv.norm.inv₀ fun p h ↦ ?_).smul hv).subtype_mk _
    have h0 := congrArg Complex.re (norm_eq_zero.1 h)
    have h2 := congrArg Complex.im (norm_eq_zero.1 h)
    refine (middle p).2 ⟨h0, ?_⟩
    rw [middle_one, height]
    change 1 / 2 - ((middle p).1.2 : ℝ) = 0 at h2
    linarith⟩

lemma coe_direction (p : ↥curveᶜ) :
    (direction p : ℂ) = (‖(⟨(middle p).1.1 0, 1 / 2 - ((middle p).1.2 : ℝ)⟩ : ℂ)‖⁻¹ : ℝ) •
      (⟨(middle p).1.1 0, 1 / 2 - ((middle p).1.2 : ℝ)⟩ : ℂ) := rfl

/-- The complement of an arch shrinks to the circle round it. -/
theorem id_homotopic_planeCircle :
    (ContinuousMap.id ↥curveᶜ).Homotopic (planeCircle.comp direction) := by
  have h₁ : (ContinuousMap.id ↥curveᶜ).Homotopic middle := ⟨{
    toFun := fun q ↦ ⟨shear q.1 q.2, shear_notMem_curve q.1 q.2.2⟩
    continuous_toFun := (continuous_shear.comp
      (continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd))).subtype_mk _
    map_zero_left := fun p ↦ Subtype.ext (shear_zero p.1)
    map_one_left := fun _ ↦ rfl }⟩
  refine h₁.trans ⟨{
    toFun := fun q ↦ ⟨shrink q.1 (middle q.2), shrink_notMem_curve q.1 (middle_one q.2)⟩
    continuous_toFun := ?_
    map_zero_left := fun p ↦ Subtype.ext ?_
    map_one_left := fun p ↦ Subtype.ext ?_ }⟩
  · have hm : Continuous fun q : I × ↥curveᶜ ↦ ((middle q.2).1 : E2 × I) :=
      continuous_subtype_val.comp (middle.continuous.comp continuous_snd)
    have ha : Continuous fun q : I × ↥curveᶜ ↦ (middle q.2).1.1 0 :=
      (by fun_prop : Continuous fun x : E2 × I ↦ x.1 0).comp hm
    have hs : Continuous fun q : I × ↥curveᶜ ↦ ((middle q.2).1.2 : ℝ) :=
      (by fun_prop : Continuous fun x : E2 × I ↦ (x.2 : ℝ)).comp hm
    have hr : Continuous fun q : I × ↥curveᶜ ↦ (q.1 : ℝ) * radius /
        Real.sqrt ((middle q.2).1.1 0 ^ 2 + (((middle q.2).1.2 : ℝ) - 1 / 2) ^ 2) :=
      Continuous.div (by fun_prop) (by fun_prop) fun q ↦
        (Real.sqrt_pos.2 (middle_sq_pos (middle_one q.2))).ne'
    refine Continuous.subtype_mk ?_ _
    unfold shrink
    simp only []
    fun_prop
  · obtain ⟨c, -, hc, e0, e1, e2⟩ := coe_shrink 0 (middle_one p)
    rw [Set.Icc.coe_zero, sub_zero, zero_mul, zero_div, add_zero] at hc
    rw [hc, one_mul] at e0 e2
    refine Prod.ext ?_ (Subtype.ext (e2.trans (by ring)))
    ext i; fin_cases i
    exacts [e0, e1.trans (middle_one p).symm]
  · obtain ⟨c, -, hc, e0, e1, e2⟩ := coe_shrink 1 (middle_one p)
    rw [Set.Icc.coe_one, sub_self, zero_add, one_mul] at hc
    have hn : ‖(⟨(middle p).1.1 0, 1 / 2 - ((middle p).1.2 : ℝ)⟩ : ℂ)‖ =
        Real.sqrt ((middle p).1.1 0 ^ 2 + (((middle p).1.2 : ℝ) - 1 / 2) ^ 2) := by
      rw [Complex.norm_def, Complex.normSq_apply]
      congr 1; ring
    have hd : (direction p : ℂ) =
        (Real.sqrt ((middle p).1.1 0 ^ 2 + (((middle p).1.2 : ℝ) - 1 / 2) ^ 2))⁻¹ •
          (⟨(middle p).1.1 0, 1 / 2 - ((middle p).1.2 : ℝ)⟩ : ℂ) := by
      rw [← hn]; exact coe_direction p
    refine Prod.ext ?_ (Subtype.ext (e2.trans ?_))
    · ext i; fin_cases i
      · refine e0.trans ?_
        simp [planeCircle, circlePoint, hd, hc]
        ring
      · exact e1.trans (by simp [planeCircle, circlePoint])
    · show _ = ((circlePoint (direction p)).2 : ℝ)
      rw [coe_circlePoint]
      simp [hd, hc]
      ring

/-- The complement of the half disc is contractible. -/
instance contractibleSpace_compl_shadow : ContractibleSpace ↥shadowᶜ := by
  rw [contractible_iff_id_nullhomotopic]
  have htop : ∀ x : E2, (x, (1 : I)) ∉ shadow := fun x h ↦ by
    have h1 := h.2
    change (1 : ℝ) ≤ height (x 1) at h1
    linarith [height_le_half (x 1)]
  refine ⟨⟨(0, 1), htop 0⟩, ContinuousMap.Homotopic.trans
    (g := ⟨fun p ↦ ⟨(p.1.1, 1), htop _⟩, by fun_prop⟩) ⟨{
    toFun := fun q ↦ ⟨rise q.1 q.2.1, rise_notMem_shadow q.1 q.2.2⟩
    continuous_toFun := (by unfold rise; fun_prop)
    map_zero_left := fun p ↦ Subtype.ext (rise_zero p.1)
    map_one_left := fun p ↦ Subtype.ext (rise_one p.1) }⟩ ⟨{
    toFun := fun q ↦ ⟨((1 - (q.1 : ℝ)) • q.2.1.1, 1), htop _⟩
    continuous_toFun := by fun_prop
    map_zero_left := fun p ↦ Subtype.ext (by simp)
    map_one_left := fun p ↦ Subtype.ext (by simp) }⟩⟩

end Plane

variable [T2Space X]

include hκ hP hd in
/-- A homomorphism on the first homology of the complement of lines and arches is known from the
top and from the circles round the arches. -/
theorem hom_ext {A : Type} [AddCommGroup A] {w w' : singularHomology 1 ↥(obstacle P κ)ᶜ →+ A}
    (top : C(↥Pᶜ, ↥(obstacle P κ)ᶜ)) (hval : ∀ x, (top x : X × I) = ((x : X), 1))
    (htop : ∀ z, w (singularHomologyMap 1 top z) = w' (singularHomologyMap 1 top z))
    (hcircle : ∀ i, w (loopHomologyClass (circle hκ hP hd i)) =
      w' (loopHomologyClass (circle hκ hP hd i))) : w = w' := by
  classical
  suffices h : ∀ (J : Finset (Fin n)) z,
      w (singularHomologyMap 1 (subtypeInclusion (shaded J)) z) =
        w' (singularHomologyMap 1 (subtypeInclusion (shaded J)) z) by
    refine singularHomology_hom_ext (U := shaded Finset.univ) (V := shaded Finset.univ)
      (isOpen_shaded hκ _) (isOpen_shaded hκ _)
      (Set.eq_univ_of_forall fun p ↦ .inl fun j hj ↦ absurd (Finset.mem_univ j) hj)
      (fun y hy _ ↦ ?_) (h _) (h _)
    let e : C(↥(shaded (P := P) (κ := κ) Finset.univ),
        ↥(shaded (P := P) (κ := κ) Finset.univ ∩ shaded Finset.univ)) :=
      ⟨fun p ↦ ⟨p.1, p.2, p.2⟩, continuous_subtype_val.subtype_mk _⟩
    have := congrArg (reducedMap e 0) hy
    rw [← reducedMap_comp, map_zero, show e.comp (ContinuousMap.inclusion inter_subset_left) =
      ContinuousMap.id _ from rfl, reducedMap_id] at this
    simpa using this
  intro J
  induction J using Finset.induction_on with
  | empty =>
    intro z
    have hrise : ∀ (t : I) (p : ↥(shaded (P := P) (κ := κ) ∅)),
        rise t (p.1 : X × I) ∉ obstacle P κ := by
      rintro t p (⟨h, -⟩ | h)
      · exact p.1.2 (.inl ⟨h, trivial⟩)
      · obtain ⟨j, q, hq, e⟩ := mem_iUnion.1 h
        refine p.2 j (by simp) ⟨(q.1, (p.1 : X × I).2), ⟨hq.1, ?_⟩, 
          Prod.ext (show κ j q.1 = _ from congrArg Prod.fst e) rfl⟩
        exact ((le_rise t (p.1 : X × I)).trans_eq
            (congrArg (fun x : X × I ↦ (x.2 : ℝ)) e).symm).trans hq.2.le
    let π : C(↥(shaded (P := P) (κ := κ) ∅), ↥Pᶜ) :=
      ⟨fun p ↦ ⟨(p.1 : X × I).1, fun h ↦ p.1.2 (.inl ⟨h, trivial⟩)⟩, by fun_prop⟩
    have hh : (subtypeInclusion (shaded (P := P) (κ := κ) ∅)).Homotopic (top.comp π) := ⟨{
      toFun := fun q ↦ ⟨rise q.1 (q.2.1 : X × I), hrise q.1 q.2⟩
      continuous_toFun := (by unfold rise; fun_prop)
      map_zero_left := fun p ↦ Subtype.ext (rise_zero _)
      map_one_left := fun p ↦ Subtype.ext ((rise_one _).trans (hval (π p)).symm) }⟩
    rw [singularHomologyMap_eq_of_homotopic hh, singularHomologyMap_comp]
    exact htop _
  | insert j J hj ih =>
    set Y : Set ↥(obstacle P κ)ᶜ := shaded (insert j J)
    intro z
    let U : Set ↥Y := Subtype.val ⁻¹' shaded J
    let V : Set ↥Y := {p | (p.1 : X × I) ∈ range (planted κ j)}
    have hin : ∀ p ∈ (planted κ j) ⁻¹' (obstacle P κ)ᶜ, ∀ (h : planted κ j p ∈ (obstacle P κ)ᶜ),
        (⟨planted κ j p, h⟩ : ↥(obstacle P κ)ᶜ) ∈ Y := by
      rintro p - h k hk ⟨q, -, e⟩
      have hne : j ≠ k := fun e ↦ hk (e ▸ Finset.mem_insert_self j J)
      exact (hd hne).notMem_of_mem_left ⟨p.1, rfl⟩ ⟨q.1, congrArg Prod.fst e⟩
    have hmem : ∀ p : E2 × I, p ∉ curve → planted κ j p ∈ (obstacle P κ)ᶜ :=
      fun p hp h ↦ hp ((planted_mem_obstacle hκ hP hd).1 h)
    let ι : C(↥curveᶜ, ↥Y) := ⟨fun p ↦ ⟨⟨planted κ j p.1, hmem _ p.2⟩,
      hin _ (hmem _ p.2) _⟩, by
        have := (isOpenEmbedding_planted hκ j).continuous
        fun_prop⟩
    have hι : IsEmbedding ι := IsEmbedding.of_comp ι.continuous
      (continuous_subtype_val.comp continuous_subtype_val)
      ((isOpenEmbedding_planted hκ j).isEmbedding.comp IsEmbedding.subtypeVal)
    have hrange : range ι = V := by
      ext p
      refine ⟨?_, fun ⟨q, hq⟩ ↦ ⟨⟨q, fun h ↦ p.1.2 (hq ▸ (planted_mem_obstacle hκ hP hd).2 h)⟩,
        Subtype.ext (Subtype.ext hq)⟩⟩
      rintro ⟨q, rfl⟩
      exact ⟨q.1, rfl⟩
    let e : ↥curveᶜ ≃ₜ ↥V := hι.toHomeomorph.trans (Homeomorph.setCongr hrange)
    have hUV : ContractibleSpace ↥(U ∩ V) := by
      have hsub : ∀ q : ↥curveᶜ, q.1 ∈ shadowᶜ ↔ ι q ∈ U := fun q ↦ by
        refine ⟨fun h k hk ⟨a, ha, e'⟩ ↦ ?_, fun h h' ↦ h j hj ⟨q.1, h', rfl⟩⟩
        by_cases hjk : j = k
        · subst hjk
          rw [(isOpenEmbedding_planted hκ j).injective e'] at ha
          exact h ha
        · exact (hd hjk).notMem_of_mem_left ⟨q.1.1, rfl⟩ ⟨a.1, congrArg Prod.fst e'⟩
      let g : ↥shadowᶜ → ↥Y := fun q ↦ ι ⟨q.1, fun h ↦ q.2 (curve_subset_shadow h)⟩
      have hg : IsEmbedding g := hι.comp (IsEmbedding.of_comp (by fun_prop)
        continuous_subtype_val IsEmbedding.subtypeVal)
      have hr : range g = U ∩ V := by
        ext p
        constructor
        · rintro ⟨q, rfl⟩
          exact ⟨(hsub _).1 q.2, hrange ▸ ⟨_, rfl⟩⟩
        · rintro ⟨hU, hV⟩
          obtain ⟨q, rfl⟩ := hrange.symm ▸ hV
          exact ⟨⟨q.1, (hsub q).2 hU⟩, rfl⟩
      exact (hg.toHomeomorph.trans (Homeomorph.setCongr hr)).symm.contractibleSpace
    have hcover : U ∪ V = univ := eq_univ_of_forall fun p ↦ by
      by_cases h : (p.1 : X × I) ∈ planted κ j '' shadow
      · obtain ⟨q, -, hq⟩ := h
        exact .inr ⟨q, hq⟩
      · refine .inl fun k hk ↦ ?_
        by_cases hkj : k = j
        · exact hkj ▸ h
        · exact p.2 k (by simp [hk, hkj])
    have hsubs := subsingleton_reducedHomology_of_contractible (X := ↥(U ∩ V)) (n := 0)
    refine DFunLike.congr_fun (singularHomology_hom_ext
      (w := w.comp (singularHomologyMap 1 (subtypeInclusion Y)))
      (w' := w'.comp (singularHomologyMap 1 (subtypeInclusion Y)))
      ((isOpen_shaded hκ J).preimage continuous_subtype_val)
      ((isOpenEmbedding_planted hκ j).isOpen_range.preimage
        (continuous_subtype_val.comp continuous_subtype_val))
      hcover (fun _ _ _ ↦ @Subsingleton.elim _ hsubs _ _) (fun x ↦ ?_) fun x ↦ ?_) z
    · let f : C(↥U, ↥(shaded (P := P) (κ := κ) J)) :=
        ⟨fun p ↦ ⟨p.1.1, p.2⟩, by fun_prop⟩
      simp only [AddMonoidHom.comp_apply, ← singularHomologyMap_comp]
      rw [show (subtypeInclusion Y).comp (subtypeInclusion U) = (subtypeInclusion _).comp f from
        rfl, singularHomologyMap_comp]
      exact ih _
    · have hx : x = singularHomologyMap 1 (e : C(↥curveᶜ, ↥V))
          (singularHomologyMap 1 (e.symm : C(↥V, ↥curveᶜ)) x) := by
        rw [← singularHomologyMap_comp, Homeomorph.toContinuousMap_comp_symm,
          singularHomologyMap_id]
      rw [hx]
      simp only [AddMonoidHom.comp_apply, ← singularHomologyMap_comp]
      have hh : ((subtypeInclusion Y).comp ((subtypeInclusion V).comp
          (e : C(↥curveᶜ, ↥V)))).Homotopic
          ((circle hκ hP hd j).comp direction) :=
        (ContinuousMap.Homotopic.refl ((subtypeInclusion Y).comp
          ((subtypeInclusion V).comp (e : C(↥curveᶜ, ↥V))))).comp id_homotopic_planeCircle
      simp only [singularHomologyMap_comp]
      generalize singularHomologyMap 1 (e.symm : C(↥V, ↥curveᶜ)) x = y
      simp only [← singularHomologyMap_comp]
      erw [singularHomologyMap_eq_of_homotopic hh y]
      rw [singularHomologyMap_comp]
      obtain ⟨m, hm⟩ := exists_eq_zsmul_loopHomologyClass_id (singularHomologyMap 1 direction y)
      rw [hm, map_zsmul, singularHomologyMap_loopHomologyClass, map_zsmul, map_zsmul]
      exact congrArg (m • ·) (hcircle j)

end Canon.Arch

end
