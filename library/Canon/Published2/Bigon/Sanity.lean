/-
Tests for bigons between curves.
-/
import Canon.Published2.Bigon
import Mathlib.Analysis.Convex.Contractible
import Mathlib.Analysis.LocallyConvex.WithSeminorms
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Topology.Homotopy.Lifting

/-!
# Tests for bigons

Two crossing circles in the plane, and a circle with a line, form bigons; on the torus two curves
that cross twice in the same direction have none, and neither have curves with fewer than two common
points.  First properties: corners, symmetry, images under embeddings, and the relation of the two
notions.
-/

namespace Published2.Bigon.Sanity

open Topology Set

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] {A B D : Set X}

/-! ### First properties -/

/-- The corners of a bigon are two different common points of the curves. -/
theorem exists_corners (h : IsBigon A B D) : ∃ p ∈ A ∩ B ∩ D, ∃ q ∈ A ∩ B ∩ D, p ≠ q := by
  obtain ⟨f, hf, rfl, h⟩ := h
  have h₁ := h ⟨1, by simp⟩ (by simp)
  have h₂ := h ⟨-1, by simp⟩ (by simp)
  refine ⟨f ⟨1, by simp⟩, ⟨⟨h₁.1 (by simp), h₁.2 (by simp)⟩, mem_range_self _⟩,
    f ⟨-1, by simp⟩, ⟨⟨h₂.1 (by simp), h₂.2 (by simp)⟩, mem_range_self _⟩, fun h => ?_⟩
  have h₃ : (1 : ℂ) = -1 := congrArg Subtype.val (hf.injective h)
  norm_num at h₃

/-- Curves with at most one common point have no bigon. -/
theorem not_isBigon_of_subsingleton (h : (A ∩ B).Subsingleton) : ¬ IsBigon A B D := fun hD => by
  obtain ⟨p, hp, q, hq, hpq⟩ := exists_corners hD
  exact hpq (h hp.1 hq.1)

/-- Two curves that form a bigon have one on which they meet in the two corners only. -/
theorem exists_isBigon_of_formBigon (h : FormBigon A B) :
    ∃ D, IsBigon A B D ∧ (A ∩ B ∩ D).ncard = 2 := by
  obtain ⟨f, hf, h⟩ := h
  refine ⟨range f, ⟨f, hf, rfl, fun z h₁ => ⟨fun h₂ => (h z).1.2 ⟨h₁, h₂⟩,
    fun h₂ => (h z).2.2 ⟨h₁, h₂⟩⟩⟩, ?_⟩
  have h₁ : A ∩ B ∩ range f = {f ⟨1, by simp⟩, f ⟨-1, by simp⟩} := by
    ext x
    constructor
    · rintro ⟨⟨h₁, h₂⟩, z, rfl⟩
      have h₄ : (z : ℂ).im = 0 := le_antisymm ((h z).2.1 h₂).2 ((h z).1.1 h₁).2
      have h₅ : (z : ℂ) = ((z : ℂ).re : ℂ) := Complex.ext rfl (by simpa using h₄)
      have h₆ : |(z : ℂ).re| = 1 := by
        have := ((h z).1.1 h₁).1
        rwa [h₅, Complex.norm_real, Real.norm_eq_abs] at this
      rcases eq_or_eq_neg_of_abs_eq h₆ with h₇ | h₇
      · exact Or.inl (congrArg f (Subtype.ext (by rw [h₅, h₇]; simp)))
      · exact Or.inr (congrArg f (Subtype.ext (by rw [h₅, h₇]; simp)))
    · rintro (rfl | rfl) <;> simp [h]
  rw [h₁, ncard_pair]
  intro h
  have h₃ : (1 : ℂ) = -1 := congrArg Subtype.val (hf.injective h)
  norm_num at h₃

/-- The two curves of a bigon play the same role. -/
theorem isBigon_comm : IsBigon A B D ↔ IsBigon B A D := by
  have hc (z : Metric.closedBall (0 : ℂ) 1) : starRingEnd ℂ z ∈ Metric.closedBall (0 : ℂ) 1 := by
    have := z.2
    simp only [mem_closedBall_zero_iff, RCLike.norm_conj] at this ⊢
    exact this
  let c : Metric.closedBall (0 : ℂ) 1 ≃ₜ Metric.closedBall (0 : ℂ) 1 :=
    { toFun := fun z => ⟨starRingEnd ℂ z, hc z⟩
      invFun := fun z => ⟨starRingEnd ℂ z, hc z⟩
      left_inv := fun z => by simp
      right_inv := fun z => by simp
      continuous_toFun := by fun_prop
      continuous_invFun := by fun_prop }
  have h (A B : Set X) (hD : IsBigon A B D) : IsBigon B A D := by
    obtain ⟨f, hf, hD, h⟩ := hD
    refine ⟨f ∘ c, hf.comp c.isEmbedding, by rw [c.surjective.range_comp, hD], fun z h₁ => ?_⟩
    have h₂ := h (c z) (by simpa [c] using h₁)
    exact ⟨fun h₃ => h₂.2 (by simpa [c] using h₃), fun h₃ => h₂.1 (by simpa [c] using h₃)⟩
  exact ⟨h A B, h B A⟩

/-- An embedding of surfaces carries curves that form a bigon to curves that form one. -/
theorem formBigon_image {e : X → Y} (he : IsEmbedding e) (h : FormBigon A B) :
    FormBigon (e '' A) (e '' B) := by
  obtain ⟨f, hf, h⟩ := h
  exact ⟨e ∘ f, he.comp hf, fun z => ⟨(he.injective.mem_set_image).trans (h z).1,
    (he.injective.mem_set_image).trans (h z).2⟩⟩

/-! ### The disc itself -/

/-- On the closed disc the two halves of the boundary circle form a bigon. -/
theorem formBigon_disc : FormBigon {z : Metric.closedBall (0 : ℂ) 1 | ‖(z : ℂ)‖ = 1 ∧ 0 ≤ (z : ℂ).im}
    {z | ‖(z : ℂ)‖ = 1 ∧ (z : ℂ).im ≤ 0} :=
  ⟨id, .id, fun _ => ⟨Iff.rfl, Iff.rfl⟩⟩

/-- The closed disc is a bigon between the two halves of its boundary circle. -/
theorem isBigon_disc : IsBigon {z : Metric.closedBall (0 : ℂ) 1 | ‖(z : ℂ)‖ = 1 ∧ 0 ≤ (z : ℂ).im}
    {z | ‖(z : ℂ)‖ = 1 ∧ (z : ℂ).im ≤ 0} univ :=
  ⟨id, .id, range_id, fun _ h => ⟨fun h₁ => ⟨h, h₁⟩, fun h₁ => ⟨h, h₁⟩⟩⟩

/-! ### The region between two graphs -/

/-- The region between the graphs of two functions on `[-1, 1]` that agree at the ends only is an
embedded disc, and a curve that meets it in the upper graph forms a bigon with a curve that meets
it in the lower graph. -/
theorem formBigon_of_graphs {A B : Set ℂ} {g h : ℝ → ℝ} (hg : ContinuousOn g (Icc (-1) 1))
    (hh : ContinuousOn h (Icc (-1) 1)) (hlt : ∀ x ∈ Ioo (-1 : ℝ) 1, h x < g x)
    (h₁ : h 1 = g 1) (h₂ : h (-1) = g (-1))
    (hA : ∀ x ∈ Icc (-1 : ℝ) 1, ∀ y ∈ Icc (h x) (g x), ((⟨x, y⟩ : ℂ) ∈ A ↔ y = g x))
    (hB : ∀ x ∈ Icc (-1 : ℝ) 1, ∀ y ∈ Icc (h x) (g x), ((⟨x, y⟩ : ℂ) ∈ B ↔ y = h x)) :
    FormBigon A B := by
  -- the half height of the disc over `x`, and the relative height of a point
  let s : ℝ → ℝ := fun x => √(1 - x ^ 2)
  let u : Metric.closedBall (0 : ℂ) 1 → ℝ := fun z => (z : ℂ).im / s (z : ℂ).re
  let d : ℝ → ℝ := fun x => g x - h x
  have hn (z : Metric.closedBall (0 : ℂ) 1) : ‖(z : ℂ)‖ ^ 2 = (z : ℂ).re ^ 2 + (z : ℂ).im ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply, sq, sq]
  have hsq (z : Metric.closedBall (0 : ℂ) 1) : (z : ℂ).re ^ 2 + (z : ℂ).im ^ 2 ≤ 1 := by
    rw [← hn]
    exact pow_le_one₀ (norm_nonneg _) (mem_closedBall_zero_iff.1 z.2)
  have hx (z : Metric.closedBall (0 : ℂ) 1) : (z : ℂ).re ∈ Icc (-1 : ℝ) 1 :=
    abs_le.1 ((sq_le_one_iff_abs_le_one _).1 (by nlinarith [hsq z, sq_nonneg (z : ℂ).im]))
  have hs (z : Metric.closedBall (0 : ℂ) 1) : |(z : ℂ).im| ≤ s (z : ℂ).re :=
    Real.abs_le_sqrt (by linarith [hsq z])
  have hu (z : Metric.closedBall (0 : ℂ) 1) : |u z| ≤ 1 := by
    rw [abs_div, abs_of_nonneg (Real.sqrt_nonneg _)]
    exact div_le_one_of_le₀ (hs z) (Real.sqrt_nonneg _)
  have hd₀ {x : ℝ} (hx : x ∈ Icc (-1 : ℝ) 1) : 0 ≤ d x ∧ (d x = 0 ↔ s x = 0) := by
    rcases eq_or_lt_of_le hx.1 with rfl | h₃
    · simp [d, s, h₂]
    · rcases eq_or_lt_of_le hx.2 with rfl | h₄
      · simp [d, s, h₁]
      · have h₅ : 0 < s x := Real.sqrt_pos.2 (by nlinarith)
        have h₆ : 0 < d x := sub_pos.2 (hlt x ⟨h₃, h₄⟩)
        exact ⟨h₆.le, by simp [h₅.ne', h₆.ne']⟩
  have hre : Continuous fun z : Metric.closedBall (0 : ℂ) 1 => (z : ℂ).re :=
    Complex.continuous_re.comp continuous_subtype_val
  have him : Continuous fun z : Metric.closedBall (0 : ℂ) 1 => (z : ℂ).im :=
    Complex.continuous_im.comp continuous_subtype_val
  have hgc : Continuous fun z : Metric.closedBall (0 : ℂ) 1 => g (z : ℂ).re :=
    hg.comp_continuous hre hx
  have hhc : Continuous fun z : Metric.closedBall (0 : ℂ) 1 => h (z : ℂ).re :=
    hh.comp_continuous hre hx
  have hdc : Continuous fun z : Metric.closedBall (0 : ℂ) 1 => d (z : ℂ).re := hgc.sub hhc
  have hsc : Continuous fun z : Metric.closedBall (0 : ℂ) 1 => s (z : ℂ).re :=
    (continuous_const.sub (hre.pow 2)).sqrt
  -- the height above the middle of the region
  have hk : Continuous fun z => u z * d (z : ℂ).re := by
    refine continuous_iff_continuousAt.2 fun z => ?_
    by_cases h₃ : s (z : ℂ).re = 0
    · have h₄ : u z * d (z : ℂ).re = 0 := by rw [(hd₀ (hx z)).2.2 h₃, mul_zero]
      rw [ContinuousAt, h₄]
      have h₅ := hdc.tendsto z
      rw [(hd₀ (hx z)).2.2 h₃] at h₅
      refine squeeze_zero_norm (fun w => ?_) h₅
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hd₀ (hx w)).1]
      exact mul_le_of_le_one_left (hd₀ (hx w)).1 (hu w)
    · exact (him.continuousAt.div hsc.continuousAt h₃).mul hdc.continuousAt
  let F : Metric.closedBall (0 : ℂ) 1 → ℂ := fun z =>
    ⟨(z : ℂ).re, (g (z : ℂ).re + h (z : ℂ).re + u z * d (z : ℂ).re) / 2⟩
  have hF : Continuous F := by
    have : F = fun z : Metric.closedBall (0 : ℂ) 1 => (Complex.equivRealProdCLM.symm
        ((z : ℂ).re, (g (z : ℂ).re + h (z : ℂ).re + u z * d (z : ℂ).re) / 2)) := by
      funext z
      exact Complex.ext (by simp [F]) (by simp [F])
    rw [this]
    exact Complex.equivRealProdCLM.symm.continuous.comp
      (hre.prodMk (((hgc.add hhc).add hk).div_const 2))
  have hzero (z : Metric.closedBall (0 : ℂ) 1) (h₃ : s (z : ℂ).re = 0) : (z : ℂ).im = 0 :=
    abs_eq_zero.1 (le_antisymm ((hs z).trans h₃.le) (abs_nonneg _))
  have hinj : Function.Injective F := by
    intro z w hzw
    obtain ⟨h₃, h₄⟩ := Complex.ext_iff.1 hzw
    change (z : ℂ).re = (w : ℂ).re at h₃
    simp only [F, h₃] at h₄
    refine Subtype.ext (Complex.ext h₃ ?_)
    by_cases h₅ : s (w : ℂ).re = 0
    · rw [hzero w h₅, hzero z (h₃ ▸ h₅)]
    · have h₆ : d (w : ℂ).re ≠ 0 := fun h => h₅ ((hd₀ (hx w)).2.1 h)
      have h₇ : u z = u w := mul_right_cancel₀ h₆ (by linarith)
      simp only [u, h₃] at h₇
      exact (div_left_inj' h₅).1 h₇
  have hmem (z : Metric.closedBall (0 : ℂ) 1) :
      (g (z : ℂ).re + h (z : ℂ).re + u z * d (z : ℂ).re) / 2 ∈ Icc (h (z : ℂ).re) (g (z : ℂ).re) := by
    have h₃ := (hd₀ (hx z)).1
    have h₄ := abs_le.1 (hu z)
    have h₅ : d (z : ℂ).re = g (z : ℂ).re - h (z : ℂ).re := rfl
    constructor <;> nlinarith
  -- the points of the boundary circle are those of relative height one or minus one
  have hcirc (z : Metric.closedBall (0 : ℂ) 1) : ‖(z : ℂ)‖ = 1 ↔ |(z : ℂ).im| = s (z : ℂ).re := by
    have h₃ : 0 ≤ 1 - (z : ℂ).re ^ 2 := by nlinarith [hsq z, sq_nonneg (z : ℂ).im]
    rw [← sq_eq_sq₀ (norm_nonneg _) zero_le_one, ← sq_eq_sq₀ (abs_nonneg _) (Real.sqrt_nonneg _),
      Real.sq_sqrt h₃, sq_abs, hn]
    constructor <;> intro h <;> linarith
  refine ⟨F, (hF.isClosedEmbedding hinj).isEmbedding, fun z => ⟨?_, ?_⟩⟩
  · rw [hA _ (hx z) _ (hmem z), hcirc]
    have h₅ : d (z : ℂ).re = g (z : ℂ).re - h (z : ℂ).re := rfl
    by_cases h₃ : s (z : ℂ).re = 0
    · have h₄ := (hd₀ (hx z)).2.2 h₃
      simp only [h₃, hzero z h₃, h₄]
      constructor
      · simp
      · intro _
        linarith
    · have h₄ : d (z : ℂ).re ≠ 0 := fun h => h₃ ((hd₀ (hx z)).2.1 h)
      have h₆ : (g (z : ℂ).re + h (z : ℂ).re + u z * d (z : ℂ).re) / 2 = g (z : ℂ).re ↔ u z = 1 := by
        constructor
        · intro h
          exact mul_right_cancel₀ h₄ (by linarith)
        · intro h
          rw [h]
          linarith
      rw [h₆, div_eq_one_iff_eq h₃]
      constructor
      · intro h
        have h₇ : 0 ≤ (z : ℂ).im := h ▸ Real.sqrt_nonneg _
        exact ⟨by rw [abs_of_nonneg h₇, h], h₇⟩
      · rintro ⟨h, h₇⟩
        rwa [abs_of_nonneg h₇] at h
  · rw [hB _ (hx z) _ (hmem z), hcirc]
    have h₅ : d (z : ℂ).re = g (z : ℂ).re - h (z : ℂ).re := rfl
    by_cases h₃ : s (z : ℂ).re = 0
    · have h₄ := (hd₀ (hx z)).2.2 h₃
      simp only [h₃, hzero z h₃, h₄]
      constructor
      · simp
      · intro _
        linarith
    · have h₄ : d (z : ℂ).re ≠ 0 := fun h => h₃ ((hd₀ (hx z)).2.1 h)
      have h₆ : (g (z : ℂ).re + h (z : ℂ).re + u z * d (z : ℂ).re) / 2 = h (z : ℂ).re ↔ u z = -1 := by
        constructor
        · intro h
          exact mul_right_cancel₀ h₄ (by linarith)
        · intro h
          rw [h]
          linarith
      rw [h₆, div_eq_iff h₃]
      constructor
      · intro h
        have h₇ : (z : ℂ).im ≤ 0 := by
          have := Real.sqrt_nonneg (1 - (z : ℂ).re ^ 2)
          rw [h]
          linarith
        exact ⟨by rw [abs_of_nonpos h₇, h]; ring, h₇⟩
      · rintro ⟨h, h₇⟩
        rw [abs_of_nonpos h₇] at h
        linarith

/-! ### Curves that form bigons -/

/-- Two circles of the same radius in the plane whose centres are closer than the diameter form a
bigon, the lens that they have in common. -/
theorem formBigon_circles :
    FormBigon (Metric.sphere (-Complex.I) √2) (Metric.sphere Complex.I √2) := by
  have hc : ContinuousOn (fun x : ℝ => √(2 - x ^ 2)) (Icc (-1) 1) := by fun_prop
  have hs {x : ℝ} (hx : x ∈ Icc (-1 : ℝ) 1) : 1 ≤ √(2 - x ^ 2) ∧ √(2 - x ^ 2) ^ 2 = 2 - x ^ 2 := by
    have h₁ : x ^ 2 ≤ 1 := (sq_le_one_iff_abs_le_one x).2 (abs_le.2 hx)
    exact ⟨Real.one_le_sqrt.2 (by linarith), Real.sq_sqrt (by linarith)⟩
  have hd (x y c : ℝ) : (⟨x, y⟩ : ℂ) ∈ Metric.sphere (c * Complex.I) √2 ↔ x ^ 2 + (y - c) ^ 2 = 2 := by
    rw [mem_sphere_iff_norm, ← sq_eq_sq₀ (norm_nonneg _) (Real.sqrt_nonneg _), Complex.sq_norm,
      Complex.normSq_apply, Real.sq_sqrt zero_le_two]
    simp [sq]
  refine formBigon_of_graphs (g := fun x => √(2 - x ^ 2) - 1) (h := fun x => 1 - √(2 - x ^ 2))
    (hc.sub continuousOn_const) (continuousOn_const.sub hc) (fun x hx => ?_) (by norm_num)
    (by norm_num) (fun x hx y hy => ?_) fun x hx y hy => ?_
  · have h₁ : x ^ 2 < 1 := (sq_lt_one_iff_abs_lt_one x).2 (abs_lt.2 hx)
    have h₂ : 1 < √(2 - x ^ 2) := Real.lt_sqrt_of_sq_lt (by linarith)
    linarith
  · have h₁ := hd x y (-1)
    rw [Complex.ofReal_neg, Complex.ofReal_one, neg_one_mul] at h₁
    obtain ⟨h₂, h₃⟩ := hs hx
    rw [h₁]
    constructor
    · intro h
      nlinarith [hy.1, hy.2]
    · rintro rfl
      linarith
  · have h₁ := hd x y 1
    rw [Complex.ofReal_one, one_mul] at h₁
    obtain ⟨h₂, h₃⟩ := hs hx
    rw [h₁]
    constructor
    · intro h
      nlinarith [hy.1, hy.2]
    · rintro rfl
      linarith

/-- The unit circle and the real line form a bigon, the upper half disc. -/
theorem formBigon_circle_line : FormBigon (Metric.sphere (0 : ℂ) 1) {z | z.im = 0} := by
  have hs {x : ℝ} (hx : x ∈ Icc (-1 : ℝ) 1) : √(1 - x ^ 2) ^ 2 = 1 - x ^ 2 :=
    Real.sq_sqrt (by linarith [(sq_le_one_iff_abs_le_one x).2 (abs_le.2 hx)])
  refine formBigon_of_graphs (g := fun x => √(1 - x ^ 2)) (h := fun _ => 0) (by fun_prop)
    continuousOn_const (fun x hx => Real.sqrt_pos.2 ?_) (by norm_num) (by norm_num)
    (fun x hx y hy => ?_) fun x hx y hy => Iff.rfl
  · linarith [(sq_lt_one_iff_abs_lt_one x).2 (abs_lt.2 hx)]
  · rw [mem_sphere_zero_iff_norm, ← sq_eq_sq₀ (norm_nonneg _) zero_le_one, Complex.sq_norm,
      Complex.normSq_apply, ← sq_eq_sq₀ hy.1 (Real.sqrt_nonneg _), hs hx]
    constructor <;> intro h <;> linarith

/-! ### Curves without bigons -/

/-- A continuous map of the closed disc to the unit circle has a continuous angle. -/
theorem exists_angle {u : Metric.closedBall (0 : ℂ) 1 → Circle} (hu : Continuous u) :
    ∃ θ : Metric.closedBall (0 : ℂ) 1 → ℝ, Continuous θ ∧ ∀ z, Circle.exp (θ z) = u z := by
  -- the plane is retracted onto the disc
  have hr (z : ℂ) : ((max 1 ‖z‖ : ℝ) : ℂ)⁻¹ * z ∈ Metric.closedBall (0 : ℂ) 1 := by
    have h₁ : 0 < max 1 ‖z‖ := lt_max_of_lt_left one_pos
    rw [mem_closedBall_zero_iff, norm_mul, norm_inv, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos h₁, inv_mul_le_iff₀ h₁, mul_one]
    exact le_max_right _ _
  have hc : Continuous fun z : ℂ => u ⟨((max 1 ‖z‖ : ℝ) : ℂ)⁻¹ * z, hr z⟩ := by
    refine hu.comp (Continuous.subtype_mk (Continuous.mul (Continuous.inv₀ ?_ fun z => ?_)
      continuous_id) _)
    · exact Complex.continuous_ofReal.comp (continuous_const.max continuous_norm)
    · exact Complex.ofReal_ne_zero.2 (lt_max_of_lt_left one_pos).ne'
  obtain ⟨t, ht⟩ := Circle.exp_surjective (u ⟨((max 1 ‖(0 : ℂ)‖ : ℝ) : ℂ)⁻¹ * 0, hr 0⟩)
  obtain ⟨θ, ⟨-, hθ⟩, -⟩ := Circle.isCoveringMap_exp.existsUnique_continuousMap_lifts
    ⟨_, hc⟩ 0 t ht
  refine ⟨fun z => θ z, θ.continuous.comp continuous_subtype_val, fun z => ?_⟩
  have h₁ := congrFun hθ (z : ℂ)
  have h₂ : max 1 ‖(z : ℂ)‖ = 1 := max_eq_left (mem_closedBall_zero_iff.1 z.2)
  simpa [h₂] using h₁

/-- On the torus the curves of slopes `0` and `n` meet in `n` points, always in the same direction,
and have no bigon. -/
theorem not_isBigon_torus {n : ℤ} (hn : n ≠ 0) (D : Set (Circle × Circle)) :
    ¬ IsBigon {p : Circle × Circle | p.2 = 1} {p | p.2 = p.1 ^ n} D := by
  rintro ⟨f, hf, -, h⟩
  obtain ⟨θ, hθ, hθf⟩ := exists_angle (continuous_fst.comp hf.continuous)
  obtain ⟨φ, hφ, hφf⟩ := exists_angle (continuous_snd.comp hf.continuous)
  -- the two half circles, from `1` to `-1`
  let a : ℝ → unitInterval → Metric.closedBall (0 : ℂ) 1 := fun s t =>
    ⟨Circle.exp (s * t), mem_closedBall_zero_iff.2 (Circle.norm_coe _).le⟩
  have ha (s : ℝ) : Continuous (a s) := by fun_prop
  have hn₁ (s : ℝ) (t : unitInterval) : ‖(a s t : ℂ)‖ = 1 := Circle.norm_coe _
  have him (s : ℝ) (t : unitInterval) : (a s t : ℂ).im = Real.sin (s * t) := by
    rw [← Complex.exp_ofReal_mul_I_im, ← Circle.coe_exp]
  have hpi : 0 ≤ Real.pi := Real.pi_pos.le
  have hup (t : unitInterval) : 0 ≤ (a Real.pi t : ℂ).im := by
    rw [him]
    exact Real.sin_nonneg_of_nonneg_of_le_pi (mul_nonneg hpi t.2.1) (mul_le_of_le_one_right hpi t.2.2)
  have hdown (t : unitInterval) : (a (-Real.pi) t : ℂ).im ≤ 0 := by
    rw [him, neg_mul, Real.sin_neg]
    exact neg_nonpos.2 (Real.sin_nonneg_of_nonneg_of_le_pi (mul_nonneg hpi t.2.1)
      (mul_le_of_le_one_right hpi t.2.2))
  have h₁ : φ (a Real.pi 0) = φ (a Real.pi 1) := by
    refine Circle.isCoveringMap_exp.const_of_comp (g := fun t => φ (a Real.pi t))
      (hφ.comp (ha _)) (fun s t => ?_) 0 1
    have h₂ (t : unitInterval) : Circle.exp (φ (a Real.pi t)) = 1 :=
      (hφf _).trans ((h _ (hn₁ _ _)).1 (hup t))
    rw [h₂, h₂]
  have h₂ : φ (a (-Real.pi) 0) - n * θ (a (-Real.pi) 0) =
      φ (a (-Real.pi) 1) - n * θ (a (-Real.pi) 1) := by
    refine Circle.isCoveringMap_exp.const_of_comp
      (g := fun t => φ (a (-Real.pi) t) - n * θ (a (-Real.pi) t))
      ((hφ.comp (ha _)).sub (continuous_const.mul (hθ.comp (ha _)))) (fun s t => ?_) 0 1
    have h₂ (t : unitInterval) :
        Circle.exp (φ (a (-Real.pi) t) - n * θ (a (-Real.pi) t)) = 1 := by
      rw [Circle.exp_sub, Circle.exp_intCast_mul, hφf, hθf]
      exact div_eq_one.2 ((h _ (hn₁ _ _)).2 (hdown t))
    rw [h₂, h₂]
  have h₃ : a (-Real.pi) 0 = a Real.pi 0 := by simp [a]
  have h₄ : a (-Real.pi) 1 = a Real.pi 1 := by
    refine Subtype.ext ?_
    simp [a]
  rw [h₃, h₄, h₁] at h₂
  have h₅ : θ (a Real.pi 0) = θ (a Real.pi 1) :=
    mul_left_cancel₀ (Int.cast_ne_zero.2 hn) (by linarith)
  have h₆ : f (a Real.pi 0) = f (a Real.pi 1) := by
    refine Prod.ext ?_ ?_
    · have := hθf (a Real.pi 0)
      rw [h₅, hθf] at this
      exact this.symm
    · have := hφf (a Real.pi 0)
      rw [h₁, hφf] at this
      exact this.symm
  have h₇ := congrArg (fun z : Metric.closedBall (0 : ℂ) 1 => (z : ℂ)) (hf.injective h₆)
  simp [a] at h₇
  norm_num at h₇

end Published2.Bigon.Sanity
