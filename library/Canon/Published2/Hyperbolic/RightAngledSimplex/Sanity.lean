/-
Tests for simplices of hyperbolic 3-space with three right dihedral angles.
-/
import Canon.Lemmas.Hyperbolic.GlideReflection
import Canon.Lemmas.Hyperbolic.HausdorffVolume
import Canon.Lemmas.Hyperbolic.IdealSimplex
import Canon.Lemmas.Hyperbolic.Lobachevsky.Concavity
import Canon.Lemmas.Hyperbolic.TruncatedTetrahedron.Minkowski
import Canon.Lemmas.Links2.Hyperbolic.RightAngledSimplex
import Canon.Published2.Hyperbolic.RightAngledSimplex
import Canon.Published3.Hyperbolic.DihedralGram
import Mathlib.Analysis.Complex.Isometry

/-!
# Tests for simplices of hyperbolic 3-space with three right dihedral angles
-/

namespace Published2.Hyperbolic.RightAngledSimplexSanity

open MeasureTheory Real Set
open _root_.Hyperbolic
open scoped OnePoint

/-- Lobachevsky's formula for the volume of the simplex `rightAngledSimplex α γ`. -/
theorem volume_rightAngledSimplex_eq {α γ : ℝ} (hα : 0 < α) (hαγ : α ≤ γ) (hγ : γ < π / 2) :
    volume (rightAngledSimplex α γ) =
      ENNReal.ofReal (1 / 4 * (Hyperbolic.lobachevsky (α + γ) + Hyperbolic.lobachevsky (α - γ) +
        2 * Hyperbolic.lobachevsky (π / 2 - α))) :=
  volume_rightAngledSimplex hα hαγ hγ

/-- The edges that go to infinity lie above the corners of the triangle. The first begins at the
point of height one. -/
theorem mem_rightAngledSimplex_of_re_eq_zero {α γ : ℝ} (hα : 0 < α) (hαγ : α ≤ γ) (hγ : γ < π / 2)
    {p : Hyperbolic.UpperHalfSpace} (hp : p.z = 0) : p ∈ rightAngledSimplex α γ ↔ 1 ≤ p.t := by
  have hc : 0 ≤ cos γ := (cos_pos_of_mem_Ioo ⟨by linarith, hγ⟩).le
  simp [rightAngledSimplex, hp, hc, one_le_sq_iff_one_le_abs, abs_of_pos p.t_pos]

/-- The second edge begins at the point of the unit hemisphere above `cos γ`. -/
theorem mem_rightAngledSimplex_of_eq_cos {α γ : ℝ} (hα : 0 < α) (hαγ : α ≤ γ) (hγ : γ < π / 2)
    {p : Hyperbolic.UpperHalfSpace} (hp : p.z = (cos γ : ℝ)) :
    p ∈ rightAngledSimplex α γ ↔ sin γ ≤ p.t := by
  have hc : 0 ≤ cos γ := (cos_pos_of_mem_Ioo ⟨by linarith, hγ⟩).le
  have ht : 0 ≤ tan α := tan_nonneg_of_nonneg_of_le_pi_div_two hα.le (by linarith)
  have hs : 0 ≤ sin γ := sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith)
  rw [← pow_le_pow_iff_left₀ hs p.t_pos.le two_ne_zero, sin_sq, sub_le_iff_le_add', sq (cos γ),
    ← Complex.normSq_ofReal, ← hp]
  refine ⟨fun h => h.2.2, fun h => ⟨?_, ?_, h⟩⟩
  · rw [hp, Complex.ofReal_re]
    exact ⟨hc, le_rfl⟩
  · rw [hp, Complex.ofReal_re, Complex.ofReal_im]
    exact ⟨le_rfl, mul_nonneg hc ht⟩

/-- The third edge begins at the point of the unit hemisphere above the corner on the ray of
argument `α`. -/
theorem mem_rightAngledSimplex_of_eq_mul_exp {α γ : ℝ} (hα : 0 < α) (hαγ : α ≤ γ)
    (hγ : γ < π / 2) {p : Hyperbolic.UpperHalfSpace}
    (hp : p.z = (cos γ / cos α : ℝ) * Circle.exp α) :
    p ∈ rightAngledSimplex α γ ↔ √(1 - (cos γ / cos α) ^ 2) ≤ p.t := by
  have hc : 0 ≤ cos γ := (cos_pos_of_mem_Ioo ⟨by linarith, hγ⟩).le
  have hc' : 0 < cos α := cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩
  have ht : 0 ≤ tan α := tan_nonneg_of_nonneg_of_le_pi_div_two hα.le (by linarith)
  have hre : p.z.re = cos γ := by
    rw [hp, Complex.re_ofReal_mul, Circle.coe_exp, Complex.exp_ofReal_mul_I_re,
      div_mul_cancel₀ _ hc'.ne']
  have him : p.z.im = cos γ * tan α := by
    rw [hp, Complex.im_ofReal_mul, Circle.coe_exp, Complex.exp_ofReal_mul_I_im, tan_eq_sin_div_cos,
      div_mul_eq_mul_div, mul_div_assoc]
  have hn : (cos γ / cos α) ^ 2 = Complex.normSq p.z := by
    rw [hp, map_mul, Circle.normSq_coe, mul_one, Complex.normSq_ofReal, sq]
  rw [sqrt_le_left p.t_pos.le, sub_le_iff_le_add', hn]
  refine ⟨fun h => h.2.2, fun h => ⟨?_, ?_, h⟩⟩
  · rw [hre]
    exact ⟨hc, le_rfl⟩
  · rw [hre, him]
    exact ⟨mul_nonneg hc ht, le_rfl⟩

/-- The inward unit normals of the four faces, in Minkowski space. -/
noncomputable def normal (α γ : ℝ) : Fin 4 → Fin 4 → ℝ :=
  ![![0, 0, -1, 0], ![0, -sin α, cos α, 0], ![cos γ, 1, 0, cos γ], ![0, 0, 0, -1]]

open _root_.UpperHalfSpace (minkowskiPairing toMinkowski toCoord) in
/-- The simplex is the intersection of four half-spaces. -/
theorem mem_rightAngledSimplex_iff {α : ℝ} (h0 : 0 < α) (h1 : α < π / 2) (γ : ℝ)
    (p : _root_.UpperHalfSpace) : toCoord p ∈ rightAngledSimplex α γ ↔
      ∀ i, 0 ≤ minkowskiPairing (toMinkowski p) (normal α γ i) := by
  have hp := p.height_pos
  have hc : 0 < cos α := cos_pos_of_mem_Ioo ⟨by linarith, h1⟩
  have ht : 0 < tan α := tan_pos_of_pos_of_lt_pi_div_two h0 h1
  have e1 : minkowskiPairing (toMinkowski p) (normal α γ 0) = p.1 1 / p.1 2 := by
    simp [minkowskiPairing, toMinkowski, normal]
  have e2 : minkowskiPairing (toMinkowski p) (normal α γ 1) =
      (p.1 0 * tan α - p.1 1) * (cos α / p.1 2) := by
    rw [tan_eq_sin_div_cos]
    simp [minkowskiPairing, toMinkowski, normal]
    field_simp
  have e3 : minkowskiPairing (toMinkowski p) (normal α γ 2) = (cos γ - p.1 0) / p.1 2 := by
    simp [minkowskiPairing, toMinkowski, normal]
    field_simp
    ring
  have e4 : minkowskiPairing (toMinkowski p) (normal α γ 3) =
      (p.1 0 ^ 2 + p.1 1 ^ 2 + p.1 2 ^ 2 - 1) / (2 * p.1 2) := by
    simp [minkowskiPairing, toMinkowski, normal]
  have hn : Complex.normSq (toCoord p).z + (toCoord p).t ^ 2 =
      p.1 0 ^ 2 + p.1 1 ^ 2 + p.1 2 ^ 2 := by
    rw [UpperHalfSpace.toCoord_z, UpperHalfSpace.toCoord_t, Complex.normSq_mk, ← sq, ← sq]
  have hall (P : Fin 4 → Prop) : (∀ i, P i) ↔ P 0 ∧ P 1 ∧ P 2 ∧ P 3 := by
    simp [Fin.forall_fin_succ]
  rw [hall, e1, e2, e3, e4, le_div_iff₀ hp, le_div_iff₀ hp, le_div_iff₀ (mul_pos two_pos hp),
    mul_nonneg_iff_of_pos_right (div_pos hc hp), zero_mul, zero_mul, sub_nonneg, sub_nonneg,
    sub_nonneg, ← hn]
  exact ⟨fun h => ⟨h.2.1.1, h.2.1.2, h.1.2, h.2.2⟩,
    fun h => ⟨⟨nonneg_of_mul_nonneg_left (h.1.trans h.2.1) ht, h.2.2.1⟩, ⟨h.1, h.2.1⟩, h.2.2.2⟩⟩

/-- The dihedral angles: three are right, the others are `α`, `π / 2 - α` and `γ`. -/
theorem pairing_normal (α γ : ℝ) (i j : Fin 4) :
    -_root_.UpperHalfSpace.minkowskiPairing (normal α γ i) (normal α γ j) =
      Published3.dihedralGram ![α, π / 2, π / 2 - α, γ, π / 2, π / 2] i j := by
  fin_cases i <;> fin_cases j <;>
    simp [_root_.UpperHalfSpace.minkowskiPairing, normal, Published3.dihedralGram,
      cos_pi_div_two_sub]
  rw [← sq, ← sq, cos_sq_add_sin_sq]

theorem mem_convexHull_iff (u v z : ℂ) : z ∈ convexHull ℝ {0, u, midpoint ℝ u v} ↔
    ∃ a b : ℝ, 0 ≤ a ∧ 0 ≤ b ∧ a + b ≤ 1 ∧ z = a • u + b • midpoint ℝ u v := by
  rw [mem_convexHull_triple_iff]
  constructor
  · rintro ⟨w, hw, hw1, rfl⟩
    rw [Fin.sum_univ_three] at hw1
    exact ⟨w 1, w 2, hw 1, hw 2, by linarith [hw 0], by rw [smul_zero, zero_add]⟩
  · rintro ⟨a, b, ha, hb, hab, rfl⟩
    refine ⟨![1 - a - b, a, b], fun i => ?_, ?_, by simp⟩
    swap
    · rw [Fin.sum_univ_three]
      show 1 - a - b + a + b = 1
      ring
    fin_cases i
    · exact sub_nonneg.2 (by linarith)
    · exact ha
    · exact hb

theorem midpoint_exp (φ ζ : ℝ) : midpoint ℝ (Circle.exp (φ + ζ) : ℂ) (Circle.exp (φ - ζ)) =
    Circle.exp φ * cos ζ := by
  rw [midpoint_eq_smul_add, invOf_eq_inv, Circle.exp_add, Circle.exp_sub, Circle.coe_mul,
    Circle.coe_div, div_eq_mul_inv, ← mul_add, ← Circle.coe_inv, ← Circle.exp_neg, Circle.coe_exp,
    Circle.coe_exp, Complex.ofReal_cos, Complex.cos, Complex.real_smul]
  push_cast
  rw [neg_mul]
  ring

theorem add_smul_exp (φ ζ a b : ℝ) :
    a • (Circle.exp (φ + ζ) : ℂ) +
        b • midpoint ℝ (Circle.exp (φ + ζ) : ℂ) (Circle.exp (φ - ζ)) =
      Circle.exp φ * (⟨(a + b) * cos ζ, a * sin ζ⟩ : ℂ) := by
  have h : (⟨(a + b) * cos ζ, a * sin ζ⟩ : ℂ) = a * Complex.exp (ζ * Complex.I) + b * cos ζ := by
    rw [Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
    refine Complex.ext ?_ ?_
    · simp only [Complex.add_re, Complex.mul_re, Complex.mul_im, Complex.add_im, Complex.I_re,
        Complex.I_im, Complex.ofReal_re, Complex.ofReal_im]
      ring
    · simp only [Complex.add_re, Complex.mul_re, Complex.mul_im, Complex.add_im, Complex.I_re,
        Complex.I_im, Complex.ofReal_re, Complex.ofReal_im]
      ring
  rw [midpoint_exp, Circle.exp_add, Circle.coe_mul, Circle.coe_exp ζ, h, Complex.real_smul,
    Complex.real_smul]
  ring

/-- Every `idealSimplexPiece` is congruent to a `rightAngledSimplex` with two vertices at infinity.
For the side from `e^(i (φ + ζ))` to `e^(i (φ - ζ))` the two are related by the rotation through the
angle `φ` about the vertical axis. -/
theorem exists_image_eq_idealSimplexPiece {ζ : ℝ} (h0 : 0 < ζ) (h1 : ζ < π / 2) (φ : ℝ) :
    ∃ f : Hyperbolic.UpperHalfSpace ≃ᵢ Hyperbolic.UpperHalfSpace, f '' rightAngledSimplex ζ ζ =
      idealSimplexPiece (Circle.exp (φ + ζ)) (Circle.exp (φ - ζ)) := by
  have hc : 0 < cos ζ := cos_pos_of_mem_Ioo ⟨by linarith, h1⟩
  have hs : 0 < sin ζ := sin_pos_of_pos_of_lt_pi h0 (by linarith)
  refine ⟨planar (rotation (Circle.exp φ)).toIsometryEquiv, ?_⟩
  ext p
  constructor
  · rintro ⟨q, ⟨⟨hx0, hx⟩, ⟨hy0, hy⟩, ht⟩, rfl⟩
    refine ⟨(mem_convexHull_iff _ _ _).2 ⟨q.z.im / sin ζ, q.z.re / cos ζ - q.z.im / sin ζ,
      by positivity, ?_, ?_, ?_⟩, ?_⟩
    · rw [sub_nonneg, div_le_div_iff₀ hs hc]
      rwa [tan_eq_sin_div_cos, ← mul_div_assoc, le_div_iff₀ hc] at hy
    · rw [add_sub_cancel]
      exact (div_le_one hc).2 hx
    · rw [add_smul_exp, add_sub_cancel, div_mul_cancel₀ _ hc.ne', div_mul_cancel₀ _ hs.ne']
      rfl
    · show 1 ≤ Complex.normSq (Circle.exp φ * q.z) + q.t ^ 2
      rwa [map_mul, Circle.normSq_coe, one_mul]
  · rintro ⟨hz, ht⟩
    obtain ⟨a, b, ha, hb, hab, hz⟩ := (mem_convexHull_iff _ _ _).1 hz
    rw [add_smul_exp] at hz
    rw [hz, map_mul, Circle.normSq_coe, one_mul] at ht
    refine ⟨.mk ⟨(a + b) * cos ζ, a * sin ζ⟩ p.t p.t_pos, ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ht⟩,
      Hyperbolic.UpperHalfSpace.ext hz.symm rfl⟩
    · exact mul_nonneg (add_nonneg ha hb) hc.le
    · exact mul_le_of_le_one_left hc.le hab
    · exact mul_nonneg ha hs.le
    · show a * sin ζ ≤ (a + b) * cos ζ * tan ζ
      rw [mul_assoc, mul_comm (cos ζ), tan_mul_cos hc.ne']
      exact mul_le_mul_of_nonneg_right (by linarith) hs.le

/-- The volume of an `idealSimplexPiece` is half of the value of the Lobachevsky function at half of
the angle between the two points of the unit circle. -/
theorem volume_idealSimplexPiece {ζ : ℝ} (h0 : 0 < ζ) (h1 : ζ < π / 2) (φ : ℝ) :
    volume (idealSimplexPiece (Circle.exp (φ + ζ)) (Circle.exp (φ - ζ))) =
      ENNReal.ofReal (1 / 2 * Hyperbolic.lobachevsky ζ) := by
  obtain ⟨f, hf⟩ := exists_image_eq_idealSimplexPiece h0 h1 φ
  have h2 : Hyperbolic.lobachevsky (π / 2 - ζ) = -Hyperbolic.lobachevsky (ζ + π / 2) := by
    rw [← lobachevsky_pi_sub]
    ring_nf
  rw [← hf, UpperHalfSpace.volume_image_of_dist_eq fun x _ y _ => f.dist_eq x y,
    volume_rightAngledSimplex h0 le_rfl h1, sub_self, lobachevsky_zero, ← two_mul,
    lobachevsky_two_mul, h2]
  congr 1
  ring

theorem mem_piece_or {x y : ℂ} {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b ≤ 1) :
    a • x + b • y ∈ convexHull ℝ {0, x, midpoint ℝ x y} ∨
      a • x + b • y ∈ convexHull ℝ {0, y, midpoint ℝ y x} := by
  rcases le_total b a with h | h
  · refine .inl ((mem_convexHull_iff _ _ _).2 ⟨a - b, 2 * b, sub_nonneg.2 h, by positivity,
      by linarith, ?_⟩)
    rw [midpoint_eq_smul_add, smul_smul, mul_right_comm, mul_invOf_self, one_mul]
    module
  · refine .inr ((mem_convexHull_iff _ _ _).2 ⟨b - a, 2 * a, sub_nonneg.2 h, by positivity,
      by linarith, ?_⟩)
    rw [midpoint_eq_smul_add, smul_smul, mul_right_comm, mul_invOf_self, one_mul]
    module

/-- The two pieces that belong to a side meet only above the perpendicular from `0` to the side. -/
theorem inter_idealSimplexPiece_subset {u v : Circle} (h : u ≠ v) (h' : (u : ℂ) ≠ -v) :
    idealSimplexPiece u v ∩ idealSimplexPiece v u ⊆
      {p | p.z ∈ segment ℝ 0 (midpoint ℝ (u : ℂ) v)} := by
  rintro p ⟨⟨hz, -⟩, hz', -⟩
  obtain ⟨a, b, ha, hb, hab, hz⟩ := (mem_convexHull_iff _ _ _).1 hz
  obtain ⟨c, d, hc, hd, hcd, hz'⟩ := (mem_convexHull_iff _ _ _).1 hz'
  obtain ⟨x, hx⟩ : ∃ x, x = a + b / 2 - d / 2 := ⟨_, rfl⟩
  obtain ⟨y, hy⟩ : ∃ y, y = c + d / 2 - b / 2 := ⟨_, rfl⟩
  have hxy : x • (u : ℂ) = y • (v : ℂ) := by
    rw [midpoint_eq_smul_add, invOf_eq_inv] at hz hz'
    rw [hx, hy]
    linear_combination (norm := module) hz' - hz
  have hn := congrArg norm hxy
  rw [norm_smul, norm_smul, Circle.norm_coe, Circle.norm_coe, mul_one, mul_one, norm_eq_abs,
    norm_eq_abs, abs_eq_abs] at hn
  have hx0 : x = 0 := by
    by_contra hx0
    rcases hn with hn | hn
    · rw [← hn] at hxy
      exact h (Subtype.ext (smul_right_injective ℂ hx0 hxy))
    · rw [← neg_neg y, ← hn, neg_smul, ← smul_neg] at hxy
      exact h' (smul_right_injective ℂ hx0 hxy)
  have hy0 : y = 0 := by
    rcases hn with hn | hn <;> linarith
  have ha0 : a = 0 := by linarith
  rw [ha0, zero_smul, zero_add] at hz
  exact ⟨1 - b, b, by linarith, hb, by ring, by rw [smul_zero, zero_add, hz]⟩

/-- The six pieces make up the ideal tetrahedron when the centre of the unit circle lies in the
triangle. -/
theorem iUnion_idealSimplexPiece {u : Fin 3 → Circle}
    (h : (0 : ℂ) ∈ convexHull ℝ {(u 0 : ℂ), (u 1 : ℂ), (u 2 : ℂ)}) :
    ⋃ (i) (j) (_ : i ≠ j), idealSimplexPiece (u i) (u j) =
      idealSimplex ![∞, ((u 0 : ℂ) : OnePoint ℂ), ((u 1 : ℂ) : OnePoint ℂ),
        ((u 2 : ℂ) : OnePoint ℂ)] := by
  have hn (i : Fin 3) : Complex.normSq (u i - 0) = 1 ^ 2 := by
    rw [sub_zero, Circle.normSq_coe, one_pow]
  ext p
  rw [mem_idealSimplex_infty_iff_of_circumcenter (hn 0) (hn 1) (hn 2), sub_zero, one_pow]
  simp only [mem_iUnion]
  constructor
  · rintro ⟨i, j, -, hz, ht⟩
    refine ⟨convexHull_min ?_ (convex_convexHull ℝ _) hz, ht⟩
    have hu (k : Fin 3) : (u k : ℂ) ∈ convexHull ℝ {(u 0 : ℂ), (u 1 : ℂ), (u 2 : ℂ)} := by
      refine subset_convexHull ℝ _ ?_
      fin_cases k <;> simp
    rintro z (rfl | rfl | rfl)
    · exact h
    · exact hu i
    · exact (convex_convexHull ℝ _).midpoint_mem (hu i) (hu j)
  · rintro ⟨hz, ht⟩
    obtain ⟨c, hc, hc1, hc0⟩ := (mem_convexHull_triple_iff _ _ _ _).1 h
    obtain ⟨w, hw, hw1, hw0⟩ := (mem_convexHull_triple_iff _ _ _ _).1 hz
    obtain ⟨k, hk, hmin⟩ := Finset.exists_min_image (Finset.univ.filter fun i => 0 < c i)
      (fun i => w i / c i) (by
        by_contra hne
        rw [Finset.not_nonempty_iff_eq_empty, Finset.filter_eq_empty_iff] at hne
        have := Finset.sum_nonpos fun i hi => not_lt.1 (hne hi)
        linarith)
    rw [Finset.mem_filter] at hk
    have ht0 : 0 ≤ w k / c k := div_nonneg (hw k) (hc k)
    have hk0 : w k - w k / c k * c k = 0 := by rw [div_mul_cancel₀ _ hk.2.ne', sub_self]
    have hw' (i : Fin 3) : 0 ≤ w i - w k / c k * c i := by
      rcases (hc i).eq_or_lt with hi | hi
      · rw [← hi, mul_zero, sub_zero]
        exact hw i
      · rw [sub_nonneg, ← le_div_iff₀ hi]
        exact hmin i (Finset.mem_filter.2 ⟨Finset.mem_univ i, hi⟩)
    generalize w k / c k = t at ht0 hk0 hw'
    have hz' : p.z = (w 0 - t * c 0) • (u 0 : ℂ) + (w 1 - t * c 1) • (u 1 : ℂ) +
        (w 2 - t * c 2) • (u 2 : ℂ) := by
      linear_combination (norm := module) hw0 - t • hc0
    rw [Fin.sum_univ_three] at hc1 hw1
    have hsum : (w 0 - t * c 0) + (w 1 - t * c 1) + (w 2 - t * c 2) ≤ 1 := by
      linear_combination hw1 - t * hc1 + ht0
    have key {i j : Fin 3} (hij : i ≠ j)
        (e : p.z = (w i - t * c i) • (u i : ℂ) + (w j - t * c j) • (u j : ℂ))
        (hs : (w i - t * c i) + (w j - t * c j) ≤ 1) :
        ∃ i j, ∃ _ : i ≠ j, p ∈ idealSimplexPiece (u i) (u j) := by
      rcases mem_piece_or (x := u i) (y := u j) (hw' i) (hw' j) hs with h' | h'
      · exact ⟨i, j, hij, e ▸ h', ht⟩
      · exact ⟨j, i, hij.symm, e ▸ h', ht⟩
    fin_cases k
    · have hk0 : w 0 - t * c 0 = 0 := hk0
      rw [hk0, zero_smul, zero_add] at hz'
      exact key (i := 1) (j := 2) (by decide) hz' (by linarith)
    · have hk0 : w 1 - t * c 1 = 0 := hk0
      rw [hk0, zero_smul, add_zero] at hz'
      exact key (i := 0) (j := 2) (by decide) hz' (by linarith)
    · have hk0 : w 2 - t * c 2 = 0 := hk0
      rw [hk0, zero_smul, add_zero] at hz'
      exact key (i := 0) (j := 1) (by decide) hz' (by linarith)

end Published2.Hyperbolic.RightAngledSimplexSanity
