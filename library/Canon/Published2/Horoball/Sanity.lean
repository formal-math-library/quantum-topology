/-
Tests for `Canon.Published2.Horoball`: open and closed horoballs of hyperbolic 3-space.
-/
import Canon.Hyperbolic.CompactCore
import Canon.Lemmas.Hyperbolic.ClosedHoroballs
import Canon.Lemmas.Hyperbolic.CuspCompactificationSpace
import Canon.Lemmas.Hyperbolic.HoroballColumn
import Canon.Published2.Horoball

/-!
# Tests for horoballs

* The horoballs about `∞` are the sets of the points above a horizontal plane
  (`isHoroball_infty_iff`), and those about a point `a` of the boundary plane are the insides of
  the Euclidean spheres that touch this plane at `a` (`isHoroball_coe_iff`).
* A horoball has one centre, and every isometry carries horoballs to horoballs.
* The closed horoballs are the closures of the open ones, and the points added are those of the
  horosphere (`isClosedHoroball_iff_union_horosphere`).
* Hyperbolic balls, the whole space and the region below a horizontal plane are no horoballs.
-/

namespace Published2.Horoball.Sanity

open Hyperbolic Hyperbolic.UpperHalfSpace Set
open scoped MatrixGroups OnePoint

/-- The Möbius transformation `z ↦ a - 1 / z`, which carries `∞` to `a`. -/
noncomputable def toPoint (a : ℂ) : SL(2, ℂ) :=
  ⟨!![a, -1; 1, 0], by simp⟩

/-- It carries `∞` to `a`. -/
theorem moebiusAtInfinity_toPoint (a : ℂ) : moebiusAtInfinity (toPoint a) ∞ = (a : OnePoint ℂ) := by
  simp [moebiusAtInfinity, toPoint, OnePoint.smul_infty_eq_ite, Matrix.SpecialLinearGroup.toGL]

/-- The open horoballs about `∞` are the sets of the points above a horizontal plane. -/
theorem isHoroball_infty_iff (B : Set UpperHalfSpace) :
    IsHoroball ∞ B ↔ ∃ c : ℝ, 0 < c ∧ B = {p | c < p.t} := by
  constructor
  · rintro ⟨g, hg, rfl⟩
    have h1 : moebiusAtInfinity g ∞ = moebiusAtInfinity 1 ∞ := by
      rw [hg]; simp [moebiusAtInfinity]
    obtain ⟨c, hc, e⟩ := exists_horoball_eq_of_infty_eq h1
    exact ⟨c, hc, by simpa using e⟩
  · rintro ⟨c, hc, rfl⟩
    refine ⟨1 * dilationMatrix c hc, ?_, ?_⟩
    · rw [moebiusAtInfinity_mul_dilationMatrix]; simp [moebiusAtInfinity]
    · rw [horoball_mul_dilationMatrix]; simp

/-- The open horoballs about a point `a` of the boundary plane are the insides of the Euclidean
spheres, of any radius `r > 0`, that touch the plane at `a`. -/
theorem isHoroball_coe_iff (a : ℂ) (B : Set UpperHalfSpace) :
    IsHoroball (a : OnePoint ℂ) B ↔
      ∃ r : ℝ, 0 < r ∧ B = {p | Complex.normSq (p.z - a) + (p.t - r) ^ 2 < r ^ 2} := by
  have key : ∀ c : ℝ, 0 < c → (fun p : UpperHalfSpace => toPoint a • p) '' {p | c < p.t} =
      {p | Complex.normSq (p.z - a) + (p.t - 1 / (2 * c)) ^ 2 < (1 / (2 * c)) ^ 2} := by
    intro c hc
    ext p
    have hp : p ∈ (fun p : UpperHalfSpace => toPoint a • p) '' {p | c < p.t} ↔
        c < ((toPoint a)⁻¹ • p).t :=
      ⟨fun ⟨q, hq, e⟩ => by rw [← e, inv_smul_smul]; exact hq,
        fun h => ⟨_, h, smul_inv_smul _ p⟩⟩
    have hn : Complex.normSq (-p.z + a) = Complex.normSq (p.z - a) := by
      rw [← Complex.normSq_neg]; congr 1; ring
    have hpos : 0 < Complex.normSq (p.z - a) + p.t ^ 2 := by
      have := Complex.normSq_nonneg (p.z - a); have := p.t_pos; positivity
    rw [hp, smul_t_eq]
    have e10 : (toPoint a)⁻¹ 1 0 = -1 := by rw [inv_lower_left]; simp [toPoint]
    have e11 : (toPoint a)⁻¹ 1 1 = a := by rw [inv_lower_right]; simp [toPoint]
    rw [e10, e11, neg_one_mul, hn, Complex.normSq_neg, Complex.normSq_one, one_mul,
      lt_div_iff₀ hpos, mem_ofPred_eq]
    have e : Complex.normSq (p.z - a) + (p.t - 1 / (2 * c)) ^ 2 - (1 / (2 * c)) ^ 2 =
        (c * (Complex.normSq (p.z - a) + p.t ^ 2) - p.t) / c := by
      field_simp; ring
    rw [← sub_neg (b := (1 / (2 * c)) ^ 2), e, div_neg_iff]
    constructor
    · intro h; exact Or.inr ⟨by linarith, hc⟩
    · rintro (h | h)
      · exact absurd h.2 hc.not_gt
      · linarith [h.1]
  constructor
  · rintro ⟨g, hg, rfl⟩
    obtain ⟨c, hc, e⟩ := exists_horoball_eq_of_infty_eq (hg.trans (moebiusAtInfinity_toPoint a).symm)
    exact ⟨1 / (2 * c), by positivity, e.trans (key c hc)⟩
  · rintro ⟨r, hr, rfl⟩
    have hc : 0 < 1 / (2 * r) := by positivity
    refine ⟨toPoint a * dilationMatrix _ hc, ?_, ?_⟩
    · rw [moebiusAtInfinity_mul_dilationMatrix, moebiusAtInfinity_toPoint]
    · rw [horoball_mul_dilationMatrix, key _ hc]
      have : 1 / (2 * (1 / (2 * r))) = r := by field_simp
      rw [this]

/-- The centre of a horoball is determined by the horoball. -/
theorem centre_unique {x y : OnePoint ℂ} {B : Set UpperHalfSpace} (hx : IsHoroball x B)
    (hy : IsHoroball y B) : x = y := by
  obtain ⟨g, rfl, rfl⟩ := hx
  obtain ⟨h, rfl, e⟩ := hy
  exact moebiusAtInfinity_infty_eq_of_horoball_eq e

/-- There are horoballs about every point at infinity. -/
theorem exists_isHoroball (x : OnePoint ℂ) : ∃ B, IsHoroball x B :=
  (exists_moebiusAtInfinity_infty_eq x).imp' (fun g => horoball g) fun g hg => ⟨g, hg, rfl⟩

/-- A Möbius transformation carries horoballs about `x` to horoballs about the image of `x`. -/
theorem isHoroball_image_moebius (g : SL(2, ℂ)) {x : OnePoint ℂ} {B : Set UpperHalfSpace}
    (h : IsHoroball x B) : IsHoroball (moebiusAtInfinity g x) (moebius g '' B) := by
  obtain ⟨a, rfl, rfl⟩ := h
  exact ⟨g * a, moebiusAtInfinity_mul g a ∞, moebius_image_horoball g a⟩

/-- Every isometry of hyperbolic space, also one that reverses the orientation, carries horoballs
to horoballs. -/
theorem exists_isHoroball_image (φ : UpperHalfSpace ≃ᵢ UpperHalfSpace) {x : OnePoint ℂ}
    {B : Set UpperHalfSpace} (h : IsHoroball x B) : ∃ y, IsHoroball y (φ '' B) := by
  obtain ⟨a, rfl, rfl⟩ := h
  obtain ⟨b, hb⟩ := exists_image_horoball φ a
  exact ⟨_, b, rfl, hb⟩

/-- The closed horoballs are the closures of the open ones. -/
theorem isClosedHoroball_iff_closure (x : OnePoint ℂ) (B : Set UpperHalfSpace) :
    IsClosedHoroball x B ↔ ∃ U, IsHoroball x U ∧ B = closure U := by
  constructor
  · rintro ⟨g, hg, rfl⟩
    exact ⟨_, ⟨g, hg, rfl⟩, (closure_image_smul_setOf_one_lt_t g).symm⟩
  · rintro ⟨_, ⟨g, hg, rfl⟩, rfl⟩
    exact ⟨g, hg, closure_image_smul_setOf_one_lt_t g⟩

/-- A closed horoball is an open horoball together with the horosphere of the same coordinate. -/
theorem isClosedHoroball_iff_union_horosphere (x : OnePoint ℂ) (B : Set UpperHalfSpace) :
    IsClosedHoroball x B ↔
      ∃ g : SL(2, ℂ), IsHoroball x (horoball g) ∧ B = horoball g ∪ horosphere g := by
  have e : ∀ g : SL(2, ℂ), closedHoroball g = horoball g ∪ horosphere g := fun g => by
    rw [closedHoroball, horoball, horosphere, ← image_union]
    congr 1
    ext p
    simp only [mem_ofPred_eq, mem_union, le_iff_lt_or_eq, eq_comm]
  constructor
  · rintro ⟨g, hg, rfl⟩
    exact ⟨g, ⟨g, hg, rfl⟩, e g⟩
  · rintro ⟨g, ⟨h, hh, hgh⟩, rfl⟩
    exact ⟨g, (moebiusAtInfinity_infty_eq_of_horoball_eq hgh).trans hh, (e g).symm⟩

/-- The whole of hyperbolic space is no horoball. -/
theorem not_isHoroball_univ (x : OnePoint ℂ) : ¬IsHoroball x univ := by
  rintro ⟨g, -, h⟩
  have : g • basePoint ∈ horoball g := by rw [← h]; trivial
  obtain ⟨q, hq, e⟩ := this
  have : q = basePoint := smul_left_cancel g e
  rw [this] at hq
  exact lt_irrefl (1 : ℝ) hq

/-- A ball of the hyperbolic distance is no horoball: horoballs are unbounded. -/
theorem not_isHoroball_ball (x : OnePoint ℂ) (p : UpperHalfSpace) (r : ℝ) :
    ¬IsHoroball x (Metric.ball p r) := by
  rintro ⟨g, -, h⟩
  set T := max 1 ((g⁻¹ • p).t * Real.exp r) + 1
  have h1 : 1 < T := by linarith [le_max_left 1 ((g⁻¹ • p).t * Real.exp r)]
  have hq : g • UpperHalfSpace.mk 0 T (by linarith) ∈ Metric.ball p r := by
    rw [h]; exact ⟨_, h1, rfl⟩
  rw [Metric.mem_ball, ← dist_smul g⁻¹, inv_smul_smul] at hq
  have h2 := t_le_mul_exp_dist (UpperHalfSpace.mk 0 T (by linarith)) (g⁻¹ • p)
  have h3 := mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 hq.le) (g⁻¹ • p).t_pos.le
  have : T ≤ (g⁻¹ • p).t * Real.exp r := h2.trans h3
  linarith [le_max_right 1 ((g⁻¹ • p).t * Real.exp r)]

/-- The region below a horizontal plane is no horoball about `∞`. -/
theorem not_isHoroball_below (c : ℝ) : ¬IsHoroball ∞ {p : UpperHalfSpace | p.t < c} := by
  rw [isHoroball_infty_iff]
  rintro ⟨d, hd, h⟩
  have : UpperHalfSpace.mk 0 (max c d + 1) (by positivity) ∈ {p : UpperHalfSpace | d < p.t} := by
    show d < max c d + 1
    linarith [le_max_right c d]
  rw [← h] at this
  have : max c d + 1 < c := this
  linarith [le_max_left c d]

end Published2.Horoball.Sanity
