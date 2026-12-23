import Canon.Other.Proofs.Lemmas.QuantumInvariant.CGP.SphereSum.SumBox
import Canon.Other.Proofs.Lemmas.Skein.GFiniteness.ProbeAlgebra

/-!
# A coupon with radial legs in the capped ball

The box in the capped ball carries a narrow flat rectangle, below called the square, into the unit
ball and the vertical segments above and below its places onto segments of rays from the centre. The
square as a coupon, with these rays up to the radius four as strands framed in the plane, is a
star-shaped picture; below the coupon it is a radial row in the collar, and in the box it is the
drawing of the diagram of the coupon. The framing is horizontal at the square, and from the radius
one on it is tangent to the spheres about the centre.

## Main definitions

* `Canon.Skein.radialCoupon`, `Canon.Skein.legDirection`: the square and the rays of its places.
* `Canon.Skein.couponLegFraming`, `Canon.Skein.couponPicture`: the coupon with its framed legs.

## Main results

* `Canon.Skein.star_couponPicture`, `Canon.Skein.isRadialRow_couponPicture`
* `Canon.Skein.exists_isDrawing_couponPicture`
-/

noncomputable section

open Set Function Metric
open scoped Manifold ContDiff

namespace Canon

private abbrev E3 := EuclideanSpace ℝ (Fin 3)

/-- The width, shrunk by a factor, is at most that at the shrunk height. -/
lemma mul_ballBoxWidth_le {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) (y : ℝ) :
    s * ballBoxWidth y ≤ ballBoxWidth (s * y) := by
  have hs2 : s ^ 2 ≤ 1 := pow_le_one₀ hs.1 hs.2
  have hm : Real.smoothTransition ((9 / 64 - y ^ 2) * (576 / 17)) ≤
      Real.smoothTransition ((9 / 64 - (s * y) ^ 2) * (576 / 17)) :=
    Real.smoothTransition.monotone (by nlinarith [sq_nonneg y])
  refine (pow_le_pow_iff_left₀ (mul_nonneg hs.1 (ballBoxWidth_pos y).le)
    (ballBoxWidth_pos _).le two_ne_zero).1 ?_
  rw [mul_pow, sq_ballBoxWidth, sq_ballBoxWidth]
  nlinarith [Real.smoothTransition.nonneg ((9 / 64 - y ^ 2) * (576 / 17))]

/-- Away from the middle the box carries vertical lines onto rays. -/
lemma ballBox_leg (u : ℝ) {σ τ : ℝ} (hσ : σ = 1 ∨ σ = -1) (hτ : 3 / 8 ≤ τ) :
    ballBox !₂[u, σ * τ, 0] = (11 / 5 * τ) • !₂[u, σ, 0] := by
  have hw : ballBoxWidth (σ * τ) = τ := by
    rcases hσ with rfl | rfl <;>
      simp [ballBoxWidth_eq, abs_of_nonneg (show (0 : ℝ) ≤ τ by linarith), hτ]
  ext i
  fin_cases i <;> simp [ballBox, hw] <;> ring

/-- The differential of the box on a vertical line away from the middle. -/
lemma fderiv_ballBox_leg (u : ℝ) {σ τ : ℝ} (hσ : σ = 1 ∨ σ = -1) (hτ : 3 / 8 < τ) (a b : ℝ) :
    fderiv ℝ ballBox !₂[u, σ * τ, 0] !₂[a, b, 0] =
      (11 / 5 : ℝ) • !₂[a * τ + u * σ * b, b, 0] := by
  have hd : DifferentiableAt ℝ ballBox !₂[u, σ * τ, 0] := by
    obtain ⟨Φ, hΦ⟩ := exists_motion_ballBox
    rw [← hΦ]
    exact ((Φ.smooth_at 1).differentiable (by simp)) _
  have he : (fun t : ℝ => ballBox (!₂[u, σ * τ, 0] + t • !₂[a, b, 0])) =ᶠ[nhds 0] fun t =>
      (!₂[11 / 5 * ((u + t * a) * (τ + t * (σ * b))), 11 / 5 * (σ * τ + t * b), 0] : E3) := by
    filter_upwards [((by fun_prop : Continuous fun t : ℝ => τ + t * (σ * b)).continuousAt
      (x := 0)).eventually
        (Ioi_mem_nhds (show 3 / 8 < τ + 0 * (σ * b) by simpa using hτ))] with t ht
    have hw : ballBoxWidth (σ * τ + t * b) = τ + t * (σ * b) := by
      have hb : |σ * τ + t * b| = τ + t * (σ * b) := by
        rcases hσ with rfl | rfl <;>
          [skip; rw [show -1 * τ + t * b = -(τ + t * (-1 * b)) by ring, abs_neg]] <;>
          rw [abs_of_nonneg] <;> linarith
      rw [ballBoxWidth_eq (hb ▸ ht.le), hb]
    ext i
    fin_cases i <;> simp [ballBox, hw]
  refine (hd.hasFDerivAt.hasLineDerivAt !₂[a, b, 0]).unique ?_
  refine HasDerivAt.congr_of_eventuallyEq ?_ he
  have h0 := ((hasDerivAt_id' (0 : ℝ)).mul_const a).const_add u
  have h1 := ((hasDerivAt_id' (0 : ℝ)).mul_const (σ * b)).const_add τ
  have h2 := ((hasDerivAt_id' (0 : ℝ)).mul_const b).const_add (σ * τ)
  refine HasDerivAt.congr_of_eventuallyEq (f₁ := fun t : ℝ => (!₂[11 / 5 * ((u + t * a) *
      (τ + t * (σ * b))), 11 / 5 * (σ * τ + t * b), 0] : E3))
    (((((h0.mul h1).const_mul (11 / 5 : ℝ)).smul_const
      (EuclideanSpace.single (0 : Fin 3) (1 : ℝ))).add
      ((h2.const_mul (11 / 5 : ℝ)).smul_const
        (EuclideanSpace.single (1 : Fin 3) (1 : ℝ)))).congr_deriv
        ?_) (.of_forall fun t => ?_)
  · ext i
    fin_cases i <;> simp
    ring
  · ext i
    fin_cases i <;> simp

namespace Skein

universe u v

/-- The square: the narrow flat rectangle in the middle of the cube, in the capped ball. -/
def radialCoupon (p : ℝ × ℝ) : EuclideanSpace ℝ (Fin 3) :=
  ballBox (flatCoupon !₂[-(1 / 20), -(2 / 5), 0] (1 / 10) (4 / 5) p)

/-- The direction of the ray through a point of the lower or upper side of the square. -/
def legDirection (p : ℝ × ℝ) : EuclideanSpace ℝ (Fin 3) := !₂[1 / 10 * p.1 - 1 / 20, 2 * p.2 - 1, 0]

/-- The place on the lines of height one of the ray to the `j`-th of `n` places of a side. -/
def radialPlace (n : ℕ) (j : Fin n) : ℝ := 1 / 10 * (((j : ℕ) + 1 : ℝ) / (n + 1)) - 1 / 20

/-- The first coordinate of the framing to the left of a strand in the plane: it is negative for an
upward strand. -/
def leftSign (up : Bool) : ℝ := if up then -1 else 1

lemma leftSign_ne_zero (up : Bool) : leftSign up ≠ 0 := by cases up <;> simp [leftSign]

/-- The weight of the part tangent to the spheres in the framing of a leg at a height between zero
and one, the height `q² / (q² + 4)` being that of the radius `q`: zero up to `9 / 49`, one from one
fifth on. -/
def legBend (h : ℝ) : ℝ := Real.smoothTransition (245 / 4 * h - 45 / 4)

lemma legBend_nonneg (h : ℝ) : 0 ≤ legBend h := Real.smoothTransition.nonneg _

lemma legBend_eq_zero {h : ℝ} (hh : h ≤ 9 / 49) : legBend h = 0 :=
  Real.smoothTransition.zero_of_nonpos (by linarith)

lemma legBend_eq_one {h : ℝ} (hh : 1 / 5 ≤ h) : legBend h = 1 :=
  Real.smoothTransition.one_of_one_le (by linarith)

lemma contDiff_legBend : ContDiff ℝ ∞ legBend :=
  Real.smoothTransition.contDiff.comp ((contDiff_const.mul contDiff_id).sub contDiff_const)

/-- The framing of a leg at the parameter `t` on the ray of `w = (x, ±1, 0)`, in the plane and to
the left: horizontal at the square, and from the radius one on orthogonal to the ray and of the
length `‖t • w‖ (1 + ‖w‖)`. -/
def couponLegFraming (up : Bool) (w : EuclideanSpace ℝ (Fin 3)) (t : ℝ) :
    EuclideanSpace ℝ (Fin 3) :=
  (leftSign up * t * ((1 + ‖w‖) / ‖w‖)) •
    !₂[1, -(w 1 * w 0 * legBend (‖t • w‖ ^ 2 / (‖t • w‖ ^ 2 + 4))), 0]

lemma flatCoupon_square (p : ℝ × ℝ) : flatCoupon !₂[-(1 / 20), -(2 / 5), 0] (1 / 10) (4 / 5) p =
    !₂[1 / 10 * p.1 - 1 / 20, 4 / 5 * p.2 - 2 / 5, 0] := by
  ext i
  fin_cases i <;> simp [flatCoupon] <;> ring

lemma radialCoupon_eq (p : ℝ × ℝ) :
    radialCoupon p = ballBox !₂[1 / 10 * p.1 - 1 / 20, 4 / 5 * p.2 - 2 / 5, 0] := by
  rw [radialCoupon, flatCoupon_square]

private lemma abs_square_le {a : ℝ} (ha : a ∈ Icc (0 : ℝ) 1) : |4 / 5 * a - 2 / 5| ≤ 2 / 5 :=
  abs_le.2 ⟨by linarith [ha.1], by linarith [ha.2]⟩

private lemma abs_abscissa_le {a : ℝ} (ha : a ∈ Icc (0 : ℝ) 1) :
    |1 / 10 * a - 1 / 20| ≤ 1 / 20 :=
  abs_le.2 ⟨by linarith [ha.1], by linarith [ha.2]⟩

/-- The square lies in the unit ball. -/
lemma norm_radialCoupon_lt {p : ℝ × ℝ} (hp : p ∈ Icc (0 : ℝ × ℝ) 1) : ‖radialCoupon p‖ < 1 := by
  rw [radialCoupon_eq]
  set u := 1 / 10 * p.1 - 1 / 20
  set y := 4 / 5 * p.2 - 2 / 5
  have hu : u ^ 2 ≤ 4 / 25 := by
    nlinarith [abs_abscissa_le (a := p.1) ⟨hp.1.1, hp.2.1⟩, abs_nonneg u, sq_abs u]
  have hy : |y| ≤ 2 / 5 := abs_square_le (a := p.2) ⟨hp.1.2, hp.2.2⟩
  have hw : u ^ 2 * ballBoxWidth y ^ 2 ≤ 4 / 25 * ballBoxWidth y ^ 2 := by gcongr
  have h := norm_ballBox_sq !₂[u, y, 0]
  simp [mul_pow] at h
  have hlt : (u ^ 2 * ballBoxWidth y ^ 2 + y ^ 2) * (121 / 25) < 1 := by
    rcases le_total |y| (3 / 8) with hy' | hy'
    · nlinarith [sq_ballBoxWidth y, Real.smoothTransition.le_one ((9 / 64 - y ^ 2) * (576 / 17)),
        sq_abs y, abs_nonneg y]
    · rw [ballBoxWidth_eq hy', sq_abs] at hw ⊢
      nlinarith [sq_abs y, abs_nonneg y]
  nlinarith [norm_nonneg (ballBox !₂[u, y, 0])]

lemma radialCoupon_half : radialCoupon (1 / 2, 1 / 2) = 0 := by
  rw [radialCoupon_eq]
  ext i
  fin_cases i <;> simp [ballBox] <;> norm_num

/-- The square is star-shaped about the centre. -/
lemma smul_radialCoupon {p : ℝ × ℝ} (hp : p ∈ Icc (0 : ℝ × ℝ) 1) {s : ℝ}
    (hs : s ∈ Icc (0 : ℝ) 1) : ∃ q ∈ Icc (0 : ℝ × ℝ) 1, radialCoupon q = s • radialCoupon p := by
  simp only [radialCoupon_eq]
  set u := 1 / 10 * p.1 - 1 / 20
  set y := 4 / 5 * p.2 - 2 / 5
  have hw := ballBoxWidth_pos (s * y)
  set u' := u * (s * ballBoxWidth y / ballBoxWidth (s * y))
  have hr : |s * ballBoxWidth y / ballBoxWidth (s * y)| ≤ 1 := by
    rw [abs_of_nonneg (div_nonneg (mul_nonneg hs.1 (ballBoxWidth_pos y).le) hw.le)]
    exact (div_le_one hw).2 (mul_ballBoxWidth_le hs y)
  have hu : |u'| ≤ 1 / 20 := by
    rw [abs_mul]
    exact (mul_le_mul (abs_abscissa_le ⟨hp.1.1, hp.2.1⟩) hr (abs_nonneg _) (by norm_num)).trans
      (by norm_num)
  have hy : |s * y| ≤ 2 / 5 := by
    rw [abs_mul, abs_of_nonneg hs.1]
    exact (mul_le_mul hs.2 (abs_square_le ⟨hp.1.2, hp.2.2⟩) (abs_nonneg _) zero_le_one).trans
      (by norm_num)
  obtain ⟨hu1, hu2⟩ := abs_le.1 hu
  obtain ⟨hy1, hy2⟩ := abs_le.1 hy
  refine ⟨(10 * (u' + 1 / 20), 5 / 4 * (s * y + 2 / 5)), ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩, ?_⟩
  any_goals first | (simp only [Prod.fst_zero, Prod.snd_zero, Prod.fst_one, Prod.snd_one]; linarith)
  ext i
  fin_cases i <;> simp [ballBox, u'] <;> field_simp <;> ring_nf

lemma legDirection_snd {p : ℝ × ℝ} (h : p.2 = 0 ∨ p.2 = 1) :
    2 * p.2 - 1 = 1 ∨ 2 * p.2 - 1 = (-1 : ℝ) := by
  rcases h with h | h <;> norm_num [h]

/-- On the lower and upper sides the square meets the rays at the distance `22/25` in height. -/
lemma radialCoupon_eq_smul {p : ℝ × ℝ} (h : p.2 = 0 ∨ p.2 = 1) :
    radialCoupon p = (22 / 25 : ℝ) • legDirection p := by
  rw [radialCoupon_eq, show 4 / 5 * p.2 - 2 / 5 = (2 * p.2 - 1) * (2 / 5) by ring,
    ballBox_leg _ (legDirection_snd h) (by norm_num), legDirection]
  norm_num

section Picture

variable {κ : Type u} {Coupon : List (TangleEnd κ) → List (TangleEnd κ) → Type v}
  (l : CouponLabel κ Coupon)

lemma portPoint_snd_eq (p : l.Port) : (l.portPoint p).2 = 0 ∨ (l.portPoint p).2 = 1 := by
  rcases p with j | j <;> simp [CouponLabel.portPoint]

/-- The coupon with its legs: the square, and on the rays through its places from there to the
radius four strands with the ends of the places, framed to the left. -/
def couponPicture : SpacePicture κ Coupon :=
  ({d | ∃ (p : l.Port) (s c : ℝ), 22 / 25 ≤ s ∧ ‖s • legDirection (l.portPoint p)‖ ≤ 4 ∧
      0 < c * (2 * (l.portPoint p).2 - 1) * -leftSign (l.portEnd p).2 ∧
      d = (⟨s • legDirection (l.portPoint p),
          couponLegFraming (l.portEnd p).2 (legDirection (l.portPoint p)) s⟩,
        ⟨s • legDirection (l.portPoint p), c • legDirection (l.portPoint p)⟩, (l.portEnd p).1)},
    {(fun q : Icc (0 : ℝ × ℝ) 1 => radialCoupon q, l)})

lemma mem_points_couponPicture {v : E3} :
    v ∈ (couponPicture l).points ↔ (∃ q ∈ Icc (0 : ℝ × ℝ) 1, radialCoupon q = v) ∨
      ∃ (p : l.Port) (s : ℝ), 22 / 25 ≤ s ∧ ‖s • legDirection (l.portPoint p)‖ ≤ 4 ∧
        v = s • legDirection (l.portPoint p) := by
  constructor
  · rintro (⟨_, ⟨p, s, c, hs, hn, -, rfl⟩, rfl⟩ | h)
    · exact Or.inr ⟨p, s, hs, hn, rfl⟩
    · obtain ⟨_, hc, q, rfl⟩ := mem_iUnion₂.1 h
      obtain rfl := mem_singleton_iff.1 hc
      exact Or.inl ⟨q, q.2, rfl⟩
  · rintro (⟨q, hq, rfl⟩ | ⟨p, s, hs, hn, rfl⟩)
    · exact Or.inr (mem_iUnion₂.2 ⟨_, mem_singleton _, ⟨q, hq⟩, rfl⟩)
    · refine Or.inl ⟨_, ⟨p, s, (2 * (l.portPoint p).2 - 1) * -leftSign (l.portEnd p).2, hs, hn,
        ?_, rfl⟩, rfl⟩
      rw [mul_assoc]
      exact mul_self_pos.2 (mul_ne_zero (by rcases portPoint_snd_eq l p with h | h <;> norm_num [h])
        (neg_ne_zero.2 (leftSign_ne_zero _)))

lemma center_mem_couponPicture : (0 : E3) ∈ (couponPicture l).points :=
  (mem_points_couponPicture l).2
    (Or.inl ⟨(1 / 2, 1 / 2), by constructor <;> constructor <;> norm_num, radialCoupon_half⟩)

/-- The picture is star-shaped about the centre. -/
theorem star_couponPicture {v : E3} (hv : v ∈ (couponPicture l).points) {s : ℝ}
    (hs : s ∈ Icc (0 : ℝ) 1) : s • v ∈ (couponPicture l).points := by
  rw [mem_points_couponPicture] at hv ⊢
  rcases hv with ⟨q, hq, rfl⟩ | ⟨p, c, hc, hn, rfl⟩
  · exact Or.inl (smul_radialCoupon hq hs)
  · rw [smul_smul]
    rcases le_total (22 / 25) (s * c) with h | h
    · refine Or.inr ⟨p, s * c, h, ?_, rfl⟩
      rw [mul_smul, norm_smul, Real.norm_eq_abs, abs_of_nonneg hs.1]
      exact (mul_le_of_le_one_left (norm_nonneg _) hs.2).trans hn
    · obtain ⟨q, hq, he⟩ := smul_radialCoupon (l.portPoint_mem p) (s := s * c / (22 / 25))
        ⟨div_nonneg (mul_nonneg hs.1 (by linarith)) (by norm_num), (div_le_one (by norm_num)).2 h⟩
      refine Or.inl ⟨q, hq, he.trans ?_⟩
      rw [radialCoupon_eq_smul (portPoint_snd_eq l p), smul_smul,
        div_mul_cancel₀ _ (by norm_num : (22 / 25 : ℝ) ≠ 0)]

/-- At every radius from one to four a leg runs radially. -/
lemma exists_mem_couponPicture (p : l.Port) {R : ℝ} (hR : R ∈ Icc (1 : ℝ) 4) :
    ∃ d ∈ (couponPicture l).ribbons, ‖d.framed.proj‖ = R ∧ d.colour = (l.portEnd p).1 ∧
      ∃ c : ℝ, c ≠ 0 ∧ (d.direction.2 : E3) = c • d.framed.proj := by
  set w := legDirection (l.portPoint p) with hw
  have h1 : |w 1| = 1 := by
    rcases portPoint_snd_eq l p with h | h <;> norm_num [hw, legDirection, h]
  have h0 : |w 0| ≤ 1 / 20 := by
    simpa [hw, legDirection] using
      abs_abscissa_le ⟨(l.portPoint_mem p).1.1, (l.portPoint_mem p).2.1⟩
  have hn : ‖w‖ ^ 2 = w 0 ^ 2 + 1 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
    simp [hw, legDirection, sq_abs]
    rcases portPoint_snd_eq l p with h | h <;> norm_num [h]
  have hw1 : 1 ≤ ‖w‖ := by nlinarith [norm_nonneg w, sq_nonneg (w 0)]
  have hw2 : ‖w‖ ≤ 11 / 10 := by nlinarith [norm_nonneg w, sq_abs (w 0), abs_nonneg (w 0)]
  have hwp : 0 < ‖w‖ := by linarith
  set s := R / ‖w‖ with hs
  have hs0 : 0 < s := div_pos (by linarith [hR.1]) hwp
  have hsn : ‖s • w‖ = R := by
    rw [norm_smul, Real.norm_of_nonneg hs0.le, hs, div_mul_cancel₀ _ hwp.ne']
  set k := (2 * (l.portPoint p).2 - 1) * -leftSign (l.portEnd p).2
  have hk : k ≠ 0 := mul_ne_zero (by rcases portPoint_snd_eq l p with h | h <;> norm_num [h])
    (neg_ne_zero.2 (leftSign_ne_zero _))
  refine ⟨_, ⟨p, s, k, ?_, hsn.le.trans hR.2, ?_, rfl⟩, hsn, rfl, k / s,
    div_ne_zero hk hs0.ne', ?_⟩
  · rw [hs, le_div_iff₀ hwp]; linarith [hR.1]
  · rw [mul_assoc]; exact mul_self_pos.2 hk
  · show k • w = (k / s) • (s • w)
    rw [smul_smul, div_mul_cancel₀ _ hs0.ne']

end Picture

section Row

variable {κ : Type u} {Coupon : List (TangleEnd κ) → List (TangleEnd κ) → Type v}
  {t : List (TangleEnd κ)}

lemma abs_radialPlace_lt (n : ℕ) (j : Fin n) : |radialPlace n j| < 1 / 20 := by
  have hj : ((j : ℕ) : ℝ) + 1 < n + 1 := by
    exact_mod_cast Nat.succ_lt_succ j.isLt
  have h0 : 0 < (((j : ℕ) + 1 : ℝ) / (n + 1)) := by positivity
  have h1 : (((j : ℕ) + 1 : ℝ) / (n + 1)) < 1 := (div_lt_one (by positivity)).2 hj
  rw [radialPlace, _root_.abs_lt]
  constructor <;> linarith

lemma strictMono_radialPlace (n : ℕ) : StrictMono (radialPlace n) := fun i j h => by
  unfold radialPlace
  gcongr
  exact h

/-- A point of the ray of height one through a place, outside the unit ball, is beyond the
square. -/
private lemma lt_of_mem_collarShell {x s : ℝ} (hx : |x| < 2 / 5) (hs : 0 < s)
    (h : s • (!₂[x, -1, 0] : E3) ∈ collarShell) : 22 / 25 ≤ s := by
  have hn : ‖(!₂[x, -1, 0] : E3)‖ ^ 2 = x ^ 2 + 1 := by
    simp [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
  have hlt := h.1
  rw [norm_smul, Real.norm_of_nonneg hs.le] at hlt
  by_contra hc
  nlinarith [sq_abs x, abs_nonneg x, norm_nonneg (!₂[x, -1, 0] : E3)]

/-- Below a coupon the picture is a radial row in the collar. -/
theorem isRadialRow_couponPicture (f : Coupon t []) :
    IsRadialRow ((couponPicture ⟨t, [], f⟩).restrict collarShell) t (radialPlace t.length) := by
  have hdir : ∀ j : Fin t.length,
      legDirection (CouponLabel.portPoint (⟨t, [], f⟩ : CouponLabel κ Coupon) (.inl j)) =
        !₂[radialPlace t.length j, -1, 0] := fun j => by
    simp [legDirection, CouponLabel.portPoint, radialPlace]
  refine ⟨strictMono_radialPlace _, fun j => (abs_radialPlace_lt _ j).trans (by norm_num), ?_,
    fun j s hs hm => ?_, ?_⟩
  · refine eq_empty_of_forall_notMem ?_
    rintro c ⟨hc, q, hq⟩
    obtain rfl := mem_singleton_iff.1 hc
    exact absurd (norm_radialCoupon_lt q.2) (not_lt.2 hq.1.le)
  · refine ⟨_, ⟨⟨.inl j, s, -1 * -leftSign (t.get j).2, lt_of_mem_collarShell
      ((abs_radialPlace_lt _ j).trans (by norm_num)) hs hm, by rw [hdir]; exact hm.2.le, ?_, rfl⟩,
        ?_⟩, ?_⟩
    · simp [CouponLabel.portPoint, CouponLabel.portEnd]
      nlinarith [mul_self_pos.2 (leftSign_ne_zero t[(j : ℕ)].2)]
    · show s • legDirection _ ∈ collarShell
      rwa [hdir]
    · show s • legDirection _ = _
      rw [hdir]
  · rintro d ⟨⟨p, s, c, hs, hn, hc, rfl⟩, hm⟩
    obtain j | j := p
    swap
    · exact j.elim0
    refine ⟨hm, j, s, c, by linarith, ?_⟩
    simp only [hdir, CouponLabel.portEnd, Sum.elim_inl] at hc ⊢
    simp [CouponLabel.portPoint] at hc
    set x := radialPlace t.length j
    have hw : 0 < ‖(!₂[x, -1, 0] : E3)‖ := norm_pos_iff.2 fun e => by
      simpa using congrArg (fun v : E3 => v 1) e
    refine ⟨trivial, ⟨by simp [coord, couponLegFraming], ?_⟩, ⟨rfl, ?_⟩, rfl⟩
    · have h := mul_pos (mul_pos (mul_pos hc (show 0 < s by linarith))
        (div_pos (by linarith : 0 < 1 + ‖(!₂[x, -1, 0] : E3)‖) hw))
        (show 0 < 1 + x ^ 2 * legBend (‖s • (!₂[x, -1, 0] : E3)‖ ^ 2 /
          (‖s • (!₂[x, -1, 0] : E3)‖ ^ 2 + 4)) by
          linarith [mul_nonneg (sq_nonneg x) (legBend_nonneg (‖s • (!₂[x, -1, 0] : E3)‖ ^ 2 /
            (‖s • (!₂[x, -1, 0] : E3)‖ ^ 2 + 4)))])
      simp [coord, couponLegFraming]
      linear_combination h
    · simp [coord]
      cases hb : t[(j : ℕ)].2 <;> simp [hb, leftSign] at hc ⊢ <;> linarith

end Row

section Drawing

variable {κ : Type u} {Coupon : List (TangleEnd κ) → List (TangleEnd κ) → Type v}
  (l : CouponLabel κ Coupon)

/-- The abscissa of the leg at a place in the box. -/
private def legAbscissa (p : l.Port) : ℝ := 1 / 10 * (l.portPoint p).1 - 1 / 20

/-- The lowest height of the leg at a place in the box. -/
private def legFoot (p : l.Port) : ℝ := 7 / 5 * (l.portPoint p).2 - 1

/-- The weight of the tangent part at the height `y` in the box on the leg at a place. -/
private def boxBend (p : l.Port) (y : ℝ) : ℝ :=
  legBend (‖(11 / 5 * ((2 * (l.portPoint p).2 - 1) * y)) • legDirection (l.portPoint p)‖ ^ 2 /
    (‖(11 / 5 * ((2 * (l.portPoint p).2 - 1) * y)) • legDirection (l.portPoint p)‖ ^ 2 + 4))

/-- The framing of the leg at a place at the height `y` in the box. -/
private def boxFraming (p : l.Port) (y : ℝ) : E3 :=
  (leftSign (l.portEnd p).2 *
      ((1 + ‖legDirection (l.portPoint p)‖) / ‖legDirection (l.portPoint p)‖)) •
    !₂[1 + legAbscissa l p ^ 2 * boxBend l p y, -(y * legAbscissa l p * boxBend l p y), 0]

/-- The coupon with its legs, read in the box: a flat square and vertical segments. -/
private def boxPicture : SpacePicture κ Coupon :=
  ({d | ∃ (p : l.Port) (y b : ℝ), y ∈ Icc (legFoot l p) (legFoot l p + 3 / 5) ∧
      0 < b * -leftSign (l.portEnd p).2 ∧
      d = (⟨!₂[legAbscissa l p, y, 0], boxFraming l p y⟩,
        ⟨!₂[legAbscissa l p, y, 0], b • EuclideanSpace.single (1 : Fin 3) (1 : ℝ)⟩,
        (l.portEnd p).1)},
    {(fun q : Icc (0 : ℝ × ℝ) 1 => flatCoupon !₂[-(1 / 20), -(2 / 5), 0] (1 / 10) (4 / 5) q, l)})

private lemma height_mem {p : l.Port} {y : ℝ} (hy : y ∈ Icc (legFoot l p) (legFoot l p + 3 / 5)) :
    (2 * (l.portPoint p).2 - 1) * y ∈ Icc (2 / 5 : ℝ) 1 ∧ y ∈ Icc (-1 : ℝ) 1 ∧
      ((l.portPoint p).2 = 0 ∧ y ≤ -(2 / 5) ∨ (l.portPoint p).2 = 1 ∧ 2 / 5 ≤ y) := by
  obtain ⟨h1, h2⟩ := hy
  simp only [legFoot] at h1 h2
  rcases portPoint_snd_eq l p with h | h <;> rw [h] at h1 h2 ⊢
  · exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩, Or.inl ⟨rfl, by linarith⟩⟩
  · exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩, Or.inr ⟨rfl, by linarith⟩⟩

private lemma abs_legAbscissa_le (p : l.Port) : |legAbscissa l p| ≤ 1 / 20 :=
  abs_abscissa_le ⟨(l.portPoint_mem p).1.1, (l.portPoint_mem p).2.1⟩

private lemma tangentMap_ballBox (z w : E3) :
    tangentMap (𝓡 3) (𝓡 3) ballBox ⟨z, w⟩ = ⟨ballBox z, fderiv ℝ ballBox z w⟩ := by
  refine Bundle.TotalSpace.ext rfl (heq_of_eq ?_)
  show mfderiv (𝓡 3) (𝓡 3) ballBox z w = _
  rw [mfderiv_eq_fderiv]
  rfl

/-- The box carries a decorated point of a vertical segment to one of a leg. -/
private lemma map_boxPoint (p : l.Port) {y : ℝ}
    (hy : y ∈ Icc (legFoot l p) (legFoot l p + 3 / 5)) (b : ℝ) :
    tangentMap (𝓡 3) (𝓡 3) ballBox ⟨!₂[legAbscissa l p, y, 0], boxFraming l p y⟩ =
      ⟨(11 / 5 * ((2 * (l.portPoint p).2 - 1) * y)) • legDirection (l.portPoint p),
        couponLegFraming (l.portEnd p).2 (legDirection (l.portPoint p))
          (11 / 5 * ((2 * (l.portPoint p).2 - 1) * y))⟩ ∧
      tangentMap (𝓡 3) (𝓡 3) ballBox
          ⟨!₂[legAbscissa l p, y, 0], b • EuclideanSpace.single (1 : Fin 3) (1 : ℝ)⟩ =
        ⟨(11 / 5 * ((2 * (l.portPoint p).2 - 1) * y)) • legDirection (l.portPoint p),
          (11 / 5 * b * (2 * (l.portPoint p).2 - 1)) • legDirection (l.portPoint p)⟩ := by
  obtain ⟨⟨hτ, -⟩, -, -⟩ := height_mem l hy
  have hσ := legDirection_snd (portPoint_snd_eq l p)
  set σ := 2 * (l.portPoint p).2 - 1 with hσdef
  set τ := σ * y with hτdef
  have hy' : y = σ * τ := by rcases hσ with h | h <;> rw [hτdef, h] <;> ring
  have hz : ballBox !₂[legAbscissa l p, y, 0] = (11 / 5 * τ) • legDirection (l.portPoint p) := by
    rw [hy', ballBox_leg _ hσ (by linarith)]
    rfl
  have hd := fderiv_ballBox_leg (legAbscissa l p) hσ (show 3 / 8 < τ by linarith)
  rw [← hy'] at hd
  rw [tangentMap_ballBox, tangentMap_ballBox, hz]
  have h0 : legDirection (l.portPoint p) 0 = legAbscissa l p := rfl
  have h1 : legDirection (l.portPoint p) 1 = σ := rfl
  constructor <;> refine Bundle.TotalSpace.ext rfl (heq_of_eq ?_)
  · show fderiv ℝ ballBox _ _ = (_ : E3)
    rw [boxFraming, map_smul, hd, couponLegFraming, h0, h1,
      show boxBend l p y = legBend (‖(11 / 5 * τ) • legDirection (l.portPoint p)‖ ^ 2 /
        (‖(11 / 5 * τ) • legDirection (l.portPoint p)‖ ^ 2 + 4)) from rfl]
    ext i
    fin_cases i <;> simp [hτdef] <;> rcases hσ with h | h <;> rw [h] <;> ring
  · show fderiv ℝ ballBox _ _ = (_ : E3)
    rw [show b • EuclideanSpace.single (1 : Fin 3) (1 : ℝ) = (!₂[0, b, 0] : E3) by
      ext i; fin_cases i <;> simp, hd]
    ext i
    fin_cases i <;> simp [legDirection, legAbscissa, σ]
    · ring
    · rw [← hσdef]
      rcases hσ with h | h <;> rw [h] <;> ring

/-- The part of the picture in the box is the image of the picture read in the box. -/
private lemma restrict_eq_map_boxPicture :
    (couponPicture l).restrict (ballBox '' closedBox) = (boxPicture l).map ballBox := by
  refine Prod.ext (Set.ext fun d => ⟨?_, ?_⟩) ?_
  · rintro ⟨⟨p, s, c, hs, -, hc, rfl⟩, z, hz, hzp⟩
    change ballBox z = s • legDirection _ at hzp
    have hσ := legDirection_snd (portPoint_snd_eq l p)
    set σ := 2 * (l.portPoint p).2 - 1 with hσdef
    have hs2 : s ≤ 11 / 5 := by
      have e := congrArg (fun q : E3 => q 1) hzp
      simp [ballBox, legDirection, ← hσdef] at e
      have h1 := abs_le.1 (hz 1)
      rcases hσ with h | h <;> rw [h] at e <;> linarith
    have hy : σ * (5 / 11 * s) ∈ Icc (legFoot l p) (legFoot l p + 3 / 5) := by
      rcases hσ with h | h <;> rw [legFoot, h, show (l.portPoint p).2 = _ from
        (eq_div_iff (two_ne_zero' ℝ)).2 (show (l.portPoint p).2 * 2 = σ + 1 by rw [hσdef]; ring), h]
        <;> constructor <;> linarith
    have hτ : 11 / 5 * (σ * (σ * (5 / 11 * s))) = s := by
      rcases hσ with h | h <;> rw [h] <;> ring
    obtain ⟨h₁, h₂⟩ := map_boxPoint l p hy (5 / 11 * c * σ)
    rw [← hσdef, hτ] at h₁ h₂
    refine ⟨_, ⟨p, _, 5 / 11 * c * σ, hy, ?_, rfl⟩, Prod.ext h₁ (Prod.ext ?_ rfl)⟩
    · nlinarith
    · refine h₂.trans (congrArg (fun k : ℝ =>
        (⟨s • legDirection (l.portPoint p), k • legDirection (l.portPoint p)⟩ :
          TangentBundle (𝓡 3) E3)) ?_)
      rcases hσ with h | h <;> rw [h] <;> ring
  · rintro ⟨_, ⟨p, y, b, hy, hb, rfl⟩, rfl⟩
    obtain ⟨h₁, h₂⟩ := map_boxPoint l p hy b
    obtain ⟨⟨hτ, hτ'⟩, hy', -⟩ := height_mem l hy
    simp only [RibbonPoint.framed, RibbonPoint.direction, RibbonPoint.colour, h₁, h₂]
    refine ⟨⟨p, _, _, by linarith, ?_, ?_, rfl⟩, !₂[legAbscissa l p, y, 0], fun i => ?_, ?_⟩
    · have hn : ‖legDirection (l.portPoint p)‖ ≤ 3 / 2 := by
        have hu := abs_legAbscissa_le l p
        have := EuclideanSpace.norm_sq_eq (legDirection (l.portPoint p))
        simp [Fin.sum_univ_three, legDirection] at this hu ⊢
        rcases portPoint_snd_eq l p with h | h <;> rw [h] at this ⊢ <;>
          simp [legAbscissa] at hu <;>
          nlinarith [sq_abs (1 / 10 * (l.portPoint p).1 - 1 / 20),
            abs_nonneg (1 / 10 * (l.portPoint p).1 - 1 / 20)]
      rw [norm_smul, Real.norm_of_nonneg (by linarith)]
      nlinarith [norm_nonneg (legDirection (l.portPoint p))]
    · rcases legDirection_snd (portPoint_snd_eq l p) with h | h <;> rw [h] <;> linarith
    · fin_cases i <;> simp
      · linarith [abs_legAbscissa_le l p]
      · exact abs_le.2 hy'
    · exact congrArg Bundle.TotalSpace.proj h₁
  · refine Eq.trans ?_ (image_singleton ..).symm
    refine inter_eq_left.2 ?_
    rintro c rfl
    refine ⟨⟨(1 / 2, 1 / 2), by constructor <;> constructor <;> norm_num⟩, 0, fun i => by simp, ?_⟩
    refine Eq.trans ?_ radialCoupon_half.symm
    ext i
    fin_cases i <;> simp [ballBox]

private lemma mem_points_boxPicture {z : E3} (hz : z ∈ (boxPicture l).points) :
    |z 0| ≤ 1 / 20 ∧ z 2 = 0 ∧ (|z 1| ≤ 2 / 5 ∨ ∃ (p : l.Port), z 0 = legAbscissa l p ∧
      z 1 ∈ Icc (legFoot l p) (legFoot l p + 3 / 5)) := by
  rcases hz with ⟨_, ⟨p, y, b, hy, -, rfl⟩, rfl⟩ | hz
  · exact ⟨by simpa using abs_legAbscissa_le l p, by simp, Or.inr ⟨p, by simp, by simpa using hy⟩⟩
  · obtain ⟨_, hc, q, rfl⟩ := mem_iUnion₂.1 hz
    obtain rfl := mem_singleton_iff.1 hc
    simp only [flatCoupon_square]
    exact ⟨by simpa using abs_abscissa_le ⟨q.2.1.1, q.2.2.1⟩, by simp,
      Or.inl (by simpa using abs_square_le ⟨q.2.1.2, q.2.2.2⟩)⟩

private lemma port_ext {p q : l.Port} (h : legAbscissa l p = legAbscissa l q)
    (h' : (l.portPoint p).2 = (l.portPoint q).2) : p = q := by
  rcases p with i | i <;> rcases q with j | j <;>
    simp [legAbscissa, CouponLabel.portPoint] at h h' ⊢
  · rw [div_left_inj' (by positivity)] at h
    exact Fin.ext (by exact_mod_cast add_right_cancel h)
  · rw [div_left_inj' (by positivity)] at h
    exact Fin.ext (by exact_mod_cast add_right_cancel h)

/-- The framing is to the left of a vertical direction with the sign of the end. -/
private lemma mul_boxFraming_neg {p : l.Port} (y : ℝ) {b : ℝ}
    (hb : 0 < b * -leftSign (l.portEnd p).2) : b * boxFraming l p y 0 < 0 := by
  have hw : 0 < ‖legDirection (l.portPoint p)‖ := norm_pos_iff.2 fun e => by
    have e1 := congrArg (fun v : E3 => v 1) e
    rcases portPoint_snd_eq l p with h | h <;> norm_num [legDirection, h] at e1
  have h : 0 < b * -leftSign (l.portEnd p).2 *
      ((1 + ‖legDirection (l.portPoint p)‖) / ‖legDirection (l.portPoint p)‖) *
        (1 + legAbscissa l p ^ 2 * boxBend l p y) := by
    refine mul_pos (mul_pos hb (div_pos (by linarith) hw)) ?_
    linarith [mul_nonneg (sq_nonneg (legAbscissa l p))
      (show 0 ≤ boxBend l p y from legBend_nonneg _)]
  simp [boxFraming]
  linarith

private lemma isOfArcs_boxPicture : (boxPicture l).IsOfArcs := by
  set P := fun i : Fin (l.bottom.length + l.top.length) => finSumFinEquiv.symm i
  set y := fun i (t : ℝ) =>
    legFoot l (P i) + 3 / 5 * (if (l.portEnd (P i)).2 then t else 1 - t)
  have hy : ∀ i, ∀ t ∈ Icc (0 : ℝ) 1,
      y i t ∈ Icc (legFoot l (P i)) (legFoot l (P i) + 3 / 5) := fun i t ht => by
    simp only [y]
    cases (l.portEnd (P i)).2 <;> simp <;> constructor <;> linarith [ht.1, ht.2]
  set b : Fin (l.bottom.length + l.top.length) → ℝ → TangentBundle (𝓡 3) E3 := fun i t =>
    ⟨!₂[legAbscissa l (P i), y i t, 0], boxFraming l (P i) (y i t)⟩
  refine ⟨_, b, fun i => (l.portEnd (P i)).1, fun i => ?_, fun i j s hs t ht h => ?_, ?_⟩
  · have hyd : ContDiff ℝ ∞ (y i) := by
      simp only [y]
      cases (l.portEnd (P i)).2 <;> simp <;> fun_prop
    have hp : ContDiff ℝ ∞ fun t => (!₂[legAbscissa l (P i), y i t, 0] : E3) :=
      contDiff_piLp 2 |>.2 fun k => by fin_cases k <;> simp <;> fun_prop
    have hτ : ContDiff ℝ ∞ fun t => 11 / 5 * ((2 * (l.portPoint (P i)).2 - 1) * y i t) := by
      fun_prop
    have hn : ContDiff ℝ ∞ fun t =>
        ‖(11 / 5 * ((2 * (l.portPoint (P i)).2 - 1) * y i t)) • legDirection (l.portPoint (P i))‖
          ^ 2 := ContDiff.norm_sq ℝ (hτ.smul contDiff_const)
    have hθ : ContDiff ℝ ∞ fun t => boxBend l (P i) (y i t) :=
      contDiff_legBend.comp (hn.div (hn.add contDiff_const) fun t => by positivity)
    have hw : ContDiffOn ℝ ∞ (fun t => boxFraming l (P i) (y i t)) (Icc 0 1) := by
      refine ((contDiff_const (c := leftSign (l.portEnd (P i)).2 *
        ((1 + ‖legDirection (l.portPoint (P i))‖) / ‖legDirection (l.portPoint (P i))‖))).smul
          (contDiff_piLp 2 |>.2 fun k => ?_)).contDiffOn
      fin_cases k <;> simp <;> fun_prop
    have h := hp.contDiffOn.contMDiffOn.prodMk hw.contMDiffOn
    rw [chartedSpaceSelf_prod] at h
    exact contMDiff_tangentBundleModelSpaceHomeomorph_symm.comp_contMDiffOn h
  · have h0 : legAbscissa l (P i) = legAbscissa l (P j) := by
      simpa [b] using congrArg (fun q : E3 => q 0) h
    have h1 : y i s = y j t := by simpa [b] using congrArg (fun q : E3 => q 1) h
    obtain rfl : i = j := finSumFinEquiv.symm.injective (port_ext l h0 (by
      rcases (height_mem l (hy i s hs)).2.2 with ⟨e, hl⟩ | ⟨e, hl⟩ <;>
        rcases (height_mem l (hy j t ht)).2.2 with ⟨e', hl'⟩ | ⟨e', hl'⟩
      all_goals first | exact e.trans e'.symm | linarith))
    exact congrArg (fun z => (⟨!₂[legAbscissa l (P i), z, 0], boxFraming l (P i) z⟩ :
      TangentBundle (𝓡 3) E3)) h1
  · have hvel : ∀ i, ∀ t ∈ Icc (0 : ℝ) 1,
        ((tangentMapWithin 𝓘(ℝ) (𝓡 3) (fun u => (b i u).proj) (Icc 0 1) ⟨t, (1 : ℝ)⟩).2 : E3) =
          (3 / 5 * -leftSign (l.portEnd (P i)).2) • EuclideanSpace.single (1 : Fin 3) (1 : ℝ) :=
      fun i t ht => by
      show mfderivWithin 𝓘(ℝ) (𝓡 3) (fun u => (b i u).proj) (Icc 0 1) t (1 : ℝ) = _
      rw [mfderivWithin_eq_fderivWithin]
      refine HasDerivWithinAt.derivWithin (f := fun u => (b i u).proj) ?_
        (uniqueDiffOn_Icc zero_lt_one t ht)
      have hd : HasDerivAt (y i) (3 / 5 * -leftSign (l.portEnd (P i)).2) t := by
        simp only [y]
        cases (l.portEnd (P i)).2
        · simpa [leftSign] using
            (((hasDerivAt_id' t).const_sub 1).const_mul (3 / 5 : ℝ)).const_add (legFoot l (P i))
        · simpa [leftSign] using
            ((hasDerivAt_id' t).const_mul (3 / 5 : ℝ)).const_add (legFoot l (P i))
      refine HasDerivAt.hasDerivWithinAt (HasDerivAt.congr_of_eventuallyEq
        (f := fun u => legAbscissa l (P i) • EuclideanSpace.single (0 : Fin 3) (1 : ℝ) +
          y i u • EuclideanSpace.single (1 : Fin 3) (1 : ℝ))
        ((hd.smul_const _).const_add _) (.of_forall fun u => ?_))
      ext k
      fin_cases k <;> simp [b]
    refine Set.ext fun d => ⟨?_, fun hd => ?_⟩
    · rintro ⟨p, z, c, hz, hc, rfl⟩
      obtain ⟨i, rfl⟩ := finSumFinEquiv.symm.surjective p
      refine mem_iUnion.2 ⟨i, if (l.portEnd (P i)).2 then 5 / 3 * (z - legFoot l (P i))
        else 1 - 5 / 3 * (z - legFoot l (P i)), ?_, c / (3 / 5 * -leftSign (l.portEnd (P i)).2),
        ?_, ?_⟩
      · cases (l.portEnd (P i)).2 <;> simp <;> constructor <;> linarith [hz.1, hz.2]
      · have := leftSign_ne_zero (l.portEnd (P i)).2
        rw [div_eq_mul_inv, mul_inv, ← mul_assoc, mul_comm c, mul_assoc, inv_neg]
        refine mul_pos (by norm_num) ?_
        rcases hb : (l.portEnd (P i)).2 <;> simp [P, hb, leftSign] at hc ⊢ <;> linarith
      · have hz' : y i (if (l.portEnd (P i)).2 then 5 / 3 * (z - legFoot l (P i))
            else 1 - 5 / 3 * (z - legFoot l (P i))) = z := by
          simp only [y]
          cases (l.portEnd (P i)).2 <;> simp <;> ring
        rw [hvel i _ (by cases (l.portEnd (P i)).2 <;> simp <;> constructor <;>
          linarith [hz.1, hz.2])]
        simp only [b]
        rw [hz']
        refine Prod.ext rfl (Prod.ext (Bundle.TotalSpace.ext rfl (heq_of_eq ?_)) rfl)
        refine Eq.trans ?_ (smul_smul _ _ (EuclideanSpace.single (1 : Fin 3) (1 : ℝ))).symm
        rw [div_mul_cancel₀ _ (mul_ne_zero (by norm_num) (neg_ne_zero.2 (leftSign_ne_zero _)))]
    · obtain ⟨i, t, ht, c, hc, rfl⟩ := mem_iUnion.1 hd
      refine ⟨P i, y i t, c * (3 / 5 * -leftSign (l.portEnd (P i)).2), hy i t ht, ?_, ?_⟩
      · rw [mul_assoc, mul_assoc]
        exact mul_pos hc (mul_pos (by norm_num)
          (mul_self_pos.2 (neg_ne_zero.2 (leftSign_ne_zero _))))
      · rw [hvel i t ht]
        refine Prod.ext rfl (Prod.ext (Bundle.TotalSpace.ext rfl (heq_of_eq ?_)) rfl)
        exact smul_smul c _ (EuclideanSpace.single (1 : Fin 3) (1 : ℝ))

variable {V : Type u} [CategoryTheory.Category.{v} V] [CategoryTheory.MonoidalCategory V]
  [CategoryTheory.RightRigidCategory V]

/-- In the box the picture is the drawing of the diagram of its coupon. -/
theorem exists_isDrawing_couponPicture (l : CouponLabel V (CouponColour V)) :
    ∃ P : SpacePicture V (CouponColour V), IsDrawing P (couponDiagram l.box) ∧
      (couponPicture l).restrict (ballBox '' closedBox) = P.map ballBox := by
  refine ⟨boxPicture l, ⟨fun z hz => ?_, ?_, isOfArcs_boxPicture l⟩, restrict_eq_map_boxPicture l⟩
  · obtain ⟨h0, h2, h1⟩ := mem_points_boxPicture l hz
    refine ⟨by linarith, ?_, by simp [h2]⟩
    rcases h1 with h1 | ⟨p, -, h1⟩
    · linarith
    · exact abs_le.2 (height_mem l h1).2.1
  set P := boxPicture l
  have hin : ∀ z ∈ P.points, -1 < z 0 ∧ z 0 < 1 := fun z hz => by
    obtain ⟨h, -, -⟩ := mem_points_boxPicture l hz
    exact ⟨by linarith [(abs_le.1 h).1], by linarith [(abs_le.1 h).2]⟩
  have hside : ∀ U : Set E3, (∀ z ∈ U, z 0 < -1 ∨ 1 < z 0) →
      IsVertical (P.restrict U) [] (-1) (3 / 4) := fun U hU => by
    have he : ∀ z ∈ P.points, z ∉ U := fun z hz hm => by
      rcases hU z hm with h | h <;> linarith [hin z hz]
    refine ⟨eq_empty_of_forall_notMem ?_, fun i => i.elim0,
      ⟨fun i => i.elim0, fun i => i.elim0, ?_, ?_⟩, fun i => i.elim0⟩
    · rintro c ⟨hc, q, hq⟩
      exact he _ (Or.inr (mem_iUnion₂.2 ⟨c, hc, q, rfl⟩)) hq
    · refine Eq.trans (eq_empty_of_forall_notMem ?_) (iUnion_eq_empty.2 fun i => i.elim0).symm
      rintro _ ⟨d, ⟨hd, hm⟩, rfl⟩
      exact he _ (Or.inl ⟨d, hd, rfl⟩) hm
    · rintro d ⟨hd, hm⟩
      exact (he _ (Or.inl ⟨d, hd, rfl⟩) hm).elim
  refine ⟨3 / 4, by norm_num, ⟨fun _ => -1, fun _ => 1, continuousOn_const, continuousOn_const,
    fun _ _ => by norm_num, fun z hz _ => ⟨(hin z hz).1.ne', (hin z hz).2.ne⟩,
    hside _ fun z hz => Or.inl hz.2, ?_, hside _ fun z hz => Or.inr hz.2⟩, ?_⟩
  · show IsElementary _ _ _ (.coupon l.box)
    set Q := P.restrict {z | z 1 ∈ Icc (-1 : ℝ) (3 / 4) ∧ -1 < z 0 ∧ z 0 < 1}
    set γ : Fin (l.bottom.length + l.top.length) → ℝ → E3 :=
      fun i y => !₂[legAbscissa l (finSumFinEquiv.symm i), y, 0]
    refine ⟨!₂[-(1 / 20), -(2 / 5), 0], 1 / 10, 4 / 5, γ, by norm_num, by norm_num, by norm_num,
      by norm_num, ?_, ⟨fun i => ?_, fun i y _ => by simp [γ], ?_, ?_⟩, fun i => ?_, fun j => ?_,
      fun i i' h y _ => ?_, fun j j' h y _ => ?_⟩
    · refine inter_eq_left.2 ?_
      rintro c rfl
      refine ⟨⟨(1 / 2, 1 / 2), by constructor <;> constructor <;> norm_num⟩, ?_⟩
      simp only [flatCoupon_square]
      norm_num
    · exact (by fun_prop : Continuous fun y : ℝ => (!₂[legAbscissa l _, y, 0] : E3)).continuousOn
    · refine Set.ext fun z => ⟨?_, fun hz => ?_⟩
      · rintro ⟨_, ⟨⟨p, y, b, hy, -, rfl⟩, hm⟩, rfl⟩
        obtain ⟨i, rfl⟩ := finSumFinEquiv.symm.surjective p
        refine mem_iUnion.2 ⟨i, y, ?_, rfl⟩
        have h1 : y ≤ 3 / 4 := by simpa using hm.1.2
        induction i using Fin.addCases with
        | left j => simp [legFoot, CouponLabel.portPoint] at hy ⊢; constructor <;> linarith
        | right j => simp [legFoot, CouponLabel.portPoint] at hy ⊢; constructor <;> linarith
      · obtain ⟨i, y, hy, rfl⟩ := mem_iUnion.1 hz
        have hy' : y ∈ Icc (legFoot l (finSumFinEquiv.symm i))
            (legFoot l (finSumFinEquiv.symm i) + 3 / 5) ∧ y ∈ Icc (-1 : ℝ) (3 / 4) := by
          induction i using Fin.addCases with
          | left j => simp [legFoot, CouponLabel.portPoint] at hy ⊢; constructor <;> constructor <;>
              linarith
          | right j =>
            simp [legFoot, CouponLabel.portPoint] at hy ⊢
            constructor <;> constructor <;> linarith
        refine ⟨_, ⟨⟨finSumFinEquiv.symm i, y, -leftSign _, hy'.1,
          mul_self_pos.2 (neg_ne_zero.2 (leftSign_ne_zero _)), rfl⟩, ?_⟩, rfl⟩
        have hu := abs_le.1 (abs_legAbscissa_le l (finSumFinEquiv.symm i))
        exact ⟨by simpa using hy'.2, by simp; linarith, by simp; linarith⟩
    · rintro _ ⟨⟨p, y, b, hy, hb, rfl⟩, -⟩
      obtain ⟨⟨hτ, -⟩, -, -⟩ := height_mem l hy
      refine ⟨⟨by simp [coord, boxFraming], ?_⟩, fun i z hz he => ?_⟩
      · simpa [coord] using mul_boxFraming_neg l y hb
      · have e0 : legAbscissa l p = legAbscissa l (finSumFinEquiv.symm i) := by
          simpa [γ] using congrArg (fun q : E3 => q 0) he
        have e1 : y = z := by simpa [γ] using congrArg (fun q : E3 => q 1) he
        subst e1
        have hp : p = finSumFinEquiv.symm i := port_ext l e0 (by
          induction i using Fin.addCases with
          | left j =>
            simp at hz
            rcases (height_mem l hy).2.2 with ⟨e, h⟩ | ⟨e, h⟩
            · simpa [CouponLabel.portPoint] using e
            · linarith [hz.2]
          | right j =>
            simp at hz
            rcases (height_mem l hy).2.2 with ⟨e, h⟩ | ⟨e, h⟩
            · linarith [hz.1]
            · simpa [CouponLabel.portPoint] using e)
        subst hp
        have hend : l.portEnd (finSumFinEquiv.symm i) = Fin.append l.bottom.get l.top.get i := by
          induction i using Fin.addCases with
          | left j => simp [CouponLabel.portEnd]
          | right j => simp [CouponLabel.portEnd]
        rw [← hend]
        refine ⟨rfl, ?_⟩
        simp [coord]
        rcases hk : (l.portEnd (finSumFinEquiv.symm i)).2 <;> simp [hk, leftSign] at hb ⊢ <;>
          linarith
    · rw [flatCoupon_square]
      simp [γ, legAbscissa, CouponLabel.portPoint]
    · rw [flatCoupon_square]
      simp [γ, legAbscissa, CouponLabel.portPoint]
      norm_num
    · simp [γ, legAbscissa, CouponLabel.portPoint]
      gcongr
      exact h
    · simp [γ, legAbscissa, CouponLabel.portPoint]
      gcongr
      exact h
  · simp only [IsWordPicture, SlicedTangle.Slice.tgt, SlicedTangle.Generator.tgt,
      List.nil_append, List.append_nil]
    refine ⟨eq_empty_of_forall_notMem ?_, fun j y => !₂[legAbscissa l (.inr j), y, 0],
      ⟨fun j => ?_, fun j y _ => by simp, ?_, ?_⟩, fun i i' h y _ => ?_⟩
    · rintro c ⟨hc, q, hq⟩
      obtain rfl := mem_singleton_iff.1 hc
      have := hq.1
      simp only [flatCoupon_square] at this
      simp at this
      have h2 : (q : ℝ × ℝ).2 ≤ 1 := q.2.2.2
      linarith
    · exact (by fun_prop : Continuous fun y : ℝ => (!₂[legAbscissa l _, y, 0] : E3)).continuousOn
    · refine Set.ext fun z => ⟨?_, fun hz => ?_⟩
      · rintro ⟨_, ⟨⟨p, y, b, hy, -, rfl⟩, hm⟩, rfl⟩
        have h1 : 3 / 4 ≤ y ∧ y ≤ 1 := by simpa using hm
        obtain j | j := p
        · simp [legFoot, CouponLabel.portPoint] at hy
          linarith
        · exact mem_iUnion.2 ⟨j, y, h1, rfl⟩
      · obtain ⟨j, y, hy, rfl⟩ := mem_iUnion.1 hz
        refine ⟨_, ⟨⟨.inr j, y, -leftSign _, ?_,
          mul_self_pos.2 (neg_ne_zero.2 (leftSign_ne_zero _)), rfl⟩, by simpa using hy⟩, rfl⟩
        simp [legFoot, CouponLabel.portPoint]
        constructor <;> linarith [hy.1, hy.2]
    · rintro _ ⟨⟨p, y, b, hy, hb, rfl⟩, hm⟩
      obtain ⟨⟨hτ, -⟩, -, -⟩ := height_mem l hy
      have h1 : 3 / 4 ≤ y ∧ y ≤ 1 := by simpa using hm
      obtain i | i := p
      · simp [legFoot, CouponLabel.portPoint] at hy
        linarith
      refine ⟨⟨by simp [coord, boxFraming], ?_⟩, fun j z hz he => ?_⟩
      · simpa [coord] using mul_boxFraming_neg l y hb
      · obtain rfl : i = j := Sum.inr_injective (port_ext l
          (by simpa using congrArg (fun q : E3 => q 0) he) (by simp [CouponLabel.portPoint]))
        refine ⟨rfl, ?_⟩
        simp [coord, CouponLabel.portEnd] at hb ⊢
        rcases hk : (l.top[(i : ℕ)]).2 <;> simp [hk, leftSign] at hb ⊢ <;> linarith
    · simp [legAbscissa, CouponLabel.portPoint]
      gcongr
      exact h

end Drawing

end Skein

end Canon

end
