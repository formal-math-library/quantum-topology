import Canon.Other.Proofs.Lemmas.Skein.Finiteness.FanArcProperties
import Canon.Other.Proofs.Lemmas.Skein.Finiteness.StateDrawing
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-!
# The legs and arcs at a vertex

The legs of a row at a vertex are met in the order of their polar angles, within less than a full
turn, and a point of the shadow determines the polar angle and the depth. Since arcs under others
are less deep, the shadows of the arcs of a crossingless matching are disjoint.
-/

noncomputable section

open Set Real
open scoped Manifold ContDiff

namespace Canon.PlanarMatching

/-- Arcs of a row do not cross. -/
theorem rowMap_noncrossing {n : ℕ} (D : PlanarMatching 0 n) (i k : Fin n) (h₁ : i < k)
    (h₂ : k < D.rowMap i) : ¬D.rowMap i < D.rowMap k := fun h₃ => by
  refine D.noncrossing (.inr (D.rowMap k)) (.inr (D.rowMap i)) ?_
  rw [partner_inr_eq, partner_inr_eq, rowMap_involutive, rowMap_involutive]
  have := (D.rowMap k).isLt
  simp only [boundaryPosition_inr]
  omega

end Canon.PlanarMatching

namespace Canon.Skein

/-- The arctangent is no larger than its argument. -/
theorem abs_arctan_le_abs (x : ℝ) : |arctan x| ≤ |x| := by
  have key : ∀ y : ℝ, 0 ≤ y → arctan y ≤ y := fun y hy => by
    have h := Real.le_tan (Real.arctan_nonneg.2 hy) (Real.arctan_lt_pi_div_two y)
    rwa [Real.tan_arctan] at h
  rcases le_total 0 x with h | h
  · rw [abs_of_nonneg (Real.arctan_nonneg.2 h), abs_of_nonneg h]
    exact key x h
  · have := key (-x) (neg_nonneg.2 h)
    rw [Real.arctan_neg] at this
    rw [abs_of_nonpos (Real.arctan_le_zero.2 h), abs_of_nonpos h]
    exact this

/-- The numbers of a row give admissible depth intervals. -/
theorem isArcInterval_row {n : ℕ} (i j : Fin n) :
    IsArcInterval (rowDepth i j) (rowGap n) := by
  have hi : (i : ℝ) + 1 ≤ n := by exact_mod_cast i.isLt
  have hj : (j : ℝ) + 1 ≤ n := by exact_mod_cast j.isLt
  have hn : (0 : ℝ) < n + 1 := by positivity
  have h1 : |(i : ℝ) - j| < n + 1 :=
    abs_lt.2 ⟨by linarith [(i : ℕ).cast_nonneg (α := ℝ)], by
      linarith [(j : ℕ).cast_nonneg (α := ℝ)]⟩
  have h2 : 0 ≤ |(i : ℝ) - j| / (n + 1) := by positivity
  have h3 : rowGap n ≤ 1 / 64 := by
    rw [rowGap, div_le_div_iff₀ (by positivity) (by norm_num)]
    linarith
  refine ⟨?_, by unfold rowGap; positivity, ?_⟩
  · rw [rowDepth]
    have := (div_lt_one hn).2 h1
    linarith
  · rw [rowDepth]
    linarith

/-- A point on a polar ray near the centre and a point over a leg coincide only if the polar
angle is that of the leg and the depths agree. -/
theorem eq_of_ray_eq_leg {θ ρ ρ' : ℝ} {P : ℝ × ℝ} (hP : |P.2| ≤ 1 / 32) (hρ : 0 < ρ)
    (hρ' : 0 < ρ') (h8 : ρ ≤ 1 / 8) (h : ρ • radialVector θ = fanPoint P ρ' (legAngle P)) :
    radialVector θ = radialVector (legAngle P) ∧ ρ = ρ' := by
  have hn : ∀ φ, ‖radialVector φ‖ = 1 := fun φ => by
    simp [radialVector, EuclideanSpace.norm_eq, Fin.sum_univ_three]
  obtain ⟨μ, hμ, hμ0, -, hA, -, -⟩ := coord_fanPoint_legAngle P ρ' hρ'
  set k := √(1 + (2 * P.2) ^ 2) with hk
  have hk1 : 1 ≤ k := Real.one_le_sqrt.2 (by nlinarith [sq_nonneg (2 * P.2)])
  have hk2 : k ≤ 2 := by
    rw [hk, Real.sqrt_le_left (by norm_num)]
    nlinarith [sq_abs P.2, abs_nonneg P.2]
  obtain ⟨⟨hw0, hw1⟩, hw8, -⟩ := legWeight_spec ρ'
  have hμk : 1 ≤ μ * k := by
    rw [hμ, add_mul, div_mul_cancel₀ _ (by linarith)]
    nlinarith
  have hnorm : ρ = ‖fanPoint P ρ' (legAngle P)‖ := by
    rw [← h, norm_smul, hn, Real.norm_eq_abs, abs_of_pos hρ, mul_one]
  have hAle : ρ' * μ ≤ ρ := by
    rw [← hA, hnorm]
    exact GraphModel.sq_coord_le _ _
  have hρ4 : ρ' ≤ 1 / 2 := by
    nlinarith [mul_le_mul_of_nonneg_right hAle (zero_le_one.trans hk1)]
  have hfan : fanPoint P ρ' (legAngle P) = (ρ' * (μ * k)) • radialVector (legAngle P) := by
    have hc : μ * k = (1 - legWeight ρ') + legWeight ρ' * k := by
      rw [hμ, add_mul, div_mul_cancel₀ _ (by linarith)]
      ring
    rw [hc, fanPoint, (legSpread_spec hρ').2.1 hρ4]
    have hr := radialVector_legAngle P
    rw [← hk] at hr
    rw [show (ρ' * (1 - legWeight ρ' + legWeight ρ' * k)) • radialVector (legAngle P) =
      ((1 - legWeight ρ') * ρ') • radialVector (legAngle P) +
        (legWeight ρ' * ρ') • (k • radialVector (legAngle P)) by module, hr]
    module
  rw [hfan, norm_smul, hn, Real.norm_eq_abs, abs_of_pos (by positivity), mul_one] at hnorm
  have hρ8 : ρ' ≤ 1 / 8 := by nlinarith
  rw [fanPoint_of_le _ _ hρ8] at h
  rw [hμ, hw8 hρ8, zero_add, sub_zero, one_div, inv_mul_cancel₀ (by linarith), mul_one] at hnorm
  subst hnorm
  exact ⟨smul_right_injective _ hρ.ne' h, rfl⟩

/-- One arc has every angle and depth once. -/
theorem arcTime_eq_of_coord_eq {n : ℕ} (D : PlanarMatching 0 n) {θ : Fin n → ℝ}
    (hmono : StrictMono θ) {i : Fin n} {t u : ℝ} (ht : t ∈ Icc (0 : ℝ) 1)
    (hu : u ∈ Icc (0 : ℝ) 1)
    (hθ : (1 - arcShare t) * θ i + arcShare t * θ (D.rowMap i) =
      (1 - arcShare u) * θ i + arcShare u * θ (D.rowMap i))
    (hρ : arcDepth (rowDepth i (D.rowMap i)) (rowGap n) t =
      arcDepth (rowDepth i (D.rowMap i)) (rowGap n) u) : t = u := by
  have hD := isArcInterval_row i (D.rowMap i)
  have hanti := strictAntiOn_arcDepth hD
  have hfold : ∀ {x : ℝ}, x ∈ Icc (0 : ℝ) 1 → min x (1 - x) ∈ Icc (0 : ℝ) (1 / 2) ∧
      arcDepth (rowDepth i (D.rowMap i)) (rowGap n) (min x (1 - x)) =
        arcDepth (rowDepth i (D.rowMap i)) (rowGap n) x := fun {x} hx => by
    rcases le_total x (1 / 2) with h | h
    · rw [min_eq_left (by linarith)]
      exact ⟨⟨hx.1, h⟩, rfl⟩
    · rw [min_eq_right (by linarith)]
      exact ⟨⟨by linarith [hx.2], by linarith⟩,
        (arcDepth_spec hD (t := x) (by linarith) (by linarith [hx.2])).1⟩
  have hm := hanti.injOn (hfold ht).1 (hfold hu).1
    (by rw [(hfold ht).2, (hfold hu).2, hρ])
  have hne : θ i ≠ θ (D.rowMap i) := fun e => D.rowMap_ne i (hmono.injective e).symm
  have hs : arcShare t = arcShare u :=
    mul_left_cancel₀ (sub_ne_zero.2 hne) (by linear_combination -hθ)
  rcases eq_or_ne u (1 - t) with rfl | hut
  · rw [(arcShare_spec t).2.2.2] at hs
    have hhalf : arcShare t = 1 / 2 := by linarith
    have key : ∀ x : ℝ, x < 1 / 2 → arcShare x < 1 / 2 := fun x hx =>
      Canon.smoothTransition_lt_half (by linarith)
    rcases lt_trichotomy t (1 / 2) with h | h | h
    · exact absurd hhalf (key t h).ne
    · linarith
    · have := key (1 - t) (by linarith)
      rw [(arcShare_spec t).2.2.2, hhalf] at this
      norm_num at this
  · rcases le_total t (1 - t) with h1 | h1 <;> rcases le_total u (1 - u) with h2 | h2 <;>
      simp only [h1, h2, min_eq_left, min_eq_right] at hm <;>
      first | linarith | exact absurd (by linarith) hut

/-- An arc under another is less deep by more than the thickness of its annulus. -/
theorem rowDepth_add_lt {n : ℕ} (D : PlanarMatching 0 n) {x y : Fin n}
    (hl : min x (D.rowMap x) < min y (D.rowMap y))
    (hr : max y (D.rowMap y) < max x (D.rowMap x)) :
    rowDepth x (D.rowMap x) + rowGap n < rowDepth y (D.rowMap y) := by
  have e : ∀ z : Fin n, |(z : ℝ) - (D.rowMap z : ℕ)| =
      ((max z (D.rowMap z)).val : ℝ) - (min z (D.rowMap z)).val := fun z => by
    rcases le_total z (D.rowMap z) with h | h
    · rw [max_eq_right h, min_eq_left h, abs_of_nonpos (sub_nonpos.2 (by exact_mod_cast h))]
      ring
    · rw [max_eq_left h, min_eq_right h, abs_of_nonneg (sub_nonneg.2 (by exact_mod_cast h))]
  have hl' : ((min x (D.rowMap x)).val : ℝ) + 1 ≤ (min y (D.rowMap y)).val := by
    exact_mod_cast hl
  have hr' : ((max y (D.rowMap y)).val : ℝ) + 1 ≤ (max x (D.rowMap x)).val := by
    exact_mod_cast hr
  simp only [rowDepth, rowGap, e]
  rw [← sub_pos]
  field_simp
  linarith

/-- Two different arcs of a row are side by side or one is under the other. -/
theorem row_cases {n : ℕ} (D : PlanarMatching 0 n) {i k : Fin n} (h1 : ¬k = i)
    (h2 : ¬k = D.rowMap i) :
    max i (D.rowMap i) < min k (D.rowMap k) ∨ max k (D.rowMap k) < min i (D.rowMap i) ∨
      (min i (D.rowMap i) < min k (D.rowMap k) ∧ max k (D.rowMap k) < max i (D.rowMap i)) ∨
      (min k (D.rowMap k) < min i (D.rowMap i) ∧ max i (D.rowMap i) < max k (D.rowMap k)) := by
  have hinv : ∀ z, D.rowMap (D.rowMap z) = z := D.rowMap_involutive
  have hmin : ∀ z, D.rowMap (min z (D.rowMap z)) = max z (D.rowMap z) := fun z => by
    rcases le_total z (D.rowMap z) with h | h <;> simp [h, hinv]
  have hlt : ∀ z, min z (D.rowMap z) < max z (D.rowMap z) := fun z =>
    min_lt_max.2 (D.rowMap_ne z).symm
  have hne : ∀ {z w}, z = i ∨ z = D.rowMap i → w = k ∨ w = D.rowMap k → z ≠ w := by
    rintro z w (rfl | rfl) (rfl | rfl) e
    · exact h1 e.symm
    · exact h2 (by rw [e, hinv])
    · exact h2 e.symm
    · exact h1 (D.rowMap_involutive.injective e.symm)
  have n1 := D.rowMap_noncrossing (min i (D.rowMap i)) (min k (D.rowMap k))
  have n2 := D.rowMap_noncrossing (min k (D.rowMap k)) (min i (D.rowMap i))
  rw [hmin i, hmin k] at n1 n2
  have e1 := hne (min_choice i (D.rowMap i)) (min_choice k (D.rowMap k))
  have e2 := hne (min_choice i (D.rowMap i)) (max_choice k (D.rowMap k))
  have e3 := hne (max_choice i (D.rowMap i)) (min_choice k (D.rowMap k))
  have e4 := hne (max_choice i (D.rowMap i)) (max_choice k (D.rowMap k))
  have l1 := hlt i
  have l2 := hlt k
  revert n1 n2 e1 e2 e3 e4 l1 l2
  generalize min i (D.rowMap i) = a
  generalize max i (D.rowMap i) = a'
  generalize min k (D.rowMap k) = b
  generalize max k (D.rowMap k) = b'
  simp only [Fin.lt_def, ne_eq, Fin.ext_iff]
  omega

/-- Two points of arcs of a matching with one polar angle and depth are one point of one arc, read
in either direction. -/
theorem eq_or_reversed_of_coord_eq {n : ℕ} (D : PlanarMatching 0 n) {θ : Fin n → ℝ}
    (hmono : StrictMono θ) {i k : Fin n} {t u : ℝ} (ht : t ∈ Icc (0 : ℝ) 1)
    (hu : u ∈ Icc (0 : ℝ) 1)
    (hθ : (1 - arcShare t) * θ i + arcShare t * θ (D.rowMap i) =
      (1 - arcShare u) * θ k + arcShare u * θ (D.rowMap k))
    (hρ : arcDepth (rowDepth i (D.rowMap i)) (rowGap n) t =
      arcDepth (rowDepth k (D.rowMap k)) (rowGap n) u) :
    i = k ∧ t = u ∨ k = D.rowMap i ∧ u = 1 - t := by
  by_cases h1 : k = i
  · subst h1
    exact .inl ⟨rfl, arcTime_eq_of_coord_eq D hmono ht hu hθ hρ⟩
  by_cases h2 : k = D.rowMap i
  · subst h2
    refine .inr ⟨rfl, ?_⟩
    rw [D.rowMap_involutive] at hθ hρ
    have hD := isArcInterval_row (D.rowMap i) i
    have hsym : rowDepth (D.rowMap i) i = rowDepth i (D.rowMap i) := by
      rw [rowDepth, rowDepth, abs_sub_comm]
    have := arcTime_eq_of_coord_eq D hmono ht (u := 1 - u) ⟨by linarith [hu.2], by linarith [hu.1]⟩
      (hθ.trans (by rw [(arcShare_spec u).2.2.2]; ring))
      (hρ.trans ((arcDepth_spec hD (by linarith [hu.1]) (by linarith [hu.2])).1.symm.trans
        (by rw [hsym])))
    linarith
  exfalso
  -- the angle lies between the ends, and off them the depth is close to the depth of the arc
  have bounds : ∀ (x : Fin n) {t : ℝ}, t ∈ Icc (0 : ℝ) 1 →
      θ (min x (D.rowMap x)) ≤ (1 - arcShare t) * θ x + arcShare t * θ (D.rowMap x) ∧
      (1 - arcShare t) * θ x + arcShare t * θ (D.rowMap x) ≤ θ (max x (D.rowMap x)) ∧
      rowDepth x (D.rowMap x) ≤ arcDepth (rowDepth x (D.rowMap x)) (rowGap n) t ∧
      ((1 - arcShare t) * θ x + arcShare t * θ (D.rowMap x) ≠ θ x →
        (1 - arcShare t) * θ x + arcShare t * θ (D.rowMap x) ≠ θ (D.rowMap x) →
        arcDepth (rowDepth x (D.rowMap x)) (rowGap n) t ≤ rowDepth x (D.rowMap x) + rowGap n) := by
    intro x t ht
    obtain ⟨s0, s1⟩ := (arcShare_spec t).1
    obtain ⟨-, hlow, -, -, hmid⟩ := arcDepth_spec (isArcInterval_row x (D.rowMap x)) (t := t)
      (by linarith [ht.1]) (by linarith [ht.2])
    refine ⟨?_, ?_, hlow, fun e1 e2 => hmid ?_ ?_⟩
    · rw [hmono.monotone.map_min]
      nlinarith [min_le_left (θ x) (θ (D.rowMap x)), min_le_right (θ x) (θ (D.rowMap x))]
    · rw [hmono.monotone.map_max]
      nlinarith [le_max_left (θ x) (θ (D.rowMap x)), le_max_right (θ x) (θ (D.rowMap x))]
    · by_contra hh
      exact e1 (by rw [(arcShare_spec t).2.1 (by linarith)]; ring)
    · by_contra hh
      exact e2 (by rw [(arcShare_spec t).2.2.1 (by linarith)]; ring)
  obtain ⟨a1, a2, a3, a4⟩ := bounds i ht
  obtain ⟨b1, b2, b3, b4⟩ := bounds k hu
  have hcases := row_cases D h1 h2
  rcases hcases with h | h | ⟨hl, hr⟩ | ⟨hl, hr⟩
  · linarith [hmono h]
  · linarith [hmono h]
  · have hlo := hmono hl
    have hhi := hmono hr
    have hin : ∀ e, e = θ i ∨ e = θ (D.rowMap i) →
        (1 - arcShare t) * θ i + arcShare t * θ (D.rowMap i) ≠ e := fun e he heq => by
      rcases le_total i (D.rowMap i) with h | h <;>
        simp only [h, min_eq_left, min_eq_right, max_eq_left, max_eq_right] at hlo hhi <;>
        rcases he with rfl | rfl <;> linarith
    linarith [a4 (hin _ (.inl rfl)) (hin _ (.inr rfl)), rowDepth_add_lt D hl hr]
  · have hlo := hmono hl
    have hhi := hmono hr
    have hin : ∀ e, e = θ k ∨ e = θ (D.rowMap k) →
        (1 - arcShare u) * θ k + arcShare u * θ (D.rowMap k) ≠ e := fun e he heq => by
      rcases le_total k (D.rowMap k) with h | h <;>
        simp only [h, min_eq_left, min_eq_right, max_eq_left, max_eq_right] at hlo hhi <;>
        rcases he with rfl | rfl <;> linarith
    linarith [b4 (hin _ (.inl rfl)) (hin _ (.inr rfl)), rowDepth_add_lt D hl hr]

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {o : ManifoldOrientation I M}

namespace GraphModel

variable {Γ : GraphModel o} {c : ℝ}

/-- The reduced angle of a port has the same coordinates. -/
theorem coord_portAngle (x : Γ.Edge × Bool) (q : EuclideanSpace ℝ (Fin 3)) :
    axialCoord (Γ.portAngle x) q = axialCoord (Γ.angle x) q ∧
      lateralCoord (Γ.portAngle x) q = lateralCoord (Γ.angle x) q := by
  have h0 : Real.cos (Γ.portAngle x) = Real.cos (Γ.angle x) := by
    rw [← Real.Angle.cos_coe, Γ.coe_portAngle, Real.Angle.cos_coe]
  have h1 : Real.sin (Γ.portAngle x) = Real.sin (Γ.angle x) := by
    rw [← Real.Angle.sin_coe, Γ.coe_portAngle, Real.Angle.sin_coe]
  simp [axialCoord_apply, lateralCoord_apply, h0, h1]

/-- Two ports at a vertex share no direction up to twice the width of a channel. -/
theorem eq_of_common_direction (hc : Γ.IsNarrow c) {x y : Γ.Edge × Bool}
    (hv : Γ.endPoint x = Γ.endPoint y) {φ : ℝ} (hx : |Real.sin (φ - Γ.portAngle x)| ≤ 4 * c)
    (hx' : 1 / 2 ≤ Real.cos (φ - Γ.portAngle x)) (hy : |Real.sin (φ - Γ.portAngle y)| ≤ 4 * c)
    (hy' : 0 ≤ Real.cos (φ - Γ.portAngle y)) : x = y := by
  have key : ∀ α, axialCoord α ((1 / 2 : ℝ) • radialVector φ) = Real.cos (φ - α) / 2 ∧
      lateralCoord α ((1 / 2 : ℝ) • radialVector φ) = Real.sin (φ - α) / 2 := fun α => by
    simp [axialCoord_apply, lateralCoord_apply, radialVector, Real.cos_sub, Real.sin_sub]
    constructor <;> ring
  refine hc.separated x y hv ((1 / 2 : ℝ) • radialVector φ) ?_ ?_ ?_ ?_ <;>
    simp only [← (coord_portAngle _ _).1, ← (coord_portAngle _ _).2, key, abs_div,
      abs_two] <;>
    linarith [abs_nonneg (Real.sin (φ - Γ.portAngle x))]

/-- Reduced angles of different ports at a vertex differ by more than four widths, both ways
round. -/
theorem lt_portAngle_sub (hc : Γ.IsNarrow c) {x y : Γ.Edge × Bool}
    (hv : Γ.endPoint x = Γ.endPoint y) (h : Γ.portAngle x < Γ.portAngle y) :
    8 * c < Γ.portAngle y - Γ.portAngle x ∧ Γ.portAngle y - Γ.portAngle x < 2 * π - 8 * c := by
  have hxy : x ≠ y := fun e => (e ▸ h).ne rfl
  have hc32 := hc.le_one
  have hsin : ∀ u : ℝ, |u| ≤ 4 * c → |Real.sin u| ≤ 4 * c ∧ 1 / 2 ≤ Real.cos u := fun u hu =>
    ⟨(abs_sin_le_abs).trans hu, by
      nlinarith [one_sub_sq_div_two_le_cos (x := u), sq_abs u, abs_nonneg u]⟩
  set d := Γ.portAngle y - Γ.portAngle x with hd
  have hd0 : 0 < d := by simp only [hd]; linarith
  constructor <;> by_contra hh <;> push Not at hh
  · obtain ⟨s1, s2⟩ := hsin (d / 2) (by rw [abs_of_nonneg (by linarith)]; linarith)
    refine hxy (eq_of_common_direction hc hv (φ := Γ.portAngle x + d / 2) ?_ ?_ ?_ ?_) <;>
      simp only [add_sub_cancel_left, show Γ.portAngle x + d / 2 - Γ.portAngle y = -(d / 2) by
        rw [hd]; ring, Real.sin_neg, Real.cos_neg, abs_neg] <;> linarith
  · have hd2 : d ≤ 2 * π := by linarith [(Γ.portAngle_mem y).2, (Γ.portAngle_mem x).1, hd]
    set u := (2 * π - d) / 2 with hu
    obtain ⟨s1, s2⟩ := hsin u (by rw [abs_of_nonneg (by simp only [hu]; linarith)]; linarith)
    refine hxy (eq_of_common_direction hc hv (φ := Γ.portAngle x - u) ?_ ?_ ?_ ?_) <;>
      simp only [show Γ.portAngle x - u - Γ.portAngle x = -u by ring,
        show Γ.portAngle x - u - Γ.portAngle y = u - 2 * π by rw [hu, hd]; ring, Real.sin_neg,
        Real.cos_neg, abs_neg, Real.sin_sub_two_pi, Real.cos_sub_two_pi] <;> linarith

/-- Two legs with a common shadow point belong to one port. -/
theorem eq_of_leg_coord (hc : Γ.IsNarrow c) {x y : Γ.Edge × Bool}
    (hv : Γ.endPoint x = Γ.endPoint y) {q : EuclideanSpace ℝ (Fin 3)} {τ τ' ρ ρ' μ μ' : ℝ}
    (hρ : 0 < ρ) (hμ0 : 0 < μ) (hμ1 : μ ≤ 1)
    (hμ : μ = legWeight ρ + (1 - legWeight ρ) / √(1 + (2 * τ) ^ 2)) (hτ : |τ| < c)
    (hA : axialCoord (Γ.portAngle x) q = ρ * μ)
    (hL : lateralCoord (Γ.portAngle x) q = τ * legSpread ρ * μ)
    (hρ' : 0 < ρ') (hμ0' : 0 < μ') (hμ1' : μ' ≤ 1) (hτ' : |τ'| < c)
    (hA' : axialCoord (Γ.portAngle y) q = ρ' * μ')
    (hL' : lateralCoord (Γ.portAngle y) q = τ' * legSpread ρ' * μ') (hz : q 2 = 0) : x = y := by
  have hc0 := hc.pos
  have hb : ∀ {τ ρ μ : ℝ}, 0 < ρ → 0 < μ → μ ≤ 1 → |τ| < c →
      |τ * legSpread ρ * μ| ≤ 2 * c ∧ (ρ ≤ 1 / 2 → |τ * legSpread ρ * μ| ≤ 2 * c * (ρ * μ)) := by
    intro τ ρ μ hρ hμ0 hμ1 hτ
    obtain ⟨⟨hs0, hs1⟩, hs2, -⟩ := legSpread_spec hρ
    rw [abs_mul, abs_mul, abs_of_pos hs0, abs_of_pos hμ0]
    refine ⟨?_, fun h => ?_⟩
    · nlinarith [mul_le_mul hτ.le hs1 hs0.le hc0.le, abs_nonneg τ, mul_pos hc0 hs0]
    · rw [hs2 h]
      nlinarith [mul_pos hρ hμ0, mul_le_mul_of_nonneg_right hτ.le (mul_pos hρ hμ0).le]
  rcases le_or_gt (1 / 4) (ρ * μ) with h4 | h4
  · refine hc.separated x y hv q ?_ ?_ ?_ ?_ <;>
      simp only [← (coord_portAngle _ _).1, ← (coord_portAngle _ _).2, hA, hL, hA', hL']
    · exact (hb hρ hμ0 hμ1 hτ).1
    · exact h4
    · exact (hb hρ' hμ0' hμ1' hτ').1
    · positivity
  -- near the centre both points are scaled out
  have hhalf : ∀ {τ ρ μ : ℝ}, μ = legWeight ρ + (1 - legWeight ρ) / √(1 + (2 * τ) ^ 2) →
      |τ| < c → 1 / 2 ≤ μ := by
    intro τ ρ μ hμ hτ
    obtain ⟨⟨hw0, hw1⟩, -⟩ := legWeight_spec ρ
    have hk : √(1 + (2 * τ) ^ 2) ≤ 2 := by
      rw [Real.sqrt_le_left (by norm_num)]
      nlinarith [hc.le_one, sq_abs τ, abs_nonneg τ]
    have hk0 : (0 : ℝ) < √(1 + (2 * τ) ^ 2) := Real.sqrt_pos.2 (by positivity)
    have : (1 - legWeight ρ) / 2 ≤ (1 - legWeight ρ) / √(1 + (2 * τ) ^ 2) :=
      div_le_div_of_nonneg_left (by linarith) hk0 hk
    linarith
  have hs : ρ ≤ 1 / 2 := by nlinarith [hhalf hμ hτ]
  set A := ρ * μ
  have hA0 : 0 < A := by positivity
  have hL2 := (hb hρ hμ0 hμ1 hτ).2 hs
  have hq : ‖q‖ ^ 2 ≤ (2 * A) ^ 2 := by
    rw [norm_sq_eq_coord (Γ.portAngle x), hA, hL, hz, ← sq_abs (τ * legSpread ρ * μ)]
    nlinarith [pow_le_pow_left₀ (abs_nonneg _) hL2 2, hc.le_one, sq_nonneg A, mul_self_le_mul_self
      hc0.le hc.le_one]
  have hA'le : ρ' * μ' ≤ 2 * A :=
    hA' ▸ (sq_coord_le _ _).trans ((sq_le_sq₀ (norm_nonneg _) (by positivity)).1 hq)
  have hL2' : |τ' * legSpread ρ' * μ'| ≤ 2 * c * (ρ' * μ') := by
    rcases le_or_gt ρ' (1 / 2) with h | h
    · exact (hb hρ' hμ0' hμ1' hτ').2 h
    · obtain ⟨⟨hs0, -⟩, -⟩ := legSpread_spec hρ'
      have hsp : legSpread ρ' ≤ 2 * ρ' := by
        have := (legLevel_spec ρ').1
        unfold legSpread
        linarith [mul_nonneg this.1 (show 0 ≤ 2 * ρ' - 1 by linarith)]
      rw [abs_mul, abs_mul, abs_of_pos hs0, abs_of_pos hμ0']
      calc |τ'| * legSpread ρ' * μ' ≤ c * (2 * ρ') * μ' := by gcongr
        _ = 2 * c * (ρ' * μ') := by ring
  refine hc.separated x y hv ((1 / (4 * A)) • q) ?_ ?_ ?_ ?_ <;>
    simp only [← (coord_portAngle _ _).1, ← (coord_portAngle _ _).2, map_smul, hA, hL, hA', hL',
      smul_eq_mul, abs_mul (1 / (4 * A)), abs_of_pos (show 0 < 1 / (4 * A) by positivity)]
  · calc 1 / (4 * A) * |τ * legSpread ρ * μ| ≤ 1 / (4 * A) * (2 * c * A) := by gcongr
      _ ≤ 2 * c := by field_simp; linarith
  · field_simp; linarith
  · calc 1 / (4 * A) * |τ' * legSpread ρ' * μ'| ≤ 1 / (4 * A) * (2 * c * (2 * A)) := by
          refine mul_le_mul_of_nonneg_left (hL2'.trans ?_) (by positivity)
          gcongr
      _ ≤ 2 * c := by field_simp; linarith
  · positivity

variable (Γ) {a : Γ.Edge → ℕ}

/-- The legs are thin and off their rays, on the side of their ends. -/
theorem endLeg_spec (hc : Γ.IsNarrow c) (x : Γ.StrandEnd a) :
    |(Γ.endLeg c x).2| < c ∧ (Γ.endLeg c x).2 ≠ 0 ∧
      Real.sign (Γ.endLeg c x).2 = -endSign x.1.2 ∧ |(Γ.endLeg c x).2| ≤ 1 / 32 ∧
      |legAngle (Γ.endLeg c x) - Γ.portAngle x.1| < 2 * c := by
  obtain ⟨h0, h1⟩ := strandOffset_mem hc.pos x.1.2 x.2
  have habs : |(Γ.endLeg c x).2| = -(endSign x.1.2 * strandOffset c x.1.2 x.2) := by
    show |strandOffset c x.1.2 x.2| = _
    rw [← abs_of_pos h0, abs_neg, abs_mul, (endSign_sq _).2, one_mul]
  have h1 : -(endSign x.1.2 * strandOffset c x.1.2 x.2) < c := h1.trans (half_lt_self hc.pos)
  refine ⟨habs ▸ h1, fun h => ?_, ?_, (habs ▸ h1.le).trans hc.le_one, ?_⟩
  · rw [h, abs_zero] at habs
    linarith
  · show Real.sign (strandOffset c x.1.2 x.2) = _
    rcases hs : x.1.2 with _ | _ <;> simp only [hs, endSign] at h0 ⊢ <;> simp at h0 ⊢
    · exact Real.sign_of_pos (by linarith)
    · exact Real.sign_of_neg (by linarith)
  · rw [legAngle, show (Γ.endLeg c x).1 = Γ.portAngle x.1 from rfl, add_sub_cancel_left]
    refine lt_of_le_of_lt ?_ (show |2 * (Γ.endLeg c x).2| < 2 * c by
      rw [abs_mul, abs_two]; linarith [habs ▸ h1])
    exact abs_arctan_le_abs _

/-- The polar angles of the legs increase along a row and stay within less than a full turn. -/
theorem legAngle_endAt (hc : Γ.IsNarrow c) (v : Γ.Vertex)
    {i j : Fin (∑ k, Γ.portSizes a v k)} (h : i < j) :
    legAngle (Γ.endLeg c (Γ.endAt v i)) < legAngle (Γ.endLeg c (Γ.endAt v j)) ∧
      legAngle (Γ.endLeg c (Γ.endAt v j)) - legAngle (Γ.endLeg c (Γ.endAt v i)) < 2 * π := by
  obtain ⟨⟨p, k⟩, rfl⟩ := finSigmaFinEquiv.surjective i
  obtain ⟨⟨p', k'⟩, rfl⟩ := finSigmaFinEquiv.surjective j
  have hi := (Γ.endLeg_spec hc (Γ.endAt v (finSigmaFinEquiv ⟨p, k⟩))).2.2.2.2
  have hj := (Γ.endLeg_spec hc (Γ.endAt v (finSigmaFinEquiv ⟨p', k'⟩))).2.2.2.2
  rw [Γ.endAt_finSigmaFinEquiv] at hi hj
  rw [Γ.endAt_finSigmaFinEquiv, Γ.endAt_finSigmaFinEquiv]
  rcases lt_trichotomy p p' with hp | rfl | hp
  · obtain ⟨g1, g2⟩ := lt_portAngle_sub hc ((Γ.portOrder v p).2.trans (Γ.portOrder v p').2.symm)
      (Γ.portAngle_portOrder_strictMono v hp)
    rw [abs_lt] at hi hj
    constructor <;> linarith
  · have hk : k < k' := by
      rw [Fin.lt_def, finSigmaFinEquiv_apply, finSigmaFinEquiv_apply] at h
      rw [Fin.lt_def]
      simp only at h
      omega
    constructor
    · exact add_lt_add_right (Real.arctan_strictMono
        (mul_lt_mul_of_pos_left (strandOffset_strictMono hc.pos _ hk) two_pos)) _
    · rw [abs_lt] at hi hj
      linarith [Real.two_le_pi, hc.le_one]
  · exfalso
    rw [Fin.lt_def, finSigmaFinEquiv_apply, finSigmaFinEquiv_apply] at h
    have hsum : ∑ l : Fin p'.val, Γ.portSizes a v (Fin.castLE p'.isLt.le l) + k'.val <
        ∑ l : Fin p.val, Γ.portSizes a v (Fin.castLE p.isLt.le l) :=
      lt_of_lt_of_le (Nat.add_lt_add_left k'.isLt _) (by
        refine ((Fin.sum_univ_castSucc (fun l : Fin (p'.val + 1) =>
          Γ.portSizes a v (Fin.castLE p'.isLt l))).symm.trans_le ?_)
        refine le_trans ?_ (Finset.sum_le_sum_of_subset (f := fun l : Fin p.val =>
          Γ.portSizes a v (Fin.castLE p.isLt.le l)) (Finset.subset_univ
            (Finset.univ.map (Fin.castLEEmb (Fin.lt_def.1 hp)))))
        rw [Finset.sum_map]
        exact le_rfl)
    simp only at h
    omega

/-- The polar angle and depth of a point of a shadow at a vertex. -/
def IsShadowAt (a : Γ.Edge → ℕ) (c : ℝ) (v : Γ.Vertex) (θ ρ : ℝ)
    (q : EuclideanSpace ℝ (Fin 3)) : Prop :=
  0 < ρ ∧ ((∃ k : Fin (∑ l, Γ.portSizes a v l), θ = legAngle (Γ.endLeg c (Γ.endAt v k)) ∧
      q = fanPoint (Γ.endLeg c (Γ.endAt v k)) ρ θ) ∨
    ρ ≤ 1 / 8 ∧ q = ρ • radialVector θ ∧
      ∃ k l : Fin (∑ l, Γ.portSizes a v l), legAngle (Γ.endLeg c (Γ.endAt v k)) ≤ θ ∧
        θ ≤ legAngle (Γ.endLeg c (Γ.endAt v l)))

/-- A point of a shadow determines its polar angle and depth. -/
theorem eq_of_isShadowAt (hc : Γ.IsNarrow c) {v : Γ.Vertex} {θ θ' ρ ρ' : ℝ}
    {q : EuclideanSpace ℝ (Fin 3)} (h : Γ.IsShadowAt a c v θ ρ q)
    (h' : Γ.IsShadowAt a c v θ' ρ' q) : θ = θ' ∧ ρ = ρ' := by
  obtain ⟨hρ, h⟩ := h
  obtain ⟨hρ', h'⟩ := h'
  have hrange : ∀ k l : Fin (∑ l, Γ.portSizes a v l), legAngle (Γ.endLeg c (Γ.endAt v l)) -
      legAngle (Γ.endLeg c (Γ.endAt v k)) < 2 * π := fun k l => by
    rcases lt_trichotomy k l with hkl | rfl | hkl
    · exact (Γ.legAngle_endAt hc v hkl).2
    · rw [sub_self]; positivity
    · linarith [(Γ.legAngle_endAt hc v hkl).1, Real.pi_pos]
  have hang : ∀ {θ θ' : ℝ} {k l k' l' : Fin (∑ l, Γ.portSizes a v l)},
      legAngle (Γ.endLeg c (Γ.endAt v k)) ≤ θ → θ ≤ legAngle (Γ.endLeg c (Γ.endAt v l)) →
      legAngle (Γ.endLeg c (Γ.endAt v k')) ≤ θ' → θ' ≤ legAngle (Γ.endLeg c (Γ.endAt v l')) →
      radialVector θ = radialVector θ' → θ = θ' := by
    intro θ θ' k l k' l' h1 h2 h3 h4 e
    have e0 := congrArg (fun q : EuclideanSpace ℝ (Fin 3) => q 0) e
    have e1 := congrArg (fun q : EuclideanSpace ℝ (Fin 3) => q 1) e
    simp [radialVector] at e0 e1
    obtain ⟨m, hm⟩ := (Real.Angle.angle_eq_iff_two_pi_dvd_sub).1
      (Real.Angle.cos_sin_inj e0 e1)
    have hlo : -1 < (m : ℝ) := by
      by_contra hh
      push Not at hh
      nlinarith [Real.pi_pos, hrange k' l, hrange k l']
    have hhi : (m : ℝ) < 1 := by
      by_contra hh
      push Not at hh
      nlinarith [Real.pi_pos, hrange k' l, hrange k l']
    obtain rfl : m = 0 := by
      have h1 : -1 < m := by exact_mod_cast hlo
      have h2 : m < 1 := by exact_mod_cast hhi
      omega
    simpa [sub_eq_zero] using hm
  rcases h with ⟨k, rfl, hq⟩ | ⟨h8, hq, k, l, h1, h2⟩ <;>
    rcases h' with ⟨k', rfl, hq'⟩ | ⟨h8', hq', k', l', h1', h2'⟩
  · obtain ⟨hx, -⟩ := Γ.endLeg_spec hc (Γ.endAt v k)
    obtain ⟨hy, -⟩ := Γ.endLeg_spec hc (Γ.endAt v k')
    obtain ⟨μ, hμ, hμ0, hμ1, hA, hL, hz⟩ :=
      coord_fanPoint_legAngle (Γ.endLeg c (Γ.endAt v k)) ρ hρ
    obtain ⟨μ', -, hμ0', hμ1', hA', hL', -⟩ :=
      coord_fanPoint_legAngle (Γ.endLeg c (Γ.endAt v k')) ρ' hρ'
    rw [← hq] at hA hL hz
    rw [← hq'] at hA' hL'
    have hport : (Γ.endAt v k).1 = (Γ.endAt v k').1 :=
      eq_of_leg_coord hc ((Γ.portOrder v _).2.trans (Γ.portOrder v _).2.symm) hρ hμ0 hμ1 hμ hx hA
        hL hρ' hμ0' hμ1' hy hA' hL' hz
    have hsame : Γ.endLeg c (Γ.endAt v k') =
        ((Γ.endLeg c (Γ.endAt v k)).1, (Γ.endLeg c (Γ.endAt v k')).2) :=
      Prod.ext (congrArg Γ.portAngle hport.symm) rfl
    obtain ⟨hτ, hd⟩ := eq_of_coord_fanPoint (α := (Γ.endLeg c (Γ.endAt v k)).1) hρ hρ'
      (congrArg _ (hq.symm.trans (hq'.trans (by rw [← hsame]))))
      (congrArg _ (hq.symm.trans (hq'.trans (by rw [← hsame]))))
    refine ⟨?_, hd⟩
    rw [hsame]
    exact congrArg legAngle (Prod.ext rfl hτ)
  · obtain ⟨he, hd⟩ := eq_of_ray_eq_leg (Γ.endLeg_spec hc _).2.2.2.1 hρ' hρ h8'
      (hq'.symm.trans hq)
    exact ⟨(hang h1' h2' le_rfl le_rfl he).symm, hd.symm⟩
  · obtain ⟨he, hd⟩ := eq_of_ray_eq_leg (Γ.endLeg_spec hc _).2.2.2.1 hρ hρ' h8
      (hq.symm.trans hq')
    exact ⟨hang h1 h2 le_rfl le_rfl he, hd⟩
  · have e := hq.symm.trans hq'
    have hn : ∀ φ, ‖radialVector φ‖ = 1 := fun φ => by
      simp [radialVector, EuclideanSpace.norm_eq, Fin.sum_univ_three]
    have hd : ρ = ρ' := by
      have := congrArg norm e
      rwa [norm_smul, norm_smul, hn, hn, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos hρ,
        abs_of_pos hρ', mul_one, mul_one] at this
    subst hd
    exact ⟨hang h1 h2 h1' h2' (smul_right_injective _ hρ.ne' e), rfl⟩

/-- The shadow of an arc at a time has the interpolated polar angle and the depth of the arc. -/
theorem isShadowAt_fanArc (v : Γ.Vertex)
    (i j : Fin (∑ l, Γ.portSizes a v l)) {t : ℝ} (h₀ : 0 ≤ t) (h₁ : t ≤ 1) :
    Γ.IsShadowAt a c v
      ((1 - arcShare t) * legAngle (Γ.endLeg c (Γ.endAt v i)) +
        arcShare t * legAngle (Γ.endLeg c (Γ.endAt v j)))
      (arcDepth (rowDepth i j) (rowGap (∑ l, Γ.portSizes a v l)) t)
      (fanArc (Γ.endLeg c (Γ.endAt v i)) (Γ.endLeg c (Γ.endAt v j)) (rowDepth i j)
        (rowGap (∑ l, Γ.portSizes a v l)) t) := by
  have hD := isArcInterval_row i j
  obtain ⟨-, hlow, -, -, hmid⟩ := arcDepth_spec hD (t := t) (by linarith) (by linarith)
  refine ⟨hD.pos.trans_le hlow, ?_⟩
  rcases le_or_gt t (9 / 20) with ht | ht
  · exact .inl ⟨i, by rw [(arcShare_spec t).2.1 ht]; ring,
      by rw [fanArc, arcLeg, if_pos (by linarith)]⟩
  rcases le_or_gt (11 / 20) t with ht' | ht'
  · exact .inl ⟨j, by rw [(arcShare_spec t).2.2.1 ht']; ring,
      by rw [fanArc, arcLeg, if_neg (by linarith)]⟩
  have h8 := (hmid (by linarith) (by linarith)).trans hD.le
  obtain ⟨s0, s1⟩ := (arcShare_spec t).1
  refine .inr ⟨h8, by rw [fanArc, fanPoint_of_le _ _ h8], ?_⟩
  rcases le_total (legAngle (Γ.endLeg c (Γ.endAt v i))) (legAngle (Γ.endLeg c (Γ.endAt v j)))
    with h | h
  · exact ⟨i, j, by nlinarith, by nlinarith⟩
  · exact ⟨j, i, by nlinarith, by nlinarith⟩

end GraphModel

end Canon.Skein
