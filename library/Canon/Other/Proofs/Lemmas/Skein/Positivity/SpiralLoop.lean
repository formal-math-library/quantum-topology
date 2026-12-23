import Canon.Other.Proofs.Lemmas.Skein.ClassicalBasis.Basic
import Canon.Other.Proofs.Lemmas.Skein.Positivity.SpiralBand
import Mathlib.Data.Set.Card

/-!
# Symmetric loops in a band

A symmetric loop is given by two functions of period two: an abscissa that is odd about integral
values at zero and at one, and an ordinate that is even there. In a band it gives a loop whose
double points are the parameters between zero and one at which the abscissa is an integer, each met
at this parameter and at its negative.

## Main definitions

* `Canon.MarkedSurface.SymmetricLoop`: the two functions.
* `Canon.MarkedSurface.SymmetricLoop.diagram`: the loop in a band as a curve diagram.
* `Canon.MarkedSurface.SymmetricLoop.crossingParams`: the parameters of its double points.
-/

noncomputable section

open Set Filter
open scoped Manifold ContDiff Topology

namespace Canon.MarkedSurface

/-- Coordinates of a loop in a band that is carried to itself by the reversal of its direction. -/
structure SymmetricLoop where
  /-- The first coordinate. -/
  x : ℝ → ℝ
  /-- The second coordinate. -/
  y : ℝ → ℝ
  /-- The value of the first coordinate at zero. -/
  first : ℤ
  /-- The value of the first coordinate at one. -/
  last : ℤ
  contDiff_x : ContDiff ℝ ∞ x
  contDiff_y : ContDiff ℝ ∞ y
  x_neg : ∀ v, x (-v) = 2 * first - x v
  x_add_two : ∀ v, x (v + 2) = x v + 2 * ((last : ℝ) - first)
  y_neg : ∀ v, y (-v) = y v
  y_periodic : Function.Periodic y 2
  regular : ∀ v ∈ Ioo (0 : ℝ) 1, deriv x v ≠ 0 ∨ deriv y v ≠ 0
  deriv_zero : deriv x 0 ≠ 0
  deriv_one : deriv x 1 ≠ 0
  crossing : ∀ v ∈ Ioo (0 : ℝ) 1, ∀ m : ℤ, x v = m → deriv x v ≠ 0 ∧ deriv y v ≠ 0
  separated : ∀ v ∈ Icc (0 : ℝ) 1, ∀ v' ∈ Icc (0 : ℝ) 1, y v = y v' → ∀ m : ℤ,
    x v' = x v + 2 * m ∨ x v' + x v = 2 * ((first : ℝ) + m) → v = v'

namespace SymmetricLoop

variable (L : SymmetricLoop)

/-- The parameters between zero and one at which the loop crosses itself. -/
def crossingParams : Set ℝ := {v ∈ Ioo (0 : ℝ) 1 | ∃ m : ℤ, L.x v = m}

@[simp] lemma x_zero : L.x 0 = L.first := by
  have := L.x_neg 0; rw [neg_zero] at this; linarith

@[simp] lemma x_one : L.x 1 = L.last := by
  have h := L.x_neg 1
  have := L.x_add_two (-1)
  rw [show (-1 : ℝ) + 2 = 1 by norm_num] at this
  linarith

lemma x_add_two_mul (v : ℝ) (k : ℤ) :
    L.x (v + 2 * k) = L.x v + 2 * (k * ((L.last : ℝ) - L.first)) := by
  induction k using Int.induction_on with
  | zero => simp
  | succ n ih =>
    rw [show v + 2 * (((n : ℤ) + 1 : ℤ) : ℝ) = v + 2 * ((n : ℤ) : ℝ) + 2 by push_cast; ring,
      L.x_add_two, ih]
    push_cast; ring
  | pred n ih =>
    have := L.x_add_two (v + 2 * ((-(n : ℤ) - 1 : ℤ) : ℝ))
    rw [show v + 2 * ((-(n : ℤ) - 1 : ℤ) : ℝ) + 2 = v + 2 * ((-(n : ℤ) : ℤ) : ℝ) by
      push_cast; ring, ih] at this
    push_cast at this ⊢; linarith

lemma y_add_two_mul (v : ℝ) (k : ℤ) : L.y (v + 2 * k) = L.y v := by
  simpa [mul_comm] using L.y_periodic.int_mul k v

lemma deriv_x_neg (v : ℝ) : deriv L.x (-v) = deriv L.x v := by
  have h := congrFun (congrArg deriv (funext L.x_neg :
    (fun u => L.x (-u)) = fun u => 2 * L.first - L.x u)) v
  rw [deriv_comp_neg, deriv_const_sub] at h
  linarith

lemma deriv_y_neg (v : ℝ) : deriv L.y (-v) = -deriv L.y v := by
  have h := congrFun (congrArg deriv (funext L.y_neg : (fun u => L.y (-u)) = L.y)) v
  rw [deriv_comp_neg] at h
  linarith

lemma deriv_x_add_two_mul (v : ℝ) (k : ℤ) : deriv L.x (v + 2 * k) = deriv L.x v := by
  have h := congrFun (congrArg deriv (funext fun u => L.x_add_two_mul u k :
    (fun u => L.x (u + 2 * k)) = fun u => L.x u + 2 * (k * ((L.last : ℝ) - L.first)))) v
  rw [deriv_comp_add_const, deriv_add_const] at h
  exact h

lemma deriv_y_add_two_mul (v : ℝ) (k : ℤ) : deriv L.y (v + 2 * k) = deriv L.y v := by
  have h := congrFun (congrArg deriv (funext fun u => L.y_add_two_mul u k :
    (fun u => L.y (u + 2 * k)) = L.y)) v
  rwa [deriv_comp_add_const] at h

/-- Every parameter is, up to whole periods, one between zero and one or the negative of one. -/
lemma exists_reduced (v : ℝ) :
    ∃ u ∈ Icc (0 : ℝ) 1, ∃ k : ℤ, v = u + 2 * k ∨ v = -u + 2 * k := by
  set k := ⌊(v + 1) / 2⌋
  have h1 := Int.floor_le ((v + 1) / 2)
  have h2 := Int.lt_floor_add_one ((v + 1) / 2)
  rcases le_or_gt 0 (v - 2 * k) with h | h
  · exact ⟨v - 2 * k, ⟨h, by linarith⟩, k, .inl (by ring)⟩
  · exact ⟨-(v - 2 * k), ⟨by linarith, by linarith⟩, k, .inr (by ring)⟩

lemma regular_all (v : ℝ) : deriv L.x v ≠ 0 ∨ deriv L.y v ≠ 0 := by
  obtain ⟨u, hu, k, h⟩ := exists_reduced v
  have key : deriv L.x u ≠ 0 ∨ deriv L.y u ≠ 0 := by
    rcases eq_endpoints_or_mem_Ioo_of_mem_Icc hu with rfl | rfl | hu
    exacts [.inl L.deriv_zero, .inl L.deriv_one, L.regular u hu]
  rcases h with rfl | rfl
  · rwa [L.deriv_x_add_two_mul, L.deriv_y_add_two_mul]
  · rwa [L.deriv_x_add_two_mul, L.deriv_y_add_two_mul, L.deriv_x_neg, L.deriv_y_neg, neg_ne_zero]

variable {S : MarkedSurface} (B : LoopBand S)

/-- The point of the band at a parameter of the loop. -/
def point (v : ℝ) : S.carrier := B.toFun (planePoint (L.x v) (L.y v))

lemma point_add_two_mul (v : ℝ) (k : ℤ) : L.point B (v + 2 * k) = L.point B v :=
  (B.toFun_eq_iff.2 ⟨(L.y_add_two_mul v k).symm, k * (L.last - L.first), by
    rw [L.x_add_two_mul]; push_cast; ring⟩).symm

/-- Two parameters of one point are congruent, or congruent to a crossing parameter and to its
negative. -/
lemma eq_cases {v v' : ℝ} (h : L.point B v = L.point B v') :
    (∃ k : ℤ, v' = v + 2 * k) ∨ ∃ u ∈ L.crossingParams, ∃ k l : ℤ,
      (v = u + 2 * k ∧ v' = -u + 2 * l) ∨ (v = -u + 2 * k ∧ v' = u + 2 * l) := by
  obtain ⟨hy, m, hm⟩ := B.toFun_eq_iff.1 h
  obtain ⟨u, hu, k, hk⟩ := exists_reduced v
  obtain ⟨u', hu', l, hl⟩ := exists_reduced v'
  set d := L.last - L.first
  have hd : ((d : ℤ) : ℝ) = L.last - L.first := Int.cast_sub _ _
  have hy' : L.y u = L.y u' := by
    rcases hk with rfl | rfl <;> rcases hl with rfl | rfl <;>
      simpa [L.y_add_two_mul, L.y_neg] using hy
  have heq : u = u' := by
    rcases hk with rfl | rfl <;> rcases hl with rfl | rfl <;>
      simp only [L.x_add_two_mul, L.x_neg] at hm
    · exact L.separated u hu u' hu' hy' (m + k * d - l * d)
        (.inl (by push_cast; rw [hd]; linarith))
    · exact L.separated u hu u' hu' hy' (-(m + k * d - l * d))
        (.inr (by push_cast; rw [hd]; linarith))
    · exact L.separated u hu u' hu' hy' (m + k * d - l * d)
        (.inr (by push_cast; rw [hd]; linarith))
    · exact L.separated u hu u' hu' hy' (-(m + k * d - l * d))
        (.inl (by push_cast; rw [hd]; linarith))
  subst heq
  rcases eq_endpoints_or_mem_Ioo_of_mem_Icc hu with rfl | rfl | hu
  · left
    refine ⟨l - k, ?_⟩
    rcases hk with rfl | rfl <;> rcases hl with rfl | rfl <;> push_cast <;> ring
  · left
    rcases hk with rfl | rfl <;> rcases hl with rfl | rfl
    · exact ⟨l - k, by push_cast; ring⟩
    · exact ⟨l - k - 1, by push_cast; ring⟩
    · exact ⟨l - k + 1, by push_cast; ring⟩
    · exact ⟨l - k, by push_cast; ring⟩
  rcases hk with rfl | rfl <;> rcases hl with rfl | rfl <;>
    simp only [L.x_add_two_mul, L.x_neg] at hm
  · exact .inl ⟨l - k, by push_cast; ring⟩
  · exact .inr ⟨u, ⟨hu, L.first - m - k * d + l * d, by push_cast; rw [hd]; linarith⟩,
      k, l, .inl ⟨rfl, rfl⟩⟩
  · exact .inr ⟨u, ⟨hu, L.first + m + k * d - l * d, by push_cast; rw [hd]; linarith⟩,
      k, l, .inr ⟨rfl, rfl⟩⟩
  · exact .inl ⟨l - k, by push_cast; ring⟩

lemma deriv_comp_two_mul (f : ℝ → ℝ) (t : ℝ) :
    deriv (fun t => f (2 * t)) t = 2 * deriv f (2 * t) := by
  rw [deriv_comp_mul_left, smul_eq_mul]

lemma isTransverseMulticurve :
    IsTransverseMulticurve S (fun _ : Fin 1 => false)
      fun _ => B.path (fun t => L.x (2 * t)) fun t => L.y (2 * t) := by
  have hcase : ∀ s t : ℝ, L.point B (2 * s) = L.point B (2 * t) → (∃ k : ℤ, t = s + k) ∨
      ∃ u ∈ L.crossingParams, ∃ k l : ℤ,
        (2 * s = u + 2 * k ∧ 2 * t = -u + 2 * l) ∨ (2 * s = -u + 2 * k ∧ 2 * t = u + 2 * l) :=
    fun s t h => (L.eq_cases B h).imp_left fun ⟨k, hk⟩ => ⟨k, by linarith⟩
  refine B.isTransverseMulticurve_path (fun _ t => L.x (2 * t)) (fun _ t => L.y (2 * t))
    (fun _ => L.last - L.first) (fun _ => L.contDiff_x.comp (by fun_prop))
    (fun _ => L.contDiff_y.comp (by fun_prop))
    (fun _ t => by rw [mul_add, mul_one, L.x_add_two]; push_cast; ring)
    (fun _ t => by simp only; rw [mul_add, mul_one, L.y_periodic]) (fun _ t => ?_) ?_ ?_
  · simp only [deriv_comp_two_mul, deriv_comp_two_mul]
    simpa using L.regular_all (2 * t)
  · intro i j s t h
    refine (hcase s t h).imp (fun h' => ⟨Subsingleton.elim i j, h'⟩) ?_
    rintro ⟨u, ⟨hu, m, hm⟩, k, l, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩ <;>
      simp only [deriv_comp_two_mul, deriv_comp_two_mul, h1, h2,
        L.deriv_x_add_two_mul, L.deriv_y_add_two_mul, L.deriv_x_neg, L.deriv_y_neg] <;>
      obtain ⟨ha, hb⟩ := L.crossing u hu m hm <;> intro e <;> apply mul_ne_zero ha hb <;> linarith
  · intro i j k r s t h1 h2
    rcases hcase r s h1 with h | ⟨u, hu, a, b, h⟩
    · exact .inl ⟨Subsingleton.elim i j, h⟩
    rcases hcase s t h2 with h' | ⟨u', hu', a', b', h'⟩
    · exact .inr (.inl ⟨Subsingleton.elim j k, h'⟩)
    have hint : ∀ n : ℤ, ∀ z : ℝ, z = 2 * n → -2 < z → z < 2 → n = 0 := fun n z hz h1 h2 => by
      have e1 : (-1 : ℝ) < n := by linarith
      have e2 : (n : ℝ) < 1 := by linarith
      have e3 : -1 < n := by exact_mod_cast e1
      have e4 : n < 1 := by exact_mod_cast e2
      omega
    obtain ⟨⟨u0, u1⟩, -⟩ := hu
    obtain ⟨⟨v0, v1⟩, -⟩ := hu'
    refine .inr (.inr ⟨Subsingleton.elim i k, ?_⟩)
    rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rcases h' with ⟨h3, h4⟩ | ⟨h3, h4⟩
    · have := hint (b - a') (u + u') (by push_cast; linarith) (by linarith) (by linarith)
      rw [show b = a' by omega] at h2; linarith
    · have := hint (b - a') (u - u') (by push_cast; linarith) (by linarith) (by linarith)
      rw [show b = a' by omega] at h2
      exact ⟨b' - a, by push_cast; linarith⟩
    · have := hint (a' - b) (u - u') (by push_cast; linarith) (by linarith) (by linarith)
      rw [show b = a' by omega] at h2
      exact ⟨b' - a, by push_cast; linarith⟩
    · have := hint (a' - b) (u + u') (by push_cast; linarith) (by linarith) (by linarith)
      rw [show b = a' by omega] at h2; linarith

/-- The loop in a band as a diagram with one curve. -/
def diagram : CurveDiagram S :=
  ⟨1, fun _ => false, fun _ => B.path (fun t => L.x (2 * t)) fun t => L.y (2 * t),
    L.isTransverseMulticurve B⟩

lemma mem_image_diagram {p : S.carrier} :
    p ∈ (L.diagram B).image ↔ ∃ u ∈ Icc (0 : ℝ) 1,
      L.point B u = p ∨ B.toFun (planePoint (2 * L.first - L.x u) (L.y u)) = p := by
  constructor
  · intro h
    obtain ⟨i, hi⟩ := mem_iUnion.1 h
    obtain ⟨t, -, rfl⟩ := hi
    obtain ⟨u, hu, k, hk | hk⟩ := exists_reduced (2 * t)
    · refine ⟨u, hu, .inl ?_⟩
      show _ = L.point B (2 * t)
      rw [hk, L.point_add_two_mul]
    · refine ⟨u, hu, .inr ?_⟩
      show _ = L.point B (2 * t)
      rw [hk, L.point_add_two_mul, point, L.x_neg, L.y_neg]
  · rintro ⟨u, -, rfl | rfl⟩
    · refine mem_iUnion.2 ⟨(0 : Fin 1), u / 2, trivial, ?_⟩
      show L.point B (2 * (u / 2)) = _
      rw [mul_div_cancel₀ _ two_ne_zero]
    · refine mem_iUnion.2 ⟨(0 : Fin 1), -u / 2, trivial, ?_⟩
      show L.point B (2 * (-u / 2)) = _
      rw [mul_div_cancel₀ _ two_ne_zero, point, L.x_neg, L.y_neg]

lemma finite_crossingParams : L.crossingParams.Finite := by
  set K : Set ℝ := {v ∈ Icc (0 : ℝ) 1 | ∃ m : ℤ, L.x v = m}
  have hK : IsCompact K := by
    refine isCompact_Icc.of_isClosed_subset ?_ fun _ h => h.1
    have hr : IsClosed (range ((↑) : ℤ → ℝ)) := Int.isClosedEmbedding_coe_real.isClosed_range
    rw [show K = Icc (0 : ℝ) 1 ∩ L.x ⁻¹' range ((↑) : ℤ → ℝ) by ext v; simp [K, eq_comm]]
    exact isClosed_Icc.inter (hr.preimage L.contDiff_x.continuous)
  refine (hK.finite ?_).subset fun v hv => ⟨Ioo_subset_Icc_self hv.1, hv.2⟩
  rw [isDiscrete_iff_nhdsNE]
  rintro v ⟨hv, m, hm⟩
  have hne : deriv L.x v ≠ 0 := by
    rcases eq_endpoints_or_mem_Ioo_of_mem_Icc hv with rfl | rfl | hv
    exacts [L.deriv_zero, L.deriv_one, (L.crossing v hv m hm).1]
  have h1 := (L.contDiff_x.differentiable (by simp) v).hasDerivAt.eventually_ne hne (c := (m : ℝ))
  rw [inf_principal_eq_bot, mem_nhdsWithin_iff_eventually]
  have h2 : ∀ᶠ u in 𝓝 v, |L.x u - m| < 1 := by
    refine (L.contDiff_x.continuous.continuousAt.sub continuousAt_const).abs.eventually
      (gt_mem_nhds ?_)
    simp [hm]
  filter_upwards [eventually_nhdsWithin_iff.1 h1, h2] with u hu hu' hne hK
  obtain ⟨-, m', hm'⟩ := hK
  refine hu hne ?_
  have e := abs_lt.1 hu'
  have e1 : (m' : ℝ) < ((m + 1 : ℤ) : ℝ) := by push_cast; linarith
  have e2 : ((m - 1 : ℤ) : ℝ) < m' := by push_cast; linarith
  rw [Int.cast_lt] at e1 e2
  rw [hm', show m' = m by omega]

end SymmetricLoop

end Canon.MarkedSurface

end
