import Canon.Other.Proofs.Lemmas.TQFT.StandardSurface.Action
import Canon.Other.Proofs.Lemmas.TQFT.StandardSurface.ArcBand

/-!
# Twists along the curves across the holes

The twist along the curve across the `k`-th hole on one side of the axis moves the rays of that
side to the holes after it by powers of the loop across the hole on that side and fixes all
others. The twist on the negative side so fixes all loops but `x k`, which it multiplies by a
power of the loop across; that on the positive side multiplies `x k` by a power of `s k` and
conjugates the later loops by it.

## Main definitions

* `Canon.StandardSurface.arcTwist`: the twist.

## Main results

* `Canon.StandardSurface.mapOfEq_arcTwist_crossing`: the images of the crossings.
* `Canon.StandardSurface.loopAction_arcTwist`, `Canon.StandardSurface.loopAction_arcTwist_front`:
  the actions of the twists on the loops.
-/

noncomputable section

open Set Filter
open scoped Topology unitInterval Manifold ContDiff
open Path.Homotopic.Quotient (mk)
open Canon.CharacterVariety.HandlebodyDensity

namespace Canon.StandardSurface

open HandlebodyProfile RegularFunction

variable {g k : ℕ} {s : Bool}

variable (g) in
/-- The points away from the band across a hole on a side. -/
def offArc (s : Bool) (k : ℕ) : Set (Surface g) :=
  {p | sign s * incl p 1 ≤ 0 ∨ 1 / 4 ≤ |incl p 0 - holeAbscissa k|}

variable (g) in
/-- The twist along the curve across a hole on a side. -/
def arcTwist (s : Bool) (hk : k < g) (n : ℤ) : Surface g ≃ₘ⟮𝓡 2, 𝓡 2⟯ Surface g where
  toFun := Band.twist (arcBand g k s) n
  invFun := Band.twist (arcBand g k s) (-n)
  left_inv p := by
    rw [← Band.twist_add (isAnnularBand_arcBand hk s), neg_add_cancel,
      Band.twist_zero (isAnnularBand_arcBand hk s)]
  right_inv p := by
    rw [← Band.twist_add (isAnnularBand_arcBand hk s), add_neg_cancel,
      Band.twist_zero (isAnnularBand_arcBand hk s)]
  contMDiff_toFun := Band.contMDiff_twist (isAnnularBand_arcBand hk s) n
  contMDiff_invFun := Band.contMDiff_twist (isAnnularBand_arcBand hk s) (-n)

/-- Points away from the band are fixed. -/
theorem arcTwist_eq_self (hk : k < g) (n : ℤ) {p : Surface g} (hp : p ∈ offArc g s k) :
    arcTwist g s hk n p = p := by
  show Band.twist (arcBand g k s) n p = p
  by_cases hr : p ∈ range (arcBand g k s)
  · obtain ⟨u, rfl⟩ := hr
    obtain ⟨h0, h1⟩ := arcBand_coord hk s u
    refine Band.twist_apply_of_notMem_Icc (isAnnularBand_arcBand hk s) n fun hu => ?_
    rcases hp with hp | hp
    · exact absurd hp (not_le.2 h1)
    · rw [h0, arcAbscissa, add_sub_cancel_left, abs_div, abs_of_pos Real.pi_pos,
        le_div_iff₀ Real.pi_pos] at hp
      have hlo := Real.arctan_strictMono (show (-1 : ℝ) < u.2 by linarith [hu.1])
      have hhi := Real.arctan_strictMono (show u.2 < (1 : ℝ) by linarith [hu.2])
      rw [Real.arctan_one] at hhi
      rw [Real.arctan_neg, Real.arctan_one] at hlo
      have : |Real.arctan u.2| < Real.pi / 4 := abs_lt.2 ⟨hlo, hhi⟩
      linarith
  · exact Band.twist_of_notMem hr n

/-- The base point is away from the band. -/
theorem base_mem_offArc (s : Bool) (k : ℕ) : base g ∈ offArc g s k := Or.inl (by simp)

/-- The twist fixes the base point. -/
theorem arcTwist_base (hk : k < g) (n : ℤ) : arcTwist g s hk n (base g) = base g :=
  arcTwist_eq_self hk n (base_mem_offArc s k)

/-- The twist fixes the right ends. -/
theorem rightEnd_mem_offArc (s : Bool) (k l : ℕ) : rightEnd g l ∈ offArc g s k := by
  refine Or.inl ?_
  have h1 := (rightEnd_mem (g := g) l (true, true)).1
  have h2 := (rightEnd_mem (g := g) l (false, true)).1
  simp [sign] at h1 h2
  rw [le_antisymm h2 h1, mul_zero]

/-- The twist is the identity near the base point. -/
theorem arcTwist_eventuallyEq_id (hk : k < g) (n : ℤ) :
    ⇑(arcTwist g s hk n) =ᶠ[𝓝 (base g)] id := by
  have h0 : 1 / 4 < |incl (base g) 0 - holeAbscissa k| := by
    have : 1 / 4 < 3 * (g : ℝ) + 2 + holeAbscissa k := by
      simp only [holeAbscissa]; linarith [k.cast_nonneg (α := ℝ), g.cast_nonneg (α := ℝ)]
    rw [abs_sub_comm]
    refine this.trans_le (le_trans (le_of_eq ?_) (le_abs_self _))
    simp; ring
  have hc : Continuous fun p : Surface g => |incl p 0 - holeAbscissa k| := by
    have := isEmbedding_incl (f := regular g) |>.continuous
    fun_prop
  filter_upwards [hc.continuousAt.eventually (eventually_gt_nhds h0)] with p hp
  exact arcTwist_eq_self hk n (Or.inr hp.le)

/-- Points of the rim between two abscissae are joined along it. -/
theorem joinedIn_rim_segment {x₀ x₁ : ℝ} (h₀ : |x₀| ≤ 3 * (g : ℝ) + 2)
    (h₁ : |x₁| ≤ 3 * (g : ℝ) + 2) (s τ τ' : Bool) :
    JoinedIn (quarter g (s, τ) ∩ quarter g (s, τ') ∩ {p | incl p 0 ∈ uIcc x₀ x₁})
      (lift g true (x₀, sign s * rim g x₀)) (lift g true (x₁, sign s * rim g x₁)) := by
  let x : I → ℝ := fun t => (1 - (t : ℝ)) * x₀ + t * x₁
  have hx : ∀ t, x t ∈ uIcc x₀ x₁ := fun t => by
    simpa [x, segment_eq_uIcc, smul_eq_mul] using
      (convex_segment x₀ x₁ (left_mem_segment ℝ x₀ x₁) (right_mem_segment ℝ x₀ x₁)
        (sub_nonneg.2 t.2.2) t.2.1 (by ring))
  have hb : ∀ t, x t ^ 2 ≤ (3 * (g : ℝ) + 2) ^ 2 := fun t => by
    rw [sq_le_sq, abs_of_nonneg (show (0 : ℝ) ≤ 3 * g + 2 by positivity)]
    obtain ⟨a, b⟩ := abs_le.1 h₀
    obtain ⟨c, d⟩ := abs_le.1 h₁
    exact abs_le.2 ⟨(le_min a c).trans (hx t).1, (hx t).2.trans (max_le b d)⟩
  refine ⟨{ toFun := fun t => lift g true (x t, sign s * rim g (x t))
            continuous_toFun := continuous_lift true (by unfold x rim; fun_prop)
              fun t => inRegion_rim (hb t)
            source' := by simp [x]
            target' := by simp [x] }, fun t => ?_⟩
  have hr := inRegion_rim (g := g) (b := s) (hb t)
  have hfac : factor g none !₂[x t, sign s * rim g (x t), 0] = 0 := by
    simp [factor, mul_pow, rim, Real.sq_sqrt (sub_nonneg.2 (hb t))]
  have hy : 0 ≤ sign s * incl (lift g true (x t, sign s * rim g (x t))) 1 := by
    rw [incl_lift true hr]
    simp [← mul_assoc, rim, Real.sqrt_nonneg]
  have hz : incl (lift g true (x t, sign s * rim g (x t))) 2 = 0 := by
    simp [incl_lift true hr, profile_eq_zero hfac]
  refine ⟨⟨⟨hy, ?_⟩, ⟨hy, ?_⟩⟩, ?_⟩
  · show 0 ≤ sign τ * incl (lift g true (x t, sign s * rim g (x t))) 2
    rw [hz, mul_zero]
  · show 0 ≤ sign τ' * incl (lift g true (x t, sign s * rim g (x t))) 2
    rw [hz, mul_zero]
  · show incl (lift g true (x t, sign s * rim g (x t))) 0 ∈ uIcc x₀ x₁
    simpa [incl_lift true hr] using hx t

/-- The base point is the point of the rim furthest to the left. -/
theorem lift_rim_base (s : Bool) :
    lift g true (-(3 * (g : ℝ) + 2), sign s * rim g (-(3 * (g : ℝ) + 2))) = base g := by
  convert lift_plane (p := base g) (b := true) (by simp) using 2
  simp [plane, rim]
  right; ring_nf; simp

/-- A right end is joined to the rim in its vertical line. -/
theorem joinedIn_vertical {l : ℕ} (hl : l ≤ g) (s τ : Bool) :
    JoinedIn (quarter g (s, τ) ∩ {p | incl p 0 = 3 * (l : ℝ) + 2})
      (lift g true (3 * (l : ℝ) + 2, sign s * rim g (3 * (l : ℝ) + 2))) (rightEnd g l) := by
  have hl' : (l : ℝ) ≤ g := by exact_mod_cast hl
  set x : ℝ := 3 * (l : ℝ) + 2
  have hsq : x ^ 2 ≤ (3 * (g : ℝ) + 2) ^ 2 := pow_le_pow_left₀ (by positivity) (by linarith) 2
  have hreg : InRegion g (x, 0) := inRegion_segment hl (by linarith [l.cast_nonneg (α := ℝ)])
    (Or.inr (by linarith)) le_rfl
  let y : I → ℝ := fun t => (1 - (t : ℝ)) * (sign s * rim g x)
  have h0 : 0 ≤ rim g x := Real.sqrt_nonneg _
  have hy : ∀ t, InRegion g (x, y t) := fun t => by
    refine inRegion_of_le (w := (x, 0)) hreg (by simp) ?_
    rw [abs_mul, abs_mul, abs_of_nonneg (sub_nonneg.2 t.2.2), abs_of_nonneg h0,
      show |sign s| = 1 by cases s <;> simp [sign]]
    nlinarith [t.2.1]
  have hflip : ∀ w : ℝ × ℝ, profile g !₂[w.1, w.2, 0] = 0 → lift g τ w = lift g true w :=
    fun w h => by simp [lift, h]
  refine ⟨{ toFun := fun t => lift g τ (x, y t)
            continuous_toFun := continuous_lift τ (by unfold y; fun_prop) hy
            source' := ?_
            target' := ?_ }, fun t => ?_⟩
  · simp only [y, Icc.coe_zero, sub_zero, one_mul]
    refine hflip _ (profile_eq_zero (k := none) ?_)
    simp [factor, mul_pow, rim, Real.sq_sqrt (sub_nonneg.2 hsq)]
  · simp only [y, Icc.coe_one, sub_self, zero_mul]
    exact hflip _ (le_antisymm (profile_rightEnd_nonpos l)
      (profile_nonneg_of_factor_nonneg hreg))
  · refine ⟨lift_mem (q := (s, τ)) (hy t) ?_, ?_⟩
    · simp only [y]
      rw [mul_left_comm, ← mul_assoc (sign s), sign_mul_self, one_mul]
      exact mul_nonneg (sub_nonneg.2 t.2.2) h0
    · show incl (lift g τ (x, y t)) 0 = x
      simp [incl_lift τ (hy t)]

/-- The outer end of the band is on the rim. -/
theorem arcBand_zero (hk : k < g) (s : Bool) (t : ℝ) :
    arcBand g k s (0, t) = lift g true (arcAbscissa k t, sign s * rim g (arcAbscissa k t)) := by
  have h : incl (arcBand g k s (0, t)) 2 = 0 := by simp [incl_arcBand hk, arcPoint]
  rw [← lift_plane (p := arcBand g k s (0, t)) (b := true) (by simp [h])]
  congr 1
  simp [plane, incl_arcBand hk, arcPoint, arcPlane, arcMiddle, arcRadius]
  ring_nf
  simp

/-- The abscissae of the ends of the band. -/
theorem arcAbscissa_one (k : ℕ) :
    arcAbscissa k 1 = holeAbscissa k + 1 / 4 ∧ arcAbscissa k (-1) = holeAbscissa k - 1 / 4 := by
  have := Real.pi_ne_zero
  simp only [arcAbscissa, Real.arctan_neg, Real.arctan_one]
  constructor
  · field_simp
  · field_simp; ring

/-- The left end of the band is joined to the base point away from it. -/
theorem joinedIn_offArc_left (hk : k < g) (s τ τ' : Bool) :
    JoinedIn (quarter g (s, τ) ∩ quarter g (s, τ') ∩ offArc g s k) (base g)
      (arcBand g k s (0, -1)) := by
  have hk' : (k : ℝ) + 1 ≤ g := by exact_mod_cast hk
  have hk0 : (0 : ℝ) ≤ k := k.cast_nonneg
  rw [arcBand_zero hk, (arcAbscissa_one k).2, ← lift_rim_base s]
  refine (joinedIn_rim_segment ?_ ?_ s τ τ').mono fun p hp => ⟨hp.1, Or.inr ?_⟩
  · rw [abs_neg, abs_of_nonneg (by positivity)]
  · simp only [holeAbscissa]
    rw [abs_of_nonneg (by linarith)]
    linarith
  · have h2 := hp.2.2
    simp only [holeAbscissa] at h2 ⊢
    rw [max_eq_right (by linarith)] at h2
    rw [abs_of_nonpos (by linarith)]
    linarith

/-- The right ends before the hole, and all on the other side, are joined to the base point away
from the band. -/
theorem joinedIn_offArc_rightEnd {q : Bool × Bool} {l : ℕ} (hl : l ≤ g)
    (h : ¬(q.1 = s ∧ k < l)) :
    JoinedIn (quarter g q ∩ offArc g s k) (base g) (rightEnd g l) := by
  obtain ⟨b, τ⟩ := q
  by_cases hb : b = s
  swap
  · refine (joinedIn_base (rightEnd_mem l (b, τ))).mono fun p hp => ⟨hp, Or.inl ?_⟩
    have h1 := hp.1
    rw [show b = !s by cases b <;> cases s <;> simp at hb ⊢] at h1
    cases s <;> simp [sign] at h1 ⊢ <;> linarith
  subst hb
  have hlk : (l : ℝ) ≤ k := by exact_mod_cast not_lt.1 fun hh => h ⟨rfl, hh⟩
  have hl' : (l : ℝ) ≤ g := by exact_mod_cast hl
  have hl0 : (0 : ℝ) ≤ l := l.cast_nonneg
  have hR : |(3 * (l : ℝ) + 2)| ≤ 3 * (g : ℝ) + 2 := by
    rw [abs_of_nonneg (by positivity)]; linarith
  rw [← lift_rim_base b]
  refine ((joinedIn_rim_segment (by rw [abs_neg, abs_of_nonneg (by positivity)]) hR b τ τ).mono
    (V := quarter g (b, τ) ∩ offArc g b k) fun p hp => ⟨hp.1.1, Or.inr ?_⟩).trans
    ((joinedIn_vertical hl b τ).mono fun p hp => ⟨hp.1, Or.inr ?_⟩)
  · have h2 := hp.2.2
    simp only [holeAbscissa] at h2 ⊢
    rw [max_eq_right (by linarith)] at h2
    rw [abs_of_nonpos (by linarith)]
    linarith
  · simp only [holeAbscissa]
    rw [show incl p 0 = 3 * (l : ℝ) + 2 from hp.2, abs_of_nonpos (by linarith)]
    linarith

/-- The right end of the band is joined to the right ends after the hole away from it. -/
theorem joinedIn_offArc_right (hk : k < g) (s τ : Bool) {l : ℕ} (hkl : k < l) (hl : l ≤ g) :
    JoinedIn (quarter g (s, τ) ∩ offArc g s k) (arcBand g k s (0, 1)) (rightEnd g l) := by
  have hkl' : (k : ℝ) + 1 ≤ l := by exact_mod_cast hkl
  have hk0 : (0 : ℝ) ≤ k := k.cast_nonneg
  have hl' : (l : ℝ) ≤ g := by exact_mod_cast hl
  rw [arcBand_zero hk, (arcAbscissa_one k).1]
  refine ((joinedIn_rim_segment (x₁ := 3 * (l : ℝ) + 2) ?_ ?_ s τ τ).mono
    (V := quarter g (s, τ) ∩ offArc g s k) fun p hp => ⟨hp.1.1, Or.inr ?_⟩).trans
    ((joinedIn_vertical hl s τ).mono fun p hp => ⟨hp.1, Or.inr ?_⟩)
  · simp only [holeAbscissa]
    rw [abs_of_nonneg (by linarith)]
    linarith
  · rw [abs_of_nonneg (by linarith)]; linarith
  · have h2 := hp.2.1
    simp only [holeAbscissa] at h2 ⊢
    rw [min_eq_left (by linarith)] at h2
    rw [abs_of_nonneg (by linarith)]
    linarith
  · simp only [holeAbscissa]
    rw [show incl p 0 = 3 * (l : ℝ) + 2 from hp.2, abs_of_nonneg (by linarith)]
    linarith

/-- Paths with lifts in a band with the same ends are homotopic. -/
theorem homotopic_of_arcBand (hk : k < g) {a b : Surface g} (γ δ : Path a b) {u v : ℝ × ℝ}
    (γ' δ' : Path u v) (hγ : ∀ t, arcBand g k s (γ' t) = γ t)
    (hδ : ∀ t, arcBand g k s (δ' t) = δ t) : mk γ = mk δ := by
  let e : C(ℝ × ℝ, Surface g) :=
    ⟨arcBand g k s, (isAnnularBand_arcBand hk s).contMDiff.continuous⟩
  have := (SimplyConnectedSpace.paths_homotopic γ' δ').map e
  have hu : a = e u := by simpa [e] using (hγ 0).symm
  have hv : b = e v := by simpa [e] using (hγ 1).symm
  refine Path.Homotopic.Quotient.eq.2 ?_
  convert this.pathCast hu hv <;> ext t <;> simp [e, hγ, hδ]

/-- Going `n` times round the left end of the band. -/
def arcCircle (hk : k < g) (s : Bool) (n : ℤ) :
    Path (arcBand g k s (0, -1)) (arcBand g k s (0, -1)) where
  toFun t := arcBand g k s ((t : ℝ) * n, -1)
  continuous_toFun := (isAnnularBand_arcBand hk s).contMDiff.continuous.comp (by fun_prop)
  source' := by simp
  target' := by simpa using (isAnnularBand_arcBand hk s).apply_add_int 0 (-1) n

/-- Going round once more. -/
theorem mk_arcCircle_add_one (hk : k < g) (s : Bool) (n : ℤ) :
    mk (arcCircle hk s (n + 1)) = (mk (arcCircle hk s n)).trans (mk (arcCircle hk s 1)) := by
  rw [← Path.Homotopic.Quotient.mk_trans]
  refine homotopic_of_arcBand (s := s) hk _ _ (planeSegment (0, -1) (((n + 1 : ℤ) : ℝ), -1))
    ((planeSegment (0, -1) ((n : ℝ), -1)).trans
      (planeSegment ((n : ℝ), -1) (((n + 1 : ℤ) : ℝ), -1))) (fun t => ?_) fun t => ?_
  · simp only [planeSegment, arcCircle, Path.coe_mk_mk]
    congr 1
    ext <;> simp; ring
  · rw [Path.trans_apply, Path.trans_apply]
    split_ifs with ht
    · simp only [planeSegment, arcCircle, Path.coe_mk_mk]
      congr 1
      ext <;> simp; ring
    · simp only [planeSegment, arcCircle, Path.coe_mk_mk]
      set t' : ℝ := 2 * (t : ℝ) - 1
      rw [show ((1 - t') • (((n : ℝ), -1) : ℝ × ℝ) +
          t' • ((((n + 1 : ℤ) : ℝ), -1) : ℝ × ℝ)) = (t' * ((1 : ℤ) : ℝ) + n, -1) by
        ext <;> simp <;> ring]
      exact (isAnnularBand_arcBand hk s).apply_add_int _ _ n

variable (g) in
/-- The loop across a hole on a side. -/
def acrossLoop (s : Bool) (k : ℕ) : FundamentalGroup (Surface g) (base g) :=
  crossing g (s, false) (s, true) k

/-- The loops round the left end of the band are powers of the loop across. -/
theorem conj_arcCircle (hk : k < g) (ρ : Path (base g) (arcBand g k s (0, -1)))
    (hρ : range ρ ⊆ quarter g (s, true) ∩ quarter g (s, false)) (n : ℤ) :
    FundamentalGroup.fromPath (((mk ρ).trans (mk (arcCircle hk s n))).trans (mk ρ).symm) =
      acrossLoop g s k ^ n := by
  set M : ℤ → FundamentalGroup (Surface g) (base g) := fun n =>
    FundamentalGroup.fromPath (((mk ρ).trans (mk (arcCircle hk s n))).trans (mk ρ).symm)
  have hstep : ∀ n, M (n + 1) = M 1 * M n := fun n => by
    simp only [M, FundamentalGroup.mul_def, FundamentalGroup.fromPath,
      mk_arcCircle_add_one hk s n, Path.Homotopic.Quotient.trans_assoc]
    rw [← Path.Homotopic.Quotient.trans_assoc (mk ρ).symm]
    simp
  have h1 : M 1 = acrossLoop g s k := by
    let P := arcBand g k s (0, -1)
    let Q := arcBand g k s (1 / 2, -1)
    have hmem : ∀ (θ : ℝ) (b : Bool), 0 ≤ sign b * Real.sin (2 * Real.pi * θ) →
        arcBand g k s (θ, -1) ∈ quarter g (s, b) := fun θ b hb => by
      refine ⟨(arcBand_coord hk s (θ, -1)).2.le, ?_⟩
      obtain ⟨-, -, hr, -⟩ := arcPlane_mem hk (θ, -1)
      simp only [incl_arcBand hk, arcPoint]
      simp only [Matrix.cons_val]
      rw [← mul_assoc, mul_left_comm (sign b)]
      exact mul_nonneg (mul_nonneg hr.le hb) (Real.sqrt_nonneg _)
    have hP : ∀ b, P ∈ quarter g (s, b) := fun b => hmem 0 b (by simp)
    have hQm : ∀ b, Q ∈ quarter g (s, b) := fun b =>
      hmem _ b (by rw [show 2 * Real.pi * (1 / 2) = Real.pi by ring]; simp)
    let c₁ : Path P Q :=
      { toFun := fun t => arcBand g k s ((t : ℝ) / 2, -1)
        continuous_toFun := (isAnnularBand_arcBand hk s).contMDiff.continuous.comp (by fun_prop)
        source' := by simp [P]
        target' := by simp [Q] }
    let c₂ : Path Q P :=
      { toFun := fun t => arcBand g k s (1 / 2 + (t : ℝ) / 2, -1)
        continuous_toFun := (isAnnularBand_arcBand hk s).contMDiff.continuous.comp (by fun_prop)
        source' := by simp [Q]
        target' := by
          show arcBand g k s (1 / 2 + ((1 : I) : ℝ) / 2, -1) = P
          rw [show (1 / 2 + ((1 : I) : ℝ) / 2) = (0 : ℝ) + 1 by norm_num]
          exact (isAnnularBand_arcBand hk s).periodic 0 (-1) }
    have hsplit : mk (arcCircle hk s 1) = (mk c₁).trans (mk c₂) := by
      rw [← Path.Homotopic.Quotient.mk_trans]
      refine homotopic_of_arcBand (s := s) hk _ _ (planeSegment (0, -1) (1, -1))
        ((planeSegment (0, -1) (1 / 2, -1)).trans (planeSegment (1 / 2, -1) (1, -1)))
        (fun t => ?_) fun t => ?_
      · simp only [planeSegment, arcCircle, Path.coe_mk_mk]
        congr 1
        ext <;> simp; ring
      · rw [Path.trans_apply, Path.trans_apply]
        split_ifs <;> simp only [planeSegment, c₁, c₂, Path.coe_mk_mk] <;> congr 1 <;>
          ext <;> simp <;> ring
    have hc₁ : range c₁ ⊆ quarter g (s, true) := range_subset_iff.2 fun t => hmem _ true (by
      simp only [sign, if_true, one_mul]
      refine Real.sin_nonneg_of_nonneg_of_le_pi (by nlinarith [t.2.1, Real.pi_pos]) ?_
      nlinarith [t.2.2, Real.pi_pos])
    have hc₂ : range c₂ ⊆ quarter g (s, false) := range_subset_iff.2 fun t => hmem _ false (by
      simp only [sign, Bool.false_eq_true, if_false, neg_one_mul, neg_nonneg]
      rw [show 2 * Real.pi * (1 / 2 + (t : ℝ) / 2) = (t : ℝ) * Real.pi + Real.pi by ring,
        Real.sin_add_pi, neg_nonpos]
      exact Real.sin_nonneg_of_nonneg_of_le_pi (mul_nonneg t.2.1 Real.pi_pos.le)
        (mul_le_of_le_one_left Real.pi_pos.le t.2.2))
    have hsw : acrossLoop g s k = switch (hQm false) (hQm true) := by
      unfold acrossLoop crossing
      refine (switch_eq_of_joinedIn ?_ _ _ _ _).symm
      have hx : |arcAbscissa k (-1) - 3 * (((⟨k, hk⟩ : Fin g) : ℕ) + 1 : ℝ)| ≤ 1 := by
        have := abs_arcAbscissa (k := k) (-1)
        simp only [holeAbscissa] at this
        simpa using (this.trans (by norm_num : (1 / 2 : ℝ) < 1)).le
      convert (joinedIn_arc ⟨k, hk⟩ hx s false true).symm using 2
      have hz : incl Q 2 = 0 := by
        simp [Q, incl_arcBand hk, arcPoint, show 2 * Real.pi * 2⁻¹ = Real.pi by ring]
      rw [← lift_plane (p := Q) (b := true) (by simp [hz])]
      congr 1
      simp [plane, Q, incl_arcBand hk, arcPoint, arcPlane, arcMiddle, arcRadius,
        show 2 * Real.pi * 2⁻¹ = Real.pi by ring, holeEdge, holeAbscissa]
      ring_nf
      simp
    have eT : mk ρ = ray (hP true) := mk_eq_ray _ (hρ.trans inter_subset_left)
    have eF : mk ρ = ray (hP false) := mk_eq_ray _ (hρ.trans inter_subset_right)
    rw [hsw]
    simp only [M, switch, hsplit, Path.Homotopic.Quotient.trans_assoc]
    congr 1
    rw [← ray_trans_mk (hQm false) (hP false) hc₂] at eF
    rw [← Path.Homotopic.Quotient.trans_assoc]
    nth_rw 1 [eT]
    rw [ray_trans_mk (hP true) (hQm true) hc₁, eF, symm_trans,
      ← Path.Homotopic.Quotient.trans_assoc (mk c₂)]
    simp
  have h0 : M 0 = 1 := by
    have := hstep 0
    rw [zero_add] at this
    exact mul_eq_left.1 this.symm
  show M n = _
  rw [← h1]
  induction n using Int.induction_on with
  | zero => rw [h0, zpow_zero]
  | succ n ih => rw [hstep, ih, ← zpow_one_add]; ring_nf
  | pred n ih =>
    have := hstep (-(n : ℤ) - 1)
    rw [sub_add_cancel, ih] at this
    rw [eq_inv_mul_of_mul_eq this.symm, ← zpow_neg_one, ← zpow_add]
    ring_nf

variable (g) in
/-- The loop by which a twist across a hole moves a ray. -/
def arcShift (s : Bool) (k : ℕ) (n : ℤ) (q : Bool × Bool) (l : ℕ) :
    FundamentalGroup (Surface g) (base g) :=
  if q.1 = s ∧ k < l then acrossLoop g s k ^ n else 1

/-- Some path in a quarter to a right end is moved by the shift. -/
theorem exists_path_arcShift (hk : k < g) (n : ℤ) (q : Bool × Bool) {l : ℕ} (hl : l ≤ g) :
    ∃ γ : Path (base g) (rightEnd g l), range γ ⊆ quarter g q ∧
      mk ((γ.map (arcTwist g s hk n).continuous).cast (arcTwist_base hk n).symm
        (arcTwist_eq_self hk n (rightEnd_mem_offArc s k l)).symm) =
        (FundamentalGroup.toPath (arcShift g s k n q l)).trans (ray (rightEnd_mem l q)) := by
  by_cases h : q.1 = s ∧ k < l
  swap
  · have hj := joinedIn_offArc_rightEnd hl h
    refine ⟨hj.somePath, range_subset_iff.2 fun t => (hj.somePath_mem t).1, ?_⟩
    rw [show ((hj.somePath.map (arcTwist g s hk n).continuous).cast (arcTwist_base hk n).symm
        (arcTwist_eq_self hk n (rightEnd_mem_offArc s k l)).symm) = hj.somePath from
          Path.ext (funext fun t => arcTwist_eq_self hk n (hj.somePath_mem t).2),
      mk_eq_ray (rightEnd_mem l q) (range_subset_iff.2 fun t => (hj.somePath_mem t).1), arcShift,
      if_neg h]
    exact (Path.Homotopic.Quotient.refl_trans _).symm
  obtain ⟨b, τ⟩ := q
  obtain ⟨rfl : b = s, hkl : k < l⟩ := h
  have hL := joinedIn_offArc_left hk b true false
  have hR := joinedIn_offArc_right hk b τ hkl hl
  have hband := isAnnularBand_arcBand hk b
  let across : Path (arcBand g k b (0, -1)) (arcBand g k b (0, 1)) :=
    { toFun := fun t => arcBand g k b (0, 2 * (t : ℝ) - 1)
      continuous_toFun := hband.contMDiff.continuous.comp (by fun_prop)
      source' := by simp
      target' := by norm_num }
  let spiral : Path (arcBand g k b (0, -1)) (arcBand g k b (0, 1)) :=
    (across.map (arcTwist g b hk n).continuous).cast
      (arcTwist_eq_self hk n hL.target_mem.2).symm (arcTwist_eq_self hk n hR.source_mem.2).symm
  have hstep : Band.step (-1) = 0 ∧ Band.step 1 = 1 := by
    refine ⟨?_, ?_⟩
    · exact Real.smoothTransition.zero_of_nonpos (by norm_num)
    · exact Real.smoothTransition.one_of_one_le (by norm_num)
  have hspiral : mk spiral = (mk (arcCircle hk b n)).trans (mk across) := by
    rw [← Path.Homotopic.Quotient.mk_trans]
    let γ' : Path ((0, -1) : ℝ × ℝ) ((n : ℝ), 1) :=
      { toFun := fun t => (n * Band.step (2 * (t : ℝ) - 1), 2 * (t : ℝ) - 1)
        continuous_toFun := by
          have := Band.contDiff_step.continuous
          fun_prop
        source' := by simp [hstep.1]
        target' := by norm_num [hstep.2] }
    refine homotopic_of_arcBand (s := b) hk _ _ γ'
      ((planeSegment (0, -1) ((n : ℝ), -1)).trans (planeSegment ((n : ℝ), -1) ((n : ℝ), 1)))
      (fun t => ?_) fun t => ?_
    · show arcBand g k b (n * Band.step (2 * (t : ℝ) - 1), 2 * (t : ℝ) - 1) =
        Band.twist (arcBand g k b) n (arcBand g k b (0, 2 * (t : ℝ) - 1))
      rw [Band.twist_apply hband, Band.shear, zero_add]
    · rw [Path.trans_apply, Path.trans_apply]
      split_ifs <;> simp only [planeSegment, arcCircle, across, Path.coe_mk_mk]
      · congr 1
        ext <;> simp
        ring
      · set u : ℝ := 2 * (t : ℝ) - 1
        rw [show ((1 - u) • (((n : ℝ), -1) : ℝ × ℝ) + u • (((n : ℝ), 1) : ℝ × ℝ)) =
            (0 + ((n : ℤ) : ℝ), 2 * u - 1) by ext <;> simp <;> ring]
        exact hband.apply_add_int _ _ n
  have hρ : range hL.somePath ⊆ quarter g (b, true) ∩ quarter g (b, false) :=
    range_subset_iff.2 fun t => (hL.somePath_mem t).1
  have hρτ : range hL.somePath ⊆ quarter g (b, τ) := by
    cases τ
    · exact hρ.trans inter_subset_right
    · exact hρ.trans inter_subset_left
  refine ⟨(hL.somePath.trans across).trans hR.somePath, ?_, ?_⟩
  · simp only [Path.trans_range, union_subset_iff]
    refine ⟨⟨hρτ, range_subset_iff.2 fun t => ⟨(arcBand_coord hk b _).2.le, ?_⟩⟩,
      range_subset_iff.2 fun t => (hR.somePath_mem t).1⟩
    simp [across, incl_arcBand hk, arcPoint]
  · rw [show ((((hL.somePath.trans across).trans hR.somePath).map
        (arcTwist g b hk n).continuous).cast (arcTwist_base hk n).symm
          (arcTwist_eq_self hk n (rightEnd_mem_offArc b k l)).symm) =
        (hL.somePath.trans spiral).trans hR.somePath from Path.ext (funext fun t => ?_)]
    · simp only [Path.Homotopic.Quotient.mk_trans, hspiral]
      rw [arcShift, if_pos (show (b, τ).1 = b ∧ k < l from ⟨rfl, hkl⟩),
        ← conj_arcCircle hk hL.somePath hρ n]
      have hX : range ((hL.somePath.trans across).trans hR.somePath) ⊆ quarter g (b, τ) := by
        simp only [Path.trans_range, union_subset_iff]
        refine ⟨⟨hρτ, range_subset_iff.2 fun t => ⟨(arcBand_coord hk b _).2.le, ?_⟩⟩,
          range_subset_iff.2 fun t => (hR.somePath_mem t).1⟩
        simp [across, incl_arcBand hk, arcPoint]
      rw [← mk_eq_ray (rightEnd_mem l (b, τ)) hX]
      simp only [Path.Homotopic.Quotient.mk_trans, FundamentalGroup.toPath,
        FundamentalGroup.fromPath, Path.Homotopic.Quotient.trans_assoc]
      rw [← Path.Homotopic.Quotient.trans_assoc (mk hL.somePath).symm]
      simp
    · show arcTwist g b hk n (((hL.somePath.trans across).trans hR.somePath) t) = _
      simp only [Path.trans_apply]
      split_ifs
      · exact arcTwist_eq_self hk n (hL.somePath_mem _).2
      · rfl
      · exact arcTwist_eq_self hk n (hR.somePath_mem _).2

/-- The image of a crossing under a twist across a hole. -/
theorem mapOfEq_arcTwist_crossing (hk : k < g) (n : ℤ) (q q' : Bool × Bool) {l : ℕ} (hl : l ≤ g) :
    loopAction (arcTwist g s hk n) (arcTwist_base hk n) (crossing g q q' l) =
      (arcShift g s k n q l)⁻¹ * crossing g q q' l * arcShift g s k n q' l := by
  obtain ⟨γ, hγ, e⟩ := exists_path_arcShift (s := s) hk n q hl
  obtain ⟨γ', hγ', e'⟩ := exists_path_arcShift (s := s) hk n q' hl
  exact mapOfEq_switch (f := ⟨arcTwist g s hk n, (arcTwist g s hk n).continuous⟩)
    (arcTwist_base hk n) (arcTwist_eq_self hk n (rightEnd_mem_offArc s k l)) (rightEnd_mem l q)
    (rightEnd_mem l q') hγ hγ' e e'

/-- The twist preserves every orientation. -/
theorem isOrientationPreserving_arcTwist (o : ManifoldOrientation (𝓡 2) (Surface g)) (hk : k < g)
    (n : ℤ) : IsOrientationPreserving o o (arcTwist g s hk n) :=
  isOrientationPreserving_of_eventuallyEq_id o _ (arcTwist_eventuallyEq_id hk n)

/-- The twist on the negative side fixes all loops but the `k`-th loop on the upper sheet, which
it multiplies by a power of the loop across the hole on that side. -/
theorem loopAction_arcTwist (hk : k < g) (n : ℤ) {l : ℕ} (hl : l < g) :
    loopAction (arcTwist g false hk n) (arcTwist_base hk n) ((loops g).x l) =
        (if l = k then (((loops g).s k)⁻¹ *
          ((prefixProd (loops g).y k)⁻¹ * prefixProd (loops g).x k)) ^ n else 1) *
          (loops g).x l ∧
      loopAction (arcTwist g false hk n) (arcTwist_base hk n) ((loops g).s l) = (loops g).s l := by
  have hinv : acrossLoop g false k = (crossing g (false, true) (false, false) k)⁻¹ := by
    rw [acrossLoop, eq_inv_iff_mul_eq_one, crossing_mul]; exact switch_self _
  refine ⟨?_, ?_⟩
  · simp only [loops, upperLoop, map_mul, map_inv, mapOfEq_arcTwist_crossing hk n _ _ hl.le,
      mapOfEq_arcTwist_crossing hk n _ _ (show l + 1 ≤ g from hl), arcShift, Bool.true_eq_false,
      false_and, if_false, true_and, inv_one, one_mul]
    rcases lt_trichotomy l k with h | rfl | h
    · simp only [show ¬k < l by omega, show ¬k < l + 1 by omega, if_false, h.ne, mul_one, one_mul]
    · simp only [lt_irrefl, if_false, l.lt_succ_self, if_true, mul_one]
      rw [show prefixProd (upperLoop g) l = (crossing g (true, true) (false, true) l)⁻¹ from
          prefixProd_upperLoop l,
        show prefixProd (⟨upperLoop g, arcLoop g⟩ : Tuple _).y l =
          (crossing g (true, false) (false, false) l)⁻¹ from prefixProd_lowerLoop hl.le]
      simp only [arcLoop, inv_inv]
      rw [show crossing g (true, true) (true, false) l *
          (crossing g (true, false) (false, false) l *
            (crossing g (true, true) (false, true) l)⁻¹) =
          crossing g (true, true) (false, true) l * crossing g (false, true) (false, false) l *
            (crossing g (true, true) (false, true) l)⁻¹ by
        rw [← mul_assoc, crossing_mul, crossing_mul], conj_zpow, hinv, inv_zpow]
      group
    · simp only [show k < l by omega, show k < l + 1 by omega, if_true, h.ne', if_false, one_mul]
      group
  · simp only [loops, arcLoop, map_inv, mapOfEq_arcTwist_crossing hk n _ _ hl.le, arcShift,
      Bool.true_eq_false, false_and, if_false, inv_one, one_mul, mul_one]

/-- The twist on the positive side fixes the loops before the `k`-th hole, multiplies the loop on
the upper sheet about it by a power of the loop across it and conjugates the loops after it by
that power. -/
theorem loopAction_arcTwist_front (hk : k < g) (n : ℤ) {l : ℕ} (hl : l < g) :
    loopAction (arcTwist g true hk n) (arcTwist_base hk n) ((loops g).x l) =
        (if k < l then ((loops g).s k ^ n)⁻¹ else 1) * (loops g).x l *
          (if k ≤ l then (loops g).s k ^ n else 1) ∧
      loopAction (arcTwist g true hk n) (arcTwist_base hk n) ((loops g).s l) =
        (if k < l then ((loops g).s k ^ n)⁻¹ else 1) * (loops g).s l *
          (if k < l then (loops g).s k ^ n else 1) := by
  have hs : acrossLoop g true k = (loops g).s k := by
    show crossing g (true, false) (true, true) k = (crossing g (true, true) (true, false) k)⁻¹
    rw [eq_inv_iff_mul_eq_one, crossing_mul]; exact switch_self _
  refine ⟨?_, ?_⟩
  · simp only [show (loops g).x l = crossing g (true, true) (false, true) l *
        (crossing g (true, true) (false, true) (l + 1))⁻¹ from rfl, map_mul, map_inv,
      mapOfEq_arcTwist_crossing hk n _ _ hl.le,
      mapOfEq_arcTwist_crossing hk n _ _ (show l + 1 ≤ g from hl), arcShift, hs,
      Bool.false_eq_true, false_and, if_false, true_and, mul_one]
    rcases lt_trichotomy l k with h | rfl | h
    · simp only [show ¬k < l by omega, show ¬k < l + 1 by omega, show ¬k ≤ l by omega, if_false,
        inv_one, one_mul, mul_one]
    · simp only [lt_irrefl, if_false, l.lt_succ_self, le_rfl, if_true, inv_one, one_mul]
      group
    · simp only [h, h.le, show k < l + 1 by omega, if_true]
      group
  · simp only [show (loops g).s l = (crossing g (true, true) (true, false) l)⁻¹ from rfl, map_inv,
      mapOfEq_arcTwist_crossing hk n _ _ hl.le, arcShift, hs, true_and]
    split_ifs <;> group

end Canon.StandardSurface

end
