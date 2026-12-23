import Canon.Other.Proofs.Lemmas.TQFT.StandardSurface.ArcTwist
import Canon.Other.Proofs.Lemmas.TQFT.StandardSurface.HandleClass
import Canon.Other.Proofs.Lemmas.TQFT.StandardSurface.InnerAction
import Canon.Other.Proofs.Lemmas.Manifold.Surface.DehnTwist.MappingClass

/-!
# Bands across a hole

A band on one side of the axis whose halves are in the two sheets, with one end on the edge of a
hole, parametrised as that of the band across the hole, and the other on the rim, twists the loops
of the surface as the band across the hole does: both twists fix the axis and the edges of the
other holes, and both bands have the circles through one point of the edge that change sheets
there and at the rim.

## Main definitions

* `Canon.StandardSurface.IsHoleBand`: such a band.

## Main results

* `Canon.StandardSurface.isHoleBand_arcBand`;
* `Canon.StandardSurface.IsHoleBand.loopAction_eq`: the twists act alike;
* `Canon.StandardSurface.IsHoleBand.twistClass_eq`: from genus two on they are isotopic.
-/

noncomputable section

open Set Function
open scoped Manifold ContDiff unitInterval
open Path.Homotopic.Quotient (mk)

namespace Canon.StandardSurface

open HandlebodyProfile RegularFunction

variable {g k : ℕ} {s : Bool} {b b' : ℝ × ℝ → Surface g}

variable (g) in
/-- A band on a side from the edge of a hole, as the band across it, to the rim. -/
structure IsHoleBand (s : Bool) (k : ℕ) (b : ℝ × ℝ → Surface g) : Prop where
  intro ::
  isAnnularBand : IsAnnularBand (𝓡 2) b
  side : ∀ u, 0 < sign s * incl (b u) 1
  sheet : ∀ (u : ℝ × ℝ) (τ : Bool),
    0 ≤ sign τ * Real.sin (2 * Real.pi * u.1) → 0 ≤ sign τ * incl (b u) 2
  height : ∀ u : ℝ × ℝ, Real.sin (2 * Real.pi * u.1) ≠ 0 → incl (b u) 2 ≠ 0
  inner : ∀ t, b (1 / 2, t) = arcBand g k s (1 / 2, t)
  outer : ∀ t, factor g none (incl (b (0, t))) = 0

/-- The band across a hole is one. -/
theorem isHoleBand_arcBand (hk : k < g) (s : Bool) : IsHoleBand g s k (arcBand g k s) := by
  have hz : ∀ u : ℝ × ℝ, ∃ K > 0, incl (arcBand g k s u) 2 = Real.sin (2 * Real.pi * u.1) * K :=
    fun u => by
    obtain ⟨-, -, hr, hS⟩ := arcPlane_mem hk u
    refine ⟨_, mul_pos hr (Real.sqrt_pos.2 hS), ?_⟩
    simp [incl_arcBand hk, arcPoint]
    ring
  refine ⟨isAnnularBand_arcBand hk s, fun u => (arcBand_coord hk s u).2, fun u τ h => ?_,
    fun u h => ?_, fun _ => rfl, fun t => ?_⟩
  · obtain ⟨K, hK, e⟩ := hz u
    rw [e, ← mul_assoc]
    exact mul_nonneg h hK.le
  · obtain ⟨K, hK, e⟩ := hz u
    rw [e]
    exact mul_ne_zero h hK.ne'
  · obtain ⟨-, -, hm, hR⟩ := holeEdge_lt_rim hk (abs_arcAbscissa (k := k) t)
    have hs : sign s * sign s = 1 := sign_mul_self s
    simp only [factor, incl_arcBand hk, arcPoint, arcPlane, arcMiddle, arcRadius, mul_zero,
      Real.cos_zero, mul_one, Matrix.cons_val, PiLp.toLp_apply]
    rw [show sign s * ((holeEdge k (arcAbscissa k t) + rim g (arcAbscissa k t)) / 2 +
      (rim g (arcAbscissa k t) - holeEdge k (arcAbscissa k t)) / 2) =
        sign s * rim g (arcAbscissa k t) by ring, mul_pow, sq (sign s), hs, one_mul, rim,
      Real.sq_sqrt (by linarith)]
    ring

/-- A point of the edge of a hole on a side, over an abscissa. -/
theorem incl_edgePoint (i : Fin g) {x : ℝ} (hx : |x - holeAbscissa i| ≤ 1) (s : Bool) :
    InRegion g (x, sign s * holeEdge i x) ∧
      factor g (some i) (incl (lift g true (x, sign s * holeEdge i x))) = 0 ∧
      incl (lift g true (x, sign s * holeEdge i x)) 2 = 0 := by
  have hsq : 0 ≤ 1 - (x - holeAbscissa i) ^ 2 := by
    have := (sq_le_one_iff_abs_le_one _).2 hx
    linarith
  have h0 : factor g (some i) !₂[x, sign s * holeEdge i x, 0] = 0 := by
    have e : sign s ^ 2 = 1 := by rw [sq, sign_mul_self]
    simp [factor, mul_pow, e, holeEdge, Real.sq_sqrt hsq]
    simp [holeAbscissa]
  have hr : InRegion g (x, sign s * holeEdge i x) := fun l => by
    rcases eq_or_ne l (some i) with rfl | hl
    · exact h0.ge
    · exact (factor_pos_of_nonpos h0.le hl.symm).le
  rw [incl_lift true hr]
  refine ⟨hr, ?_, ?_⟩
  · simpa [factor] using h0
  · simp [profile_eq_zero h0]

/-- The edge of a hole on a side is a path. -/
theorem joinedIn_edge (i : Fin g) {x₀ x₁ : ℝ} (h₀ : |x₀ - holeAbscissa i| ≤ 1)
    (h₁ : |x₁ - holeAbscissa i| ≤ 1) (s τ : Bool) :
    JoinedIn (quarter g (s, τ) ∩ {p | incl p 2 = 0 ∧ factor g none (incl p) ≠ 0 ∧
        incl p 0 ∈ uIcc x₀ x₁})
      (lift g true (x₀, sign s * holeEdge i x₀)) (lift g true (x₁, sign s * holeEdge i x₁)) := by
  let x : I → ℝ := fun t => (1 - (t : ℝ)) * x₀ + t * x₁
  have hx : ∀ t, x t ∈ uIcc x₀ x₁ := fun t => by
    simpa [x, segment_eq_uIcc, smul_eq_mul] using
      (convex_segment x₀ x₁ (left_mem_segment ℝ x₀ x₁) (right_mem_segment ℝ x₀ x₁)
        (sub_nonneg.2 t.2.2) t.2.1 (by ring))
  have hb : ∀ t, |x t - holeAbscissa i| ≤ 1 := fun t => by
    obtain ⟨a, b⟩ := abs_le.1 h₀
    obtain ⟨c, d⟩ := abs_le.1 h₁
    have h := hx t
    have hl := le_min (show holeAbscissa i - 1 ≤ x₀ by linarith)
      (show holeAbscissa i - 1 ≤ x₁ by linarith)
    have hu := max_le (show x₀ ≤ holeAbscissa i + 1 by linarith)
      (show x₁ ≤ holeAbscissa i + 1 by linarith)
    exact abs_le.2 ⟨by linarith [hl.trans h.1], by linarith [h.2.trans hu]⟩
  refine ⟨{ toFun := fun t => lift g true (x t, sign s * holeEdge i (x t))
            continuous_toFun := continuous_lift true (by unfold x holeEdge; fun_prop)
              fun t => (incl_edgePoint i (hb t) s).1
            source' := by simp [x]
            target' := by simp [x] }, fun t => ?_⟩
  obtain ⟨hr, h0, h2⟩ := incl_edgePoint i (hb t) s
  refine ⟨⟨?_, ?_⟩, h2, (factor_pos_of_nonpos h0.le (by simp)).ne', ?_⟩
  · show 0 ≤ sign s * incl (lift g true (x t, sign s * holeEdge i (x t))) 1
    rw [incl_lift true hr]
    simp [← mul_assoc, holeEdge, Real.sqrt_nonneg]
  · show 0 ≤ sign τ * incl (lift g true (x t, sign s * holeEdge i (x t))) 2
    rw [h2, mul_zero]
  · show incl (lift g true (x t, sign s * holeEdge i (x t))) 0 ∈ uIcc x₀ x₁
    simpa [incl_lift true hr] using hx t

/-- The inner end of the band across a hole is on the edge. -/
theorem arcBand_half (hk : k < g) (s : Bool) (t : ℝ) : arcBand g k s (1 / 2, t) =
    lift g true (arcAbscissa k t, sign s * holeEdge k (arcAbscissa k t)) := by
  have h : incl (arcBand g k s (1 / 2, t)) 2 = 0 := by
    simp [incl_arcBand hk, arcPoint, show 2 * Real.pi * 2⁻¹ = Real.pi by ring]
  rw [← lift_plane (p := arcBand g k s (1 / 2, t)) (b := true) (by rw [h, mul_zero])]
  congr 1
  simp [plane, incl_arcBand hk, arcPoint, arcPlane, arcMiddle, arcRadius,
    show 2 * Real.pi * 2⁻¹ = Real.pi by ring]
  ring_nf
  simp

/-- A point with height zero lifts from its projection in either sheet. -/
theorem lift_plane_of_height {p : Surface g} (h : incl p 2 = 0) (τ : Bool) :
    lift g τ (plane p) = p := lift_plane (by rw [h, mul_zero])

/-- The points the twists along all bands across the hole fix. -/
private def stillSet (g : ℕ) (s : Bool) (k : ℕ) : Set (Surface g) :=
  {p | sign s * incl p 1 ≤ 0 ∨
    (incl p 2 = 0 ∧ factor g none (incl p) ≠ 0 ∧ 1 / 4 ≤ |incl p 0 - holeAbscissa k|)}

namespace IsHoleBand

/-- The twist fixes those points. -/
private theorem twist_eq_self (hb : IsHoleBand g s k b) (hk : k < g) (n : ℤ) {p : Surface g}
    (hp : p ∈ stillSet g s k) : Band.twist b n p = p := by
  by_cases hr : p ∈ range b
  swap
  · exact Band.twist_of_notMem hr n
  obtain ⟨u, rfl⟩ := hr
  rcases hp with hp | ⟨hz, hf, hx⟩
  · exact absurd hp (not_le.2 (hb.side u))
  refine Band.twist_apply_of_notMem_Icc hb.isAnnularBand n fun hu => ?_
  have hsin : Real.sin (2 * Real.pi * u.1) = 0 := by
    by_contra h
    exact hb.height u h hz
  obtain ⟨m, hm⟩ := Real.sin_eq_zero_iff.1 hsin
  have hu1 : u.1 = (m : ℝ) / 2 := by
    have := mul_left_cancel₀ Real.pi_ne_zero
      (show Real.pi * (m : ℝ) = Real.pi * (2 * u.1) by linarith)
    linarith
  rcases Int.even_or_odd' m with ⟨l, rfl | rfl⟩
  · refine hf ?_
    rw [show u = (0 + ((l : ℤ) : ℝ), u.2) from Prod.ext (by rw [hu1]; push_cast; ring) rfl,
      hb.isAnnularBand.apply_add_int]
    exact hb.outer _
  · rw [show u = (1 / 2 + ((l : ℤ) : ℝ), u.2) from Prod.ext (by rw [hu1]; push_cast; ring) rfl,
      hb.isAnnularBand.apply_add_int, hb.inner, (arcBand_coord hk s _).1, arcAbscissa,
      add_sub_cancel_left, abs_div, abs_of_pos Real.pi_pos, le_div_iff₀ Real.pi_pos] at hx
    have hlo := Real.arctan_strictMono (show (-1 : ℝ) < u.2 by linarith [hu.1])
    have hhi := Real.arctan_strictMono (show u.2 < (1 : ℝ) by linarith [hu.2])
    rw [Real.arctan_one] at hhi
    rw [Real.arctan_neg, Real.arctan_one] at hlo
    have : |Real.arctan u.2| < Real.pi / 4 := abs_lt.2 ⟨hlo, hhi⟩
    simp only at hx
    linarith

/-- The twist fixes the base point. -/
theorem twist_base (hb : IsHoleBand g s k b) (hk : k < g) (n : ℤ) :
    Band.twist b n (base g) = base g :=
  hb.twist_eq_self hk n (Or.inl (by simp))

/-- The rim end of the band is joined to the base point along both sheets. -/
theorem joinedIn_zero (hb : IsHoleBand g s k b) (t : ℝ) :
    JoinedIn (quarter g (s, true) ∩ quarter g (s, false)) (base g) (b (0, t)) := by
  have h0 := hb.outer t
  have hz : incl (b (0, t)) 2 = 0 := (height_eq_zero_iff _).2 ⟨none, h0⟩
  have hx : incl (b (0, t)) 0 ^ 2 ≤ (3 * (g : ℝ) + 2) ^ 2 := by
    simp only [factor] at h0
    nlinarith
  have hy : incl (b (0, t)) 1 = sign s * rim g (incl (b (0, t)) 0) := by
    have hsd := hb.side (0, t)
    have e : (sign s * incl (b (0, t)) 1) ^ 2 = rim g (incl (b (0, t)) 0) ^ 2 := by
      rw [rim, Real.sq_sqrt (sub_nonneg.2 hx), mul_pow, sq (sign s), sign_mul_self]
      simp only [factor] at h0
      linarith
    have := (pow_left_inj₀ hsd.le (Real.sqrt_nonneg _) two_ne_zero).1 e
    calc incl (b (0, t)) 1 = sign s * (sign s * incl (b (0, t)) 1) := by
          rw [← mul_assoc, sign_mul_self, one_mul]
      _ = _ := by rw [this]; rfl
  rw [← lift_plane_of_height hz true, show plane (b (0, t)) =
    (incl (b (0, t)) 0, sign s * rim g (incl (b (0, t)) 0)) from Prod.ext rfl hy]
  exact (joinedIn_rim (abs_le_of_sq_le_sq hx (by positivity)) s true false).symm

/-- The band lies in the quarter of its sheet. -/
theorem mem_quarter (hb : IsHoleBand g s k b) {τ : Bool} {u : ℝ × ℝ}
    (h : 0 ≤ sign τ * Real.sin (2 * Real.pi * u.1)) : b u ∈ quarter g (s, τ) :=
  ⟨(hb.side u).le, hb.sheet u τ h⟩

/-- Paths with lifts in the band with the same ends are homotopic. -/
theorem homotopic (hb : IsHoleBand g s k b) {x y : Surface g} (γ δ : Path x y) {u v : ℝ × ℝ}
    (γ' δ' : Path u v) (hγ : ∀ t, b (γ' t) = γ t) (hδ : ∀ t, b (δ' t) = δ t) : mk γ = mk δ := by
  let e : C(ℝ × ℝ, Surface g) := ⟨b, hb.isAnnularBand.contMDiff.continuous⟩
  have := (SimplyConnectedSpace.paths_homotopic γ' δ').map e
  have hu : x = e u := by simpa [e] using (hγ 0).symm
  have hv : y = e v := by simpa [e] using (hγ 1).symm
  refine Path.Homotopic.Quotient.eq.2 ?_
  convert this.pathCast hu hv <;> ext t <;> simp [e, hγ, hδ]

/-- Going `n` times round the band through the inner end of its left side. -/
def circle (hb : IsHoleBand g s k b) (n : ℤ) :
    Path (arcBand g k s (1 / 2, -1)) (arcBand g k s (1 / 2, -1)) where
  toFun t := b (1 / 2 + (t : ℝ) * n, -1)
  continuous_toFun := hb.isAnnularBand.contMDiff.continuous.comp (by fun_prop)
  source' := by simpa using hb.inner (-1)
  target' := by simpa using (hb.isAnnularBand.apply_add_int (1 / 2) (-1) n).trans (hb.inner (-1))

/-- Going round once more. -/
theorem mk_circle_add_one (hb : IsHoleBand g s k b) (n : ℤ) :
    mk (hb.circle (n + 1)) = (mk (hb.circle n)).trans (mk (hb.circle 1)) := by
  rw [← Path.Homotopic.Quotient.mk_trans]
  refine hb.homotopic _ _ (planeSegment (1 / 2, -1) (1 / 2 + ((n + 1 : ℤ) : ℝ), -1))
    ((planeSegment (1 / 2, -1) (1 / 2 + (n : ℝ), -1)).trans
      (planeSegment (1 / 2 + (n : ℝ), -1) (1 / 2 + ((n + 1 : ℤ) : ℝ), -1)))
    (fun t => ?_) fun t => ?_
  · simp only [planeSegment, circle, Path.coe_mk_mk]
    congr 1
    ext <;> simp <;> ring
  · rw [Path.trans_apply, Path.trans_apply]
    split_ifs
    · simp only [planeSegment, circle, Path.coe_mk_mk]
      congr 1
      ext <;> simp <;> ring
    · simp only [planeSegment, circle, Path.coe_mk_mk]
      set t' : ℝ := 2 * (t : ℝ) - 1
      rw [show ((1 - t') • ((1 / 2 + (n : ℝ), -1) : ℝ × ℝ) +
          t' • ((1 / 2 + ((n + 1 : ℤ) : ℝ), -1) : ℝ × ℝ)) = (1 / 2 + t' * ((1 : ℤ) : ℝ) + n, -1) by
        ext <;> simp <;> ring]
      exact hb.isAnnularBand.apply_add_int _ _ n

/-- Going once round changes sheets at the edge, whichever the band. -/
theorem mk_circle_one (hb : IsHoleBand g s k b)
    (h₁ : arcBand g k s (1 / 2, -1) ∈ quarter g (s, true))
    (h₀ : arcBand g k s (1 / 2, -1) ∈ quarter g (s, false)) :
    mk (hb.circle 1) = (ray h₀).symm.trans (ray h₁) := by
  have hper : b (1, -1) = b (0, -1) := by simpa using hb.isAnnularBand.periodic 0 (-1)
  have hj := hb.joinedIn_zero (-1)
  have hP : ∀ τ, b (0, -1) ∈ quarter g (s, τ) := fun τ => hb.mem_quarter (by simp)
  let c₁ : Path (arcBand g k s (1 / 2, -1)) (b (0, -1)) :=
    { toFun := fun t => b (1 / 2 + (t : ℝ) / 2, -1)
      continuous_toFun := hb.isAnnularBand.contMDiff.continuous.comp (by fun_prop)
      source' := by simpa using hb.inner (-1)
      target' := by norm_num [hper] }
  let c₂ : Path (b (0, -1)) (arcBand g k s (1 / 2, -1)) :=
    { toFun := fun t => b (1 + (t : ℝ) / 2, -1)
      continuous_toFun := hb.isAnnularBand.contMDiff.continuous.comp (by fun_prop)
      source' := by simpa using hper
      target' := by
        show b (1 + ((1 : I) : ℝ) / 2, -1) = _
        rw [show (1 + ((1 : I) : ℝ) / 2) = 1 / 2 + ((1 : ℤ) : ℝ) by norm_num,
          hb.isAnnularBand.apply_add_int, hb.inner] }
  have hsplit : mk (hb.circle 1) = (mk c₁).trans (mk c₂) := by
    rw [← Path.Homotopic.Quotient.mk_trans]
    refine hb.homotopic _ _ (planeSegment (1 / 2, -1) (3 / 2, -1))
      ((planeSegment (1 / 2, -1) (1, -1)).trans (planeSegment (1, -1) (3 / 2, -1)))
      (fun t => ?_) fun t => ?_
    · simp only [planeSegment, circle, Path.coe_mk_mk]
      congr 1
      ext <;> simp <;> ring
    · rw [Path.trans_apply, Path.trans_apply]
      split_ifs <;> simp only [planeSegment, c₁, c₂, Path.coe_mk_mk] <;> congr 1 <;>
        ext <;> simp <;> ring
  have hc₁ : range c₁ ⊆ quarter g (s, false) := range_subset_iff.2 fun t => hb.mem_quarter (by
    simp only [sign, Bool.false_eq_true, if_false, neg_one_mul, neg_nonneg]
    rw [show 2 * Real.pi * (1 / 2 + (t : ℝ) / 2) = (t : ℝ) * Real.pi + Real.pi by ring,
      Real.sin_add_pi, neg_nonpos]
    exact Real.sin_nonneg_of_nonneg_of_le_pi (mul_nonneg t.2.1 Real.pi_pos.le)
      (mul_le_of_le_one_left Real.pi_pos.le t.2.2))
  have hc₂ : range c₂ ⊆ quarter g (s, true) := range_subset_iff.2 fun t => hb.mem_quarter (by
    simp only [sign, if_true, one_mul]
    rw [show 2 * Real.pi * (1 + (t : ℝ) / 2) = (t : ℝ) * Real.pi + 2 * Real.pi by ring,
      Real.sin_add_two_pi]
    exact Real.sin_nonneg_of_nonneg_of_le_pi (mul_nonneg t.2.1 Real.pi_pos.le)
      (mul_le_of_le_one_left Real.pi_pos.le t.2.2))
  have hrange : ∀ τ, range hj.somePath ⊆ quarter g (s, τ) := fun τ => range_subset_iff.2 fun t => by
    cases τ
    exacts [(hj.somePath_mem t).2, (hj.somePath_mem t).1]
  have hr : ray (hP false) = ray (hP true) := by
    rw [← mk_eq_ray _ (hrange false), ← mk_eq_ray _ (hrange true)]
  have e₁ := ray_trans_mk h₀ (hP false) hc₁
  have e₂ := ray_trans_mk (hP true) h₁ hc₂
  rw [hsplit, ← e₂, ← hr, ← e₁]
  simp only [Path.Homotopic.Quotient.trans_assoc]
  rw [← Path.Homotopic.Quotient.trans_assoc (ray h₀).symm]
  simp

/-- The circles of two bands agree. -/
theorem mk_circle_eq (hb : IsHoleBand g s k b) (hb' : IsHoleBand g s k b') (n : ℤ) :
    mk (hb.circle n) = mk (hb'.circle n) := by
  have hm : ∀ τ, arcBand g k s (1 / 2, -1) ∈ quarter g (s, τ) := fun τ => by
    rw [← hb.inner]
    exact hb.mem_quarter (by simp [show 2 * Real.pi * 2⁻¹ = Real.pi by ring])
  have h1 : mk (hb.circle 1) = mk (hb'.circle 1) := by
    rw [hb.mk_circle_one (hm _) (hm _), hb'.mk_circle_one (hm _) (hm _)]
  induction n using Int.induction_on with
  | zero =>
    refine congrArg mk (Path.ext (funext fun t => ?_))
    show b (1 / 2 + (t : ℝ) * ((0 : ℤ) : ℝ), -1) = b' (1 / 2 + (t : ℝ) * ((0 : ℤ) : ℝ), -1)
    simp only [Int.cast_zero, mul_zero, add_zero, hb.inner, hb'.inner]
  | succ n ih => rw [mk_circle_add_one, mk_circle_add_one, ih, h1]
  | pred n ih =>
    have h := mk_circle_add_one hb (-(n : ℤ) - 1)
    have h' := mk_circle_add_one hb' (-(n : ℤ) - 1)
    rw [sub_add_cancel] at h h'
    have := congrArg (·.trans (mk (hb'.circle 1)).symm) ((h.symm.trans ih).trans h')
    simpa [h1, Path.Homotopic.Quotient.trans_assoc] using this

section Twist

variable (hb : IsHoleBand g s k b) (hb' : IsHoleBand g s k b') (hk : k < g) (n : ℤ)
  {F F' : C(Surface g, Surface g)} (hF : ∀ x, F x = Band.twist b n x)
  (hF' : ∀ x, F' x = Band.twist b' n x)
include hb hb' hk hF hF'

/-- Some path in each quarter to each right end is moved alike. -/
theorem exists_path (q : Bool × Bool) {l : ℕ} (hl : l ≤ g) :
    ∃ (γ : Path (base g) (rightEnd g l)) (h₀ : F (base g) = base g)
        (h₁ : F (rightEnd g l) = rightEnd g l)
      (h₀' : F' (base g) = base g) (h₁' : F' (rightEnd g l) = rightEnd g l),
      range γ ⊆ quarter g q ∧ mk ((γ.map F.continuous).cast h₀.symm h₁.symm) =
        mk ((γ.map F'.continuous).cast h₀'.symm h₁'.symm) := by
  have fix : ∀ p ∈ stillSet g s k, F p = p ∧ F' p = p := fun p hp =>
    ⟨(hF p).trans (hb.twist_eq_self hk n hp), (hF' p).trans (hb'.twist_eq_self hk n hp)⟩
  have still : ∀ {x y : Surface g}, JoinedIn (quarter g q ∩ stillSet g s k) x y →
      ∃ (γ : Path x y) (h₀ : F x = x) (h₁ : F y = y) (h₀' : F' x = x) (h₁' : F' y = y),
      range γ ⊆ quarter g q ∧ mk ((γ.map F.continuous).cast h₀.symm h₁.symm) =
        mk ((γ.map F'.continuous).cast h₀'.symm h₁'.symm) := fun {x y} hj =>
    ⟨hj.somePath, (fix _ hj.source_mem.2).1, (fix _ hj.target_mem.2).1, (fix _ hj.source_mem.2).2,
      (fix _ hj.target_mem.2).2, range_subset_iff.2 fun t => (hj.somePath_mem t).1,
      congrArg mk (Path.ext (funext fun t =>
        ((fix _ (hj.somePath_mem t).2).1.trans (fix _ (hj.somePath_mem t).2).2.symm)))⟩
  have glue : ∀ {x y z : Surface g}
      (_ : ∃ (γ : Path x y) (h₀ : F x = x) (h₁ : F y = y) (h₀' : F' x = x) (h₁' : F' y = y),
        range γ ⊆ quarter g q ∧ mk ((γ.map F.continuous).cast h₀.symm h₁.symm) =
          mk ((γ.map F'.continuous).cast h₀'.symm h₁'.symm))
      (_ : ∃ (γ : Path y z) (h₀ : F y = y) (h₁ : F z = z) (h₀' : F' y = y) (h₁' : F' z = z),
        range γ ⊆ quarter g q ∧ mk ((γ.map F.continuous).cast h₀.symm h₁.symm) =
          mk ((γ.map F'.continuous).cast h₀'.symm h₁'.symm)),
      ∃ (γ : Path x z) (h₀ : F x = x) (h₁ : F z = z) (h₀' : F' x = x) (h₁' : F' z = z),
        range γ ⊆ quarter g q ∧ mk ((γ.map F.continuous).cast h₀.symm h₁.symm) =
          mk ((γ.map F'.continuous).cast h₀'.symm h₁'.symm) := by
    rintro x y z ⟨γ, a, c, a', c', hγ, e⟩ ⟨δ, c₁, d, c₁', d', hδ, e'⟩
    refine ⟨γ.trans δ, a, d, a', d', by simp [Path.trans_range, hγ, hδ], ?_⟩
    have split : ∀ (G : C(Surface g, Surface g)) (u : G x = x) (v : G y = y) (w : G z = z),
        ((γ.trans δ).map G.continuous).cast u.symm w.symm =
          ((γ.map G.continuous).cast u.symm v.symm).trans
            ((δ.map G.continuous).cast v.symm w.symm) := fun G u v w =>
      Path.ext (funext fun t => by
        simp only [Path.cast_coe, Path.map_coe, comp_apply, Path.trans_apply]
        split_ifs <;> rfl)
    rw [split F a c d, split F' a' c' d', Path.Homotopic.Quotient.mk_trans,
      Path.Homotopic.Quotient.mk_trans, e, e']
  obtain ⟨sd, τ⟩ := q
  by_cases hsd : sd = s
  swap
  · refine still ((joinedIn_base (rightEnd_mem l (sd, τ))).mono fun p hp => ⟨hp, Or.inl ?_⟩)
    have h1 := hp.1
    rw [show sd = !s by cases sd <;> cases s <;> simp at hsd ⊢] at h1
    cases s <;> simp [sign] at h1 ⊢ <;> linarith
  subst hsd
  have seg : ∀ {j : ℕ}, j ≤ g → ∀ {x : ℝ}, -(3 * (g : ℝ) + 2) ≤ x →
      (j = 0 ∨ 3 * (j : ℝ) + 1 ≤ x) → x ≤ 3 * (j : ℝ) + 2 →
      JoinedIn (quarter g (sd, τ) ∩ stillSet g sd k) (lift g τ (x, 0)) (rightEnd g j) :=
    fun hj _ h₁ h₂ h₃ => (joinedIn_segment hj h₁ h₂ h₃ sd (!sd) τ).mono fun p hp =>
      ⟨hp.1, Or.inl (by
        have h1 := hp.2.1
        cases sd <;> simp [sign] at h1 ⊢ <;> linarith)⟩
  induction l with
  | zero =>
    have h := seg hl (x := -(3 * (g : ℝ) + 2)) le_rfl (Or.inl rfl)
      (by linarith [g.cast_nonneg (α := ℝ)])
    rw [show lift g τ (-(3 * (g : ℝ) + 2), 0) = base g from
      (congrArg (lift g τ) (by simp [plane])).trans
        (lift_plane_of_height (p := base g) (by simp) τ)] at h
    exact still h
  | succ l ih =>
    have hlg : l < g := hl
    have hl' : (l : ℝ) + 1 ≤ g := by exact_mod_cast hlg
    set c := holeAbscissa l with hc
    have hedge : ∀ x, |x - c| = 1 →
        lift g true (x, sign sd * holeEdge l x) = lift g true (x, 0) := fun x hx => by
      simp [holeEdge, ← hc, ← sq_abs, hx]
    have ends : rightEnd g l = lift g true (c - 1, sign sd * holeEdge l (c - 1)) ∧
        lift g τ (c + 1, 0) = lift g true (c + 1, sign sd * holeEdge l (c + 1)) := by
      refine ⟨?_, ?_⟩
      · rw [hedge _ (by simp), rightEnd, hc, holeAbscissa]; ring_nf
      · obtain ⟨hr, -, h2⟩ := incl_edgePoint ⟨l, hlg⟩ (x := c + 1) (by simp [hc]) sd
        rw [← lift_plane_of_height h2 τ]
        refine congrArg (lift g τ) (Prod.ext ?_ ?_) <;>
          · simp only [plane, incl_lift true hr]
            simp [holeEdge, hc]
    refine glue (ih hlg.le) (glue ?_ (still (seg hl (x := c + 1) (by
      simp only [hc, holeAbscissa]; linarith [g.cast_nonneg (α := ℝ), l.cast_nonneg (α := ℝ)])
      (Or.inr (by simp [hc, holeAbscissa]))
      (by simp [hc, holeAbscissa]))))
    rw [ends.1, ends.2]
    rcases ne_or_eq l k with hne | rfl
    · refine still ((joinedIn_edge ⟨l, hlg⟩ (x₀ := c - 1) (x₁ := c + 1) (by simp [hc])
        (by simp [hc]) sd τ).mono fun p ⟨hp, hz, hf, hx⟩ => ⟨hp, Or.inr ⟨hz, hf, ?_⟩⟩)
      rw [uIcc_of_le (by linarith)] at hx
      have : (3 : ℝ) ≤ |c - holeAbscissa k| := by
        simp only [hc, holeAbscissa]
        rcases lt_or_gt_of_ne hne with h | h
        · have : (l : ℝ) + 1 ≤ k := by exact_mod_cast h
          rw [abs_of_nonpos (by linarith)]; linarith
        · have : (k : ℝ) + 1 ≤ l := by exact_mod_cast h
          rw [abs_of_nonneg (by linarith)]; linarith
      have h1 : |incl p 0 - c| ≤ 1 := abs_le.2 ⟨by linarith [hx.1], by linarith [hx.2]⟩
      calc (1 / 4 : ℝ) ≤ |c - holeAbscissa k| - |incl p 0 - c| := by linarith
        _ ≤ |incl p 0 - holeAbscissa k| := by
          rw [abs_sub_comm (incl p 0) c]
          linarith [abs_sub_le c (incl p 0) (holeAbscissa k)]
    have ha := arcAbscissa_one l
    rw [← hc] at ha
    have edgeStill : ∀ {x₀ x₁ : ℝ}, |x₀ - c| ≤ 1 → |x₁ - c| ≤ 1 →
        (∀ x ∈ uIcc x₀ x₁, 1 / 4 ≤ |x - c|) →
        JoinedIn (quarter g (sd, τ) ∩ stillSet g sd l) (lift g true (x₀, sign sd * holeEdge l x₀))
          (lift g true (x₁, sign sd * holeEdge l x₁)) := fun h₀ h₁ h =>
      (joinedIn_edge ⟨l, hlg⟩ h₀ h₁ sd τ).mono fun p ⟨hp, hz, hf, hx⟩ =>
        ⟨hp, Or.inr ⟨hz, hf, h _ hx⟩⟩
    refine glue (glue (y := arcBand g l sd (1 / 2, -1)) ?_ (?_ : ∃ (γ : Path
      (arcBand g l sd (1 / 2, -1)) (arcBand g l sd (1 / 2, 1))) (_ : F _ = _) (_ : F _ = _)
      (_ : F' _ = _) (_ : F' _ = _), _)) ?_
    · rw [arcBand_half hk, ha.2]
      refine still (edgeStill (by simp) (by simp [abs_of_pos]; norm_num) fun x hx => ?_)
      rw [uIcc_of_le (by linarith)] at hx
      rw [abs_of_nonpos (by linarith [hx.2])]
      linarith [hx.2]
    swap
    · rw [arcBand_half hk, ha.1]
      refine still (edgeStill (by simp [abs_of_pos]; norm_num) (by simp) fun x hx => ?_)
      rw [uIcc_of_le (by linarith)] at hx
      rw [abs_of_nonneg (by linarith [hx.1])]
      linarith [hx.1]
    -- the part of the edge in the bands
    let across : Path (arcBand g l sd (1 / 2, -1)) (arcBand g l sd (1 / 2, 1)) :=
      { toFun := fun t => arcBand g l sd (1 / 2, 2 * (t : ℝ) - 1)
        continuous_toFun :=
          (isAnnularBand_arcBand hk sd).contMDiff.continuous.comp (by fun_prop)
        source' := by simp
        target' := by norm_num }
    have hstep : Band.step (-1) = 0 ∧ Band.step 1 = 1 :=
      ⟨Real.smoothTransition.zero_of_nonpos (by norm_num),
        Real.smoothTransition.one_of_one_le (by norm_num)⟩
    have spiral : ∀ {e : ℝ × ℝ → Surface g} (he : IsHoleBand g sd l e) (G : C(Surface g, Surface g))
        (_ : ∀ x, G x = Band.twist e n x)
        (u : G (arcBand g l sd (1 / 2, -1)) = arcBand g l sd (1 / 2, -1))
        (v : G (arcBand g l sd (1 / 2, 1)) = arcBand g l sd (1 / 2, 1)),
        mk ((across.map G.continuous).cast u.symm v.symm) =
          (mk (he.circle n)).trans (mk across) := by
      intro e he G hG u v
      rw [← Path.Homotopic.Quotient.mk_trans]
      let γ' : Path ((1 / 2, -1) : ℝ × ℝ) (1 / 2 + (n : ℝ), 1) :=
        { toFun := fun t => (1 / 2 + n * Band.step (2 * (t : ℝ) - 1), 2 * (t : ℝ) - 1)
          continuous_toFun := by
            have := Band.contDiff_step.continuous
            fun_prop
          source' := by simp [hstep.1]
          target' := by norm_num [hstep.2] }
      refine he.homotopic _ _ γ' ((planeSegment (1 / 2, -1) (1 / 2 + (n : ℝ), -1)).trans
        (planeSegment (1 / 2 + (n : ℝ), -1) (1 / 2 + (n : ℝ), 1))) (fun t => ?_) fun t => ?_
      · show e (1 / 2 + n * Band.step (2 * (t : ℝ) - 1), 2 * (t : ℝ) - 1) =
          G (arcBand g l sd (1 / 2, 2 * (t : ℝ) - 1))
        rw [hG, ← he.inner, Band.twist_apply he.isAnnularBand, Band.shear]
      · rw [Path.trans_apply, Path.trans_apply]
        split_ifs <;> simp only [planeSegment, circle, across, Path.coe_mk_mk]
        · congr 1
          ext <;> simp <;> ring
        · set u : ℝ := 2 * (t : ℝ) - 1
          rw [show ((1 - u) • ((1 / 2 + (n : ℝ), -1) : ℝ × ℝ) +
              u • ((1 / 2 + (n : ℝ), 1) : ℝ × ℝ)) = (1 / 2 + ((n : ℤ) : ℝ), 2 * u - 1) by
            ext <;> simp <;> ring, he.isAnnularBand.apply_add_int, he.inner]
    have fixEnd : ∀ t : ℝ, t ∉ Icc (-(1 / 2) : ℝ) (1 / 2) →
        F (arcBand g l sd (1 / 2, t)) = arcBand g l sd (1 / 2, t) ∧
          F' (arcBand g l sd (1 / 2, t)) = arcBand g l sd (1 / 2, t) := fun t ht => by
      refine ⟨?_, ?_⟩
      · rw [hF, ← hb.inner, Band.twist_apply_of_notMem_Icc hb.isAnnularBand n (q := (1 / 2, t)) ht]
      · rw [hF', ← hb'.inner, Band.twist_apply_of_notMem_Icc hb'.isAnnularBand n
            (q := (1 / 2, t)) ht]
    obtain ⟨f₀, f₀'⟩ := fixEnd (-1) fun h => by norm_num at h
    obtain ⟨f₁, f₁'⟩ := fixEnd 1 fun h => by norm_num at h
    refine ⟨across, f₀, f₁, f₀', f₁', range_subset_iff.2 fun t => ?_, ?_⟩
    · show arcBand g l sd (1 / 2, 2 * (t : ℝ) - 1) ∈ quarter g (sd, τ)
      exact (isHoleBand_arcBand hk sd).mem_quarter
        (by simp [show 2 * Real.pi * 2⁻¹ = Real.pi by ring])
    · rw [spiral hb F hF f₀ f₁, spiral hb' F' hF' f₀' f₁', hb.mk_circle_eq hb']

/-- The twists act alike on the crossings. -/
theorem mapOfEq_switch_eq (h₀ : F (base g) = base g) (h₀' : F' (base g) = base g)
    (q q' : Bool × Bool) {l : ℕ} (hl : l ≤ g) :
    FundamentalGroup.mapOfEq F h₀ (crossing g q q' l) =
      FundamentalGroup.mapOfEq F' h₀' (crossing g q q' l) := by
  obtain ⟨γ, _, h₁, _, h₁', hγ, e⟩ := exists_path hb hb' hk n hF hF' q hl
  obtain ⟨δ, _, _, _, _, hδ, e'⟩ := exists_path hb hb' hk n hF hF' q' hl
  set L : ∀ (G : C(Surface g, Surface g)) (_ : G (base g) = base g) (_ : G (rightEnd g l) =
      rightEnd g l) (γ : Path (base g) (rightEnd g l)), Path.Homotopic.Quotient (base g)
          (rightEnd g l) :=
    fun G u v γ => mk ((γ.map G.continuous).cast u.symm v.symm)
  have main : ∀ (G : C(Surface g, Surface g)) (u : G (base g) = base g)
      (v : G (rightEnd g l) = rightEnd g l),
      FundamentalGroup.mapOfEq G u (crossing g q q' l) =
        (FundamentalGroup.fromPath ((L G u v γ).trans (ray (rightEnd_mem l q)).symm))⁻¹ *
          switch (rightEnd_mem l q) (rightEnd_mem l q') *
          FundamentalGroup.fromPath ((L G u v δ).trans (ray (rightEnd_mem l q')).symm) :=
              fun G u v =>
    mapOfEq_switch (f := G) u v (rightEnd_mem l q) (rightEnd_mem l q') hγ hδ
      (by simp [L, FundamentalGroup.toPath, FundamentalGroup.fromPath,
        Path.Homotopic.Quotient.trans_assoc])
      (by simp [L, FundamentalGroup.toPath, FundamentalGroup.fromPath,
        Path.Homotopic.Quotient.trans_assoc])
  rw [main F h₀ h₁, main F' h₀' h₁', show L F h₀ h₁ γ = L F' h₀' h₁' γ from e,
    show L F h₀ h₁ δ = L F' h₀' h₁' δ from e']

end Twist

/-- The twist along the band acts on the loops as the twist across the hole. -/
theorem loopAction_eq (hb : IsHoleBand g s k b) (hk : k < g) {n : ℤ}
    (φ : Surface g ≃ₘ⟮𝓡 2, 𝓡 2⟯ Surface g) (hφ : ∀ x, φ x = Band.twist b n x)
    (hφ₀ : φ (base g) = base g) (γ : FundamentalGroup (Surface g) (base g)) :
    loopAction φ hφ₀ γ = loopAction (arcTwist g s hk n) (arcTwist_base hk n) γ := by
  have key : ∀ q q' l, l ≤ g → loopAction φ hφ₀ (crossing g q q' l) =
      loopAction (arcTwist g s hk n) (arcTwist_base hk n) (crossing g q q' l) := fun q q' l hl =>
    hb.mapOfEq_switch_eq (isHoleBand_arcBand hk s) hk n (F := ⟨φ, φ.continuous⟩)
      (F' := ⟨arcTwist g s hk n, (arcTwist g s hk n).continuous⟩) hφ (fun _ => rfl) hφ₀
      (arcTwist_base hk n) q q' hl
  refine DFunLike.congr_fun (hom_ext_loops (f := loopAction φ hφ₀) (fun l hl => ?_)
    fun l hl => ?_) γ
  · simp only [show (loops g).x l = crossing g (true, true) (false, true) l *
        (crossing g (true, true) (false, true) (l + 1))⁻¹ from rfl, map_mul, map_inv,
      key _ _ _ hl.le, key _ _ _ (show l + 1 ≤ g from hl)]
  · simp only [show (loops g).s l = (crossing g (true, true) (true, false) l)⁻¹ from rfl, map_inv,
      key _ _ _ hl.le]

/-- From genus two on the twist along the band is isotopic to that across the hole. -/
theorem twistClass_eq (hb : IsHoleBand g s k b) (hg : 2 ≤ g) (hk : k < g) (n : ℤ) :
    Band.twistClass (StandardCollar.orientation g) hb.isAnnularBand n =
      Band.twistClass (StandardCollar.orientation g) (isAnnularBand_arcBand hk s) n := by
  let φ : Surface g ≃ₘ⟮𝓡 2, 𝓡 2⟯ Surface g :=
    { toEquiv := (Band.twistHomeomorph hb.isAnnularBand n).toEquiv
      contMDiff_toFun := Band.contMDiff_twist hb.isAnnularBand n
      contMDiff_invFun := Band.contMDiff_twist hb.isAnnularBand (-n) }
  obtain ⟨F, G, hF, hG, hGF, hFG, -, h₀, h₁⟩ := isSmoothlyIsotopicToId_of_loopAction_eq hg φ
    (arcTwist g s hk n) (hb.twist_base hk n) (arcTwist_base hk n)
    (hb.loopAction_eq hk φ (fun _ => rfl) (hb.twist_base hk n))
  exact MappingClassGroup.mk_eq_mk_iff.2
    ⟨F, G, hF, hG, hGF, hFG, fun _ _ hp => hp.elim, h₀, fun x => h₁ x⟩

end IsHoleBand

/-- The inner end of the band across a hole is on the edge, without height. -/
theorem incl_arcBand_half (hk : k < g) (s : Bool) (t : ℝ) : incl (arcBand g k s (1 / 2, t)) =
    !₂[arcAbscissa k t, sign s * holeEdge k (arcAbscissa k t), 0] := by
  obtain ⟨hr, -, h2⟩ := incl_edgePoint ⟨k, hk⟩ (x := arcAbscissa k t)
    ((abs_arcAbscissa t).le.trans (by norm_num)) s
  rw [arcBand_half hk]
  refine PiLp.ext fun i => ?_
  fin_cases i
  · simp [incl_lift true hr]
  · simp [incl_lift true hr]
  · simpa using h2

end Canon.StandardSurface

end
