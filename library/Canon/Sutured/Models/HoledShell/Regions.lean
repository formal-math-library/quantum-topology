/-
Regions between two graph circles in the punctured plane, with or without a disc.
-/
import Canon.Lemmas.Manifold3.PointedHeegaardDiagram
import Canon.Sutured.Models.ShellCircles
import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.LinearAlgebra.Complex.FiniteDimensional

/-!
# Regions between graph circles

In the coordinates `u = log |w|` and `x = Re w / |w|` a wedge is the set of the points on given
sides of the circles `u = a x + b` and `u = a' x + b'`.  Wedges are connected, also after an
open disc around which they are connected is removed, and at the crossing of a round circle with
a graph circle there is a crossing chart, whose four corners lie in the four wedges.

## Main results

* `Sutured.HoledShell.isPreconnected_wedge`, `isPreconnected_sdiff_ball`.
* `Sutured.HoledShell.exists_crossingChart`.

The last section names the holed plane, which parametrises the equator of the holed shell, and
neighbourhoods of its three ends.
-/

open scoped Topology
open Set Complex

noncomputable section

namespace Sutured.HoledShell

open Shell (logRadius cosArg)

/-- How far above the circle `u = a x + b` the point `w` is. -/
def offset (a b : ℝ) (w : ℂ) : ℝ := logRadius w - (a * cosArg w + b)

/-- The points on the side `σ` of the circle of `p` and on the side `τ` of that of `q`. -/
def wedge (p q : ℝ × ℝ) (σ τ : ℝ) : Set ℂ :=
  {w | w ≠ 0 ∧ 0 < σ * offset p.1 p.2 w ∧ 0 < τ * offset q.1 q.2 w}

theorem offset_exp (a b : ℝ) (ζ : ℂ) :
    offset a b (Complex.exp ζ) = ζ.re - (a * Real.cos ζ.im + b) := by
  simp [offset, logRadius, cosArg, Complex.norm_exp, Complex.exp_re]

theorem offset_log (a b : ℝ) {w : ℂ} (hw : w ≠ 0) :
    offset a b w = (Complex.log w).re - (a * Real.cos (Complex.log w).im + b) := by
  rw [← offset_exp, Complex.exp_log hw]

theorem continuousOn_offset (a b : ℝ) : ContinuousOn (offset a b) Shell.puncturedPlane :=
  Shell.continuousOn_logRadius.sub
    ((continuousOn_const.mul Shell.continuousOn_cosArg).add continuousOn_const)

/-- A wedge on the same side of both circles is connected. -/
theorem isPreconnected_wedge_same (p q : ℝ × ℝ) {σ : ℝ} (hσ : σ ^ 2 = 1) :
    IsPreconnected (wedge p q σ σ) := by
  set f := fun θ : ℝ => max (σ * (p.1 * Real.cos θ + p.2)) (σ * (q.1 * Real.cos θ + q.2))
  have h : wedge p q σ σ = (fun v : ℝ × ℝ => Complex.exp ⟨σ * (f v.1 + v.2), v.1⟩) ''
      (univ ×ˢ Ioi 0) := by
    ext w
    constructor
    · rintro ⟨hw, h1, h2⟩
      rw [offset_log _ _ hw] at h1 h2
      have hf : f (Complex.log w).im < σ * (Complex.log w).re :=
        max_lt (by linarith) (by linarith)
      refine ⟨((Complex.log w).im, σ * (Complex.log w).re - f (Complex.log w).im),
        ⟨mem_univ _, sub_pos.2 hf⟩, ?_⟩
      simp only [add_sub_cancel, ← mul_assoc, ← sq, hσ, one_mul]
      exact Complex.exp_log hw
    · rintro ⟨⟨θ, s⟩, ⟨-, hs⟩, rfl⟩
      refine ⟨Complex.exp_ne_zero _, ?_, ?_⟩ <;> rw [offset_exp] <;>
        simp only [mul_sub, ← mul_assoc, ← sq, hσ, one_mul] <;>
        linarith [mem_Ioi.1 hs, le_max_left (σ * (p.1 * Real.cos θ + p.2))
          (σ * (q.1 * Real.cos θ + q.2)), le_max_right (σ * (p.1 * Real.cos θ + p.2))
          (σ * (q.1 * Real.cos θ + q.2))]
  rw [h]
  refine (isPreconnected_univ.prod isPreconnected_Ioi).image _ (Continuous.continuousOn ?_)
  exact Complex.continuous_exp.comp (Complex.equivRealProdCLM.symm.continuous.comp
    ((continuous_const.mul ((by fun_prop : Continuous fun v : ℝ × ℝ => f v.1).add continuous_snd)
      ).prodMk continuous_fst))

theorem offset_neg (a b : ℝ) (w : ℂ) : offset a b (-w) = offset (-a) b w := by
  simp [offset, logRadius, cosArg, neg_div]

/-- A wedge between a round circle and a graph circle crossing it is connected. -/
theorem isPreconnected_wedge_opposite {a b σ : ℝ} (hσ : σ ^ 2 = 1) (hab : |b| < |a|) :
    IsPreconnected (wedge (0, b) (a, 0) σ (-σ)) := by
  wlog hk : 0 < σ * a generalizing a
  · have ha : a ≠ 0 := fun h => by
      rw [h, abs_zero] at hab
      linarith [abs_nonneg b]
    have hσ0 : σ ≠ 0 := fun h => by rw [h] at hσ; norm_num at hσ
    have h' : 0 < σ * -a := by
      rcases lt_trichotomy (σ * a) 0 with h | h | h
      · linarith
      · exact absurd h (mul_ne_zero hσ0 ha)
      · exact absurd h hk
    have e : wedge (0, b) (a, 0) σ (-σ) =
        (fun w : ℂ => -w) '' wedge (0, b) (-a, 0) σ (-σ) := by
      ext w
      simp [wedge, offset_neg]
    rw [e]
    exact (this (by rwa [abs_neg]) h').image _ continuous_neg.continuousOn
  set r := σ * b / (σ * a) with hr
  have hσ0 : σ ≠ 0 := fun h => by rw [h, zero_mul] at hk; exact lt_irrefl _ hk
  have hr1 : |r| < 1 := by
    rw [hr, mul_div_mul_left _ _ hσ0, abs_div, div_lt_one (lt_of_le_of_lt (abs_nonneg _) hab)]
    exact hab
  set α := Real.arccos r
  have hα : Real.cos α = r := Real.cos_arccos (abs_lt.1 hr1).1.le (abs_lt.1 hr1).2.le
  have hαπ : α ≤ Real.pi := Real.arccos_le_pi r
  have h : wedge (0, b) (a, 0) σ (-σ) =
      (fun v : ℝ × ℝ => Complex.exp ⟨b + v.2 * (a * Real.cos v.1 - b), v.1⟩) ''
        (Ioo (-α) α ×ˢ Ioo 0 1) := by
    ext w
    constructor
    · rintro ⟨hw, h1, h2⟩
      rw [offset_log _ _ hw] at h1 h2
      simp only [zero_mul, zero_add, add_zero] at h1 h2
      set L := Complex.log w
      set gap := σ * (a * Real.cos L.im - b) with hg
      have hgap : 0 < gap := by rw [hg]; linarith
      have hcos : r < Real.cos L.im := by
        rw [hr, div_lt_iff₀ hk]
        linarith
      have hθ : |L.im| < α := by
        refine lt_of_not_ge fun hge => not_lt.2 ?_ hcos
        have hπ : |L.im| ≤ Real.pi := by
          rw [Complex.log_im]
          exact Complex.abs_arg_le_pi w
        rw [← hα, ← Real.cos_abs L.im]
        exact Real.cos_le_cos_of_nonneg_of_le_pi (Real.arccos_nonneg r) hπ hge
      refine ⟨(L.im, σ * (L.re - b) / gap),
        ⟨abs_lt.1 hθ, div_pos (by linarith) hgap, (div_lt_one hgap).2 (by linarith)⟩, ?_⟩
      have hne : a * Real.cos L.im - b ≠ 0 := fun h => by
        rw [hg, h, mul_zero] at hgap
        exact lt_irrefl _ hgap
      show Complex.exp ⟨b + σ * (L.re - b) / gap * (a * Real.cos L.im - b), L.im⟩ = w
      rw [hg, mul_div_mul_left _ _ hσ0, div_mul_cancel₀ _ hne, add_sub_cancel]
      exact Complex.exp_log hw
    · rintro ⟨⟨θ, s⟩, ⟨hθ, hs0, hs1⟩, rfl⟩
      have hgap : 0 < σ * (a * Real.cos θ - b) := by
        have hc : r < Real.cos θ := by
          rw [← hα, ← Real.cos_abs θ]
          exact Real.cos_lt_cos_of_nonneg_of_le_pi (abs_nonneg θ) hαπ (abs_lt.2 hθ)
        rw [hr, div_lt_iff₀ hk] at hc
        linarith
      refine ⟨Complex.exp_ne_zero _, ?_, ?_⟩ <;> rw [offset_exp] <;>
        simp only [zero_mul, zero_add, add_zero]
      · have := mul_pos hs0 hgap
        linarith
      · have := mul_pos (sub_pos.2 hs1) hgap
        linarith
  rw [h]
  refine (isPreconnected_Ioo.prod isPreconnected_Ioo).image _ (Continuous.continuousOn ?_)
  exact Complex.continuous_exp.comp (Complex.equivRealProdCLM.symm.continuous.comp
    ((by fun_prop : Continuous fun v : ℝ × ℝ => b + v.2 * (a * Real.cos v.1 - b)).prodMk
      continuous_fst))

theorem isPreconnected_sphere_complex (c : ℂ) {ρ : ℝ} (hρ : 0 ≤ ρ) :
    IsPreconnected (Metric.sphere c ρ) :=
  (isConnected_sphere (by rw [Complex.rank_real_complex]; norm_num) c hρ).isPreconnected

/-- A connected set containing a closed disc stays connected without the open disc. -/
theorem isPreconnected_sdiff_ball {R : Set ℂ} (hR : IsPreconnected R) {c : ℂ} {ρ : ℝ}
    (hρ : 0 < ρ) (hK : Metric.closedBall c ρ ⊆ R) : IsPreconnected (R \ Metric.ball c ρ) := by
  have hS : Metric.sphere c ρ ⊆ R \ Metric.ball c ρ := fun w hw =>
    ⟨hK (Metric.sphere_subset_closedBall hw),
      fun h => (Metric.mem_ball.1 h).ne (Metric.mem_sphere.1 hw)⟩
  have key : ∀ u v : Set ℂ, IsClosed u → IsClosed v → R \ Metric.ball c ρ ⊆ u ∪ v →
      (R \ Metric.ball c ρ) ∩ (u ∩ v) = ∅ → Metric.sphere c ρ ⊆ u →
      R \ Metric.ball c ρ ⊆ u ∨ R \ Metric.ball c ρ ⊆ v := by
    intro u v hu hv hcov hdisj hsu
    have hclosed : Metric.closedBall c ρ ⊆ Metric.ball c ρ ∪ Metric.sphere c ρ :=
      (Metric.ball_union_sphere).symm.subset
    rcases isPreconnected_iff_subset_of_disjoint_closed.1 hR
      ((u ∩ (Metric.ball c ρ)ᶜ) ∪ Metric.closedBall c ρ) (v ∩ (Metric.ball c ρ)ᶜ)
      ((hu.inter Metric.isOpen_ball.isClosed_compl).union Metric.isClosed_closedBall)
      (hv.inter Metric.isOpen_ball.isClosed_compl) (fun w hw => by
        by_cases hb : w ∈ Metric.ball c ρ
        · exact Or.inl (Or.inr (Metric.ball_subset_closedBall hb))
        · exact (hcov ⟨hw, hb⟩).imp (fun h => Or.inl ⟨h, hb⟩) fun h => ⟨h, hb⟩)
      (eq_empty_iff_forall_notMem.2 fun w ⟨hw, hwu, hwv, hb⟩ =>
        eq_empty_iff_forall_notMem.1 hdisj w ⟨⟨hw, hb⟩,
          hwu.elim (fun h => h.1) (fun h => hsu ((hclosed h).resolve_left hb)), hwv⟩) with h | h
    · exact Or.inl fun w hw =>
        (h hw.1).elim (fun h' => h'.1) fun h' => hsu ((hclosed h').resolve_left hw.2)
    · exact Or.inr fun w hw => (h hw.1).1
  refine isPreconnected_iff_subset_of_disjoint_closed.2 fun u v hu hv hcov hdisj => ?_
  rcases isPreconnected_iff_subset_of_disjoint_closed.1 (isPreconnected_sphere_complex c hρ.le) u v
    hu hv (hS.trans hcov)
    (subset_empty_iff.1 (fun w hw => hdisj.subset ⟨hS hw.1, hw.2⟩)) with h | h
  · exact key u v hu hv hcov hdisj h
  · exact (key v u hv hu (union_comm u v ▸ hcov) (inter_comm u v ▸ hdisj) h).symm

theorem wedge_subset_punctured {p q : ℝ × ℝ} {σ τ : ℝ} :
    wedge p q σ τ ⊆ Shell.puncturedPlane := fun _ h => h.1

/-- A connected set off both circles lies in any wedge that it meets. -/
theorem subset_wedge_of_mem {p q : ℝ × ℝ} {σ τ : ℝ} {Z : Set ℂ} (hZ : IsPreconnected Z)
    (h0 : ∀ w ∈ Z, w ≠ 0 ∧ offset p.1 p.2 w ≠ 0 ∧ offset q.1 q.2 w ≠ 0) {z : ℂ} (hz : z ∈ Z)
    (hzw : z ∈ wedge p q σ τ) : Z ⊆ wedge p q σ τ := by
  have key : ∀ (c : ℝ) (r : ℝ × ℝ), 0 < c * offset r.1 r.2 z →
      (∀ w ∈ Z, offset r.1 r.2 w ≠ 0) → ∀ w ∈ Z, 0 < c * offset r.1 r.2 w := by
    intro c r hc hr w hw
    by_contra hn
    obtain ⟨v, hv, hv0⟩ := hZ.intermediate_value hw hz
      (continuousOn_const.mul ((continuousOn_offset r.1 r.2).mono fun v hv => (h0 v hv).1))
      ⟨not_lt.1 hn, hc.le⟩
    have hc0 : c ≠ 0 := fun h => by rw [h, zero_mul] at hc; exact lt_irrefl _ hc
    exact hr v hv ((mul_eq_zero.1 hv0).resolve_left hc0)
  exact fun w hw => ⟨(h0 w hw).1, key σ p hzw.2.1 (fun v hv => (h0 v hv).2.1) w hw,
    key τ q hzw.2.2 (fun v hv => (h0 v hv).2.2) w hw⟩

/-- A connected wedge stays connected without an open disc whose closure misses the circles. -/
theorem isPreconnected_wedge_sdiff {p q : ℝ × ℝ} {σ τ : ℝ}
    (hW : IsPreconnected (wedge p q σ τ)) {c : ℂ} {ρ : ℝ} (hρ : 0 < ρ)
    (h0 : ∀ w ∈ Metric.closedBall c ρ, w ≠ 0 ∧ offset p.1 p.2 w ≠ 0 ∧ offset q.1 q.2 w ≠ 0) :
    IsPreconnected (wedge p q σ τ \ Metric.ball c ρ) := by
  by_cases h : ∃ z ∈ Metric.closedBall c ρ, z ∈ wedge p q σ τ
  · obtain ⟨z, hz, hzw⟩ := h
    exact isPreconnected_sdiff_ball hW hρ
      (subset_wedge_of_mem (convex_closedBall c ρ).isPreconnected h0 hz hzw)
  · rw [show wedge p q σ τ \ Metric.ball c ρ = wedge p q σ τ from
      sdiff_eq_left.2 (disjoint_right.2 fun w hw hwW =>
        h ⟨w, Metric.ball_subset_closedBall hw, hwW⟩)]
    exact hW

/-! ### The crossing chart -/

/-- The coordinates near the crossing of the circles `u = b` and `u = a x`. -/
def pairCoord (a b : ℝ) (w : ℂ) : ℂ := ⟨20 * offset a 0 w, 20 * offset 0 b w⟩

/-- The point above the real axis with given coordinates. -/
def pairInv (a b : ℝ) (z : ℂ) : ℂ :=
  (Real.exp (b + z.im / 20) : ℂ) *
    ⟨(b + z.im / 20 - z.re / 20) / a,
      Real.sqrt (1 - ((b + z.im / 20 - z.re / 20) / a) ^ 2)⟩

variable {a b : ℝ}

theorem pairInv_spec (hb : |b| + 1 / 10 < |a|) {z : ℂ} (hz : ‖z‖ < 1) :
    0 < (pairInv a b z).im ∧ pairCoord a b (pairInv a b z) = z ∧
      |logRadius (pairInv a b z) - b| ≤ 1 / 20 := by
  set x := (b + z.im / 20 - z.re / 20) / a with hx
  have h1 := (Complex.abs_re_le_norm z).trans_lt hz
  have h2 := (Complex.abs_im_le_norm z).trans_lt hz
  have ha : 0 < |a| := by linarith [abs_nonneg b]
  have hx1 : |x| < 1 := by
    rw [hx, abs_div, div_lt_one ha, abs_lt]
    constructor <;>
      linarith [(abs_lt.1 h1).1, (abs_lt.1 h1).2, (abs_lt.1 h2).1, (abs_lt.1 h2).2, le_abs_self b,
        neg_le_abs b]
  have hy : 0 < Real.sqrt (1 - x ^ 2) :=
    Real.sqrt_pos.2 (sub_pos.2 ((sq_lt_one_iff_abs_lt_one _).2 hx1))
  have hn : ‖pairInv a b z‖ = Real.exp (b + z.im / 20) := by
    rw [pairInv, norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le,
      Complex.norm_eq_sqrt_sq_add_sq]
    show _ * Real.sqrt (x ^ 2 + Real.sqrt (1 - x ^ 2) ^ 2) = _
    rw [Real.sq_sqrt (sub_nonneg.2 ((sq_lt_one_iff_abs_lt_one _).2 hx1).le), add_sub_cancel,
      Real.sqrt_one, mul_one]
  have hl : logRadius (pairInv a b z) = b + z.im / 20 := by rw [logRadius, hn, Real.log_exp]
  have hc : cosArg (pairInv a b z) = x := by
    rw [cosArg, hn, pairInv, Complex.re_ofReal_mul,
      mul_div_cancel_left₀ _ (Real.exp_pos _).ne']
  refine ⟨?_, ?_, ?_⟩
  · rw [pairInv, Complex.im_ofReal_mul]
    exact mul_pos (Real.exp_pos _) hy
  · have ha' : a ≠ 0 := abs_pos.1 ha
    have hax : a * x = b + z.im / 20 - z.re / 20 := by
      rw [hx]
      field_simp
    apply Complex.ext
    · show 20 * offset a 0 _ = _
      rw [offset, hl, hc, hax]
      ring
    · show 20 * offset 0 b _ = _
      rw [offset, hl, zero_mul]
      ring
  · rw [hl, add_sub_cancel_left, abs_div, abs_of_pos (show (0 : ℝ) < 20 by norm_num)]
    linarith

theorem pairInv_pairCoord (ha : a ≠ 0) {w : ℂ} (him : 0 < w.im) :
    pairInv a b (pairCoord a b w) = w := by
  have hw : w ≠ 0 := fun h => by simp [h] at him
  have hn : 0 < ‖w‖ := norm_pos_iff.2 hw
  have e1 : b + (pairCoord a b w).im / 20 = logRadius w := by
    simp [pairCoord, offset]
  have e2 : (b + (pairCoord a b w).im / 20 - (pairCoord a b w).re / 20) / a = cosArg w := by
    rw [div_eq_iff ha, e1]
    simp [pairCoord, offset]; ring
  have hs : Real.sqrt (1 - cosArg w ^ 2) = w.im / ‖w‖ := by
    rw [show 1 - cosArg w ^ 2 = (w.im / ‖w‖) ^ 2 by
      rw [cosArg, div_pow, div_pow, eq_comm, eq_sub_iff_add_eq, ← add_div,
        div_eq_one_iff_eq (pow_pos hn 2).ne', ← Complex.sq_norm_sub_sq_re]
      ring, Real.sqrt_sq (div_pos him hn).le]
  rw [pairInv, e2, e1, hs, logRadius, Real.exp_log hn]
  apply Complex.ext
  · simp [cosArg]; field_simp
  · simp; field_simp

theorem continuousOn_pairCoord (a b : ℝ) :
    ContinuousOn (pairCoord a b) Shell.puncturedPlane := by
  refine ((Complex.equivRealProdCLM.symm.continuous.comp_continuousOn
    (((continuousOn_const (c := (20 : ℝ))).mul (continuousOn_offset a 0)).prodMk
      ((continuousOn_const (c := (20 : ℝ))).mul (continuousOn_offset 0 b)))).congr fun w _ => ?_)
  apply Complex.ext <;> simp [pairCoord]

theorem continuous_pairInv (a b : ℝ) : Continuous (pairInv a b) := by
  refine (Complex.continuous_ofReal.comp ((continuous_const (y := b)).add
    (Complex.continuous_im.div_const 20)).rexp).mul ?_
  refine (Complex.equivRealProdCLM.symm.continuous.comp
    ((((continuous_const (y := b)).add (Complex.continuous_im.div_const 20)).sub
      (Complex.continuous_re.div_const 20)).div_const a |>.prodMk
      (((continuous_const (y := (1 : ℝ))).sub
        (((((continuous_const (y := b)).add (Complex.continuous_im.div_const 20)).sub
          (Complex.continuous_re.div_const 20)).div_const a).pow 2)).sqrt))).congr fun z => ?_
  apply Complex.ext <;> simp

/-- At a crossing of `u = b` and `u = a x`, seen through `e`, there is a crossing chart whose
four corners contain points of the four wedges. -/
theorem exists_crossingChart (hb : |b| + 1 / 10 < |a|) (e : ℂ ≃ₜ ℂ) {S A B : Set ℂ}
    (h : ∀ w : ℂ, w ≠ 0 → |logRadius w - b| ≤ 1 / 20 →
      e w ∈ S ∧ (e w ∈ A ↔ offset 0 b w = 0) ∧ (e w ∈ B ↔ offset a 0 w = 0)) :
    ∃ p ∈ A ∩ B, ∃ c, Manifold3.IsCrossingChart S A B p c ∧ ∃ q : ZMod 4 → ℂ,
      (∀ j, e (q j) ∈ HeegaardFloer.cornerSet c j ∧ |logRadius (q j) - b| ≤ 1 / 20) ∧
        q 0 ∈ wedge (0, b) (a, 0) 1 1 ∧ q 1 ∈ wedge (0, b) (a, 0) 1 (-1) ∧
        q 2 ∈ wedge (0, b) (a, 0) (-1) (-1) ∧ q 3 ∈ wedge (0, b) (a, 0) (-1) 1 := by
  have ha : a ≠ 0 := abs_pos.1 (by linarith [abs_nonneg b])
  have hS : ∀ z : ℂ, ‖z‖ < 1 → e (pairInv a b z) ∈ S ∧
      (e (pairInv a b z) ∈ A ↔ z.im = 0) ∧ (e (pairInv a b z) ∈ B ↔ z.re = 0) := by
    intro z hz
    obtain ⟨h1, h2, h3⟩ := pairInv_spec hb hz
    obtain ⟨i1, i2, i3⟩ := h _ (fun h => by simp [h] at h1) h3
    have er := congrArg Complex.re h2
    have ei := congrArg Complex.im h2
    simp only [pairCoord] at er ei
    refine ⟨i1, i2.trans ?_, i3.trans ?_⟩
    · constructor <;> intro h <;> linarith
    · constructor <;> intro h <;> linarith
  have hpre : ∀ z : ℂ, ‖z‖ < 1 → 0 < (e.symm (e (pairInv a b z))).im := fun z hz => by
    rw [e.symm_apply_apply]
    exact (pairInv_spec hb hz).1
  let c : OpenPartialHomeomorph S ℂ :=
    { toFun := fun w => pairCoord a b (e.symm w)
      invFun := fun z => if hz : ‖z‖ < 1 then ⟨e (pairInv a b z), (hS z hz).1⟩
        else ⟨e (pairInv a b 0), (hS 0 (by simp)).1⟩
      source := {w | 0 < (e.symm w).im ∧ ‖pairCoord a b (e.symm w)‖ < 1}
      target := Metric.ball 0 1
      map_source' := fun w hw => mem_ball_zero_iff.2 hw.2
      map_target' := fun z hz => by
        have hz' := mem_ball_zero_iff.1 hz
        rw [dif_pos hz']
        exact ⟨hpre z hz', by rw [e.symm_apply_apply, (pairInv_spec hb hz').2.1]; exact hz'⟩
      left_inv' := fun w hw => by
        rw [dif_pos hw.2]
        exact Subtype.ext (by
          show e (pairInv a b _) = (w : ℂ)
          rw [pairInv_pairCoord ha hw.1, e.apply_symm_apply])
      right_inv' := fun z hz => by
        have hz' := mem_ball_zero_iff.1 hz
        rw [dif_pos hz']
        show pairCoord a b (e.symm (e (pairInv a b z))) = z
        rw [e.symm_apply_apply, (pairInv_spec hb hz').2.1]
      open_source := by
        have h1 : IsOpen {w : ℂ | 0 < w.im} := isOpen_lt continuous_const Complex.continuous_im
        exact (((continuousOn_pairCoord a b).mono fun w (hw : 0 < w.im) => fun h => by
          simp [h] at hw).norm.isOpen_inter_preimage h1 isOpen_Iio).preimage
            (e.symm.continuous.comp continuous_subtype_val)
      open_target := Metric.isOpen_ball
      continuousOn_toFun := fun w hw =>
        (((continuousOn_pairCoord a b).continuousAt
          (isOpen_ne.mem_nhds (show e.symm w ≠ 0 from fun h => by
            have := hw.1
            rw [h] at this
            exact lt_irrefl _ this))).comp
          (f := fun x : S => e.symm x)
          (e.symm.continuous.comp continuous_subtype_val).continuousAt).continuousWithinAt
      continuousOn_invFun := by
        refine Topology.IsInducing.subtypeVal.continuousOn_iff.2 ?_
        refine (e.continuous.comp (continuous_pairInv a b)).continuousOn.congr fun z hz => ?_
        simp [mem_ball_zero_iff.1 hz] }
  have hv : ∀ z : ℂ, ‖z‖ < 1 → ((c.symm z : S) : ℂ) = e (pairInv a b z) := fun z hz => by
    show ((if hz : ‖z‖ < 1 then (⟨e (pairInv a b z), (hS z hz).1⟩ : S)
      else ⟨e (pairInv a b 0), (hS 0 (by simp)).1⟩ : S) : ℂ) = _
    rw [dif_pos hz]
  refine ⟨e (pairInv a b 0), ⟨((hS 0 (by simp)).2.1).2 rfl, ((hS 0 (by simp)).2.2).2 rfl⟩, c,
    ⟨rfl, hv 0 (by simp), fun z hz => ?_⟩,
    fun j => pairInv a b ((⟨1 / 4, 1 / 4⟩ : ℂ) * I ^ j.val), fun j => ?_, ?_⟩
  · rw [hv z (mem_ball_zero_iff.1 hz)]
    exact (hS z (mem_ball_zero_iff.1 hz)).2
  · have hnorm : ‖(⟨1 / 4, 1 / 4⟩ : ℂ) * I ^ j.val‖ < 1 := by
      rw [norm_mul, norm_pow, Complex.norm_I, one_pow, mul_one, Complex.norm_eq_sqrt_sq_add_sq,
        Real.sqrt_lt' one_pos]
      norm_num
    refine ⟨⟨_, ⟨hnorm, ?_, ?_⟩, hv _ hnorm⟩, (pairInv_spec hb hnorm).2.2⟩
    all_goals
      rw [mul_assoc, ← mul_pow, mul_neg, Complex.I_mul_I, neg_neg, one_pow, mul_one]
      norm_num
  · have hmem : ∀ (j : ℕ) (σ τ : ℝ),
        0 < σ * ((⟨1 / 4, 1 / 4⟩ : ℂ) * I ^ j).im → 0 < τ * ((⟨1 / 4, 1 / 4⟩ : ℂ) * I ^ j).re →
        pairInv a b ((⟨1 / 4, 1 / 4⟩ : ℂ) * I ^ j) ∈ wedge (0, b) (a, 0) σ τ := by
      intro j σ τ hσ hτ
      set z := (⟨1 / 4, 1 / 4⟩ : ℂ) * I ^ j
      have hz : ‖z‖ < 1 := by
        rw [norm_mul, norm_pow, Complex.norm_I, one_pow, mul_one, Complex.norm_eq_sqrt_sq_add_sq,
          Real.sqrt_lt' one_pos]
        norm_num
      obtain ⟨h1, h2, -⟩ := pairInv_spec hb hz
      have er := congrArg Complex.re h2
      have ei := congrArg Complex.im h2
      simp only [pairCoord] at er ei
      refine ⟨fun h => by simp [h] at h1, ?_, ?_⟩
      · rw [← ei] at hσ; linarith
      · rw [← er] at hτ; linarith
    exact ⟨hmem 0 1 1 (by simp) (by simp), hmem 1 1 (-1) (by simp) (by simp),
      hmem 2 (-1) (-1) (by simp) (by simp),
      hmem 3 (-1) 1 (by simp [pow_succ]) (by simp [pow_succ])⟩

/-! ### The holed plane -/

/-- The plane without the origin and without the closed disc of radius `1/8` about `1`. -/
def holedPlane : Set ℂ := {w | w ≠ 0 ∧ 1 / 8 < ‖w - 1‖}

/-- Neighbourhoods of the three ends of the holed plane. -/
def endZone : Set ℂ := {w | ‖w‖ < 1 / 8 ∨ 8 < ‖w‖ ∨ ‖w - 1‖ < 1 / 6}

theorem isOpen_holedPlane : IsOpen holedPlane :=
  isOpen_ne.inter (isOpen_lt continuous_const (continuous_id.sub continuous_const).norm)

end Sutured.HoledShell
