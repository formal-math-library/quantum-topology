import Mathlib.Analysis.Normed.Module.Basic
import Mathlib.AlgebraicTopology.FundamentalGroupoid.Basic
import Mathlib.Algebra.Field.Periodic
import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Analysis.Normed.Operator.Basic
import Mathlib.Tactic.Module
import Mathlib.Topology.ContinuousMap.Algebra
import Mathlib.Topology.UniformSpace.HeineCantor

/-!
# The half turn of a simple periodic curve

Let a curve in a normed space be periodic up to the translation by `k`, and be joined, injectively,
to a curve below it in a height `ψ`. In the space of loops of nonzero vectors the half turn from
minus its radial vector through a vector across the curve to the radial vector is homotopic to the
half turn through `k`: this is Hopf's secant argument. So the curve turns as often as a straight
line, whatever its class.

## Main results

* `Canon.LoopOffZero.homotopic_of_segments`, `Canon.LoopOffZero.homotopic_cone`;
* `Canon.LoopOffZero.halfTurn_homotopic_of_secants`.
-/

noncomputable section

open Set Topology
open scoped unitInterval

namespace Canon

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

variable (V) in
/-- The loops of nonzero vectors, as periodic functions on the line. -/
abbrev LoopOffZero : Type _ := {f : C(ℝ, V) // ∀ t, f (t + 1) = f t ∧ f t ≠ 0}

namespace LoopOffZero

variable {x y z e : LoopOffZero V}

omit [NormedSpace ℝ V] in
theorem apply_ne_zero (x : LoopOffZero V) (t : ℝ) : x.1 t ≠ 0 := (x.2 t).2

omit [NormedSpace ℝ V] in
/-- Evaluation of a path of loops is continuous in both variables. -/
theorem continuous_path_apply {α : Type*} [TopologicalSpace α] (γ : Path x y) {f : α → I}
    {g : α → ℝ} (hf : Continuous f) (hg : Continuous g) :
    Continuous fun p => (γ (f p)).1 (g p) :=
  (continuous_subtype_val.comp (γ.continuous.comp hf)).eval hg

/-- A continuous family of loops gives a path. -/
def path (P : ℝ → ℝ → V) (hc : Continuous ↿P) (hp : ∀ a t, P a (t + 1) = P a t)
    (h0 : ∀ a ∈ Icc (0 : ℝ) 1, ∀ t, P a t ≠ 0) (hx : ∀ t, P 0 t = x.1 t)
    (hy : ∀ t, P 1 t = y.1 t) : Path x y where
  toFun a := ⟨⟨P a, hc.comp (by fun_prop : Continuous fun t : ℝ => ((a : ℝ), t))⟩,
    fun t => ⟨hp a t, h0 a a.2 t⟩⟩
  continuous_toFun := Continuous.subtype_mk (ContinuousMap.curry ⟨fun p : I × ℝ => P p.1 p.2,
    hc.comp (by fun_prop : Continuous fun p : I × ℝ => ((p.1 : ℝ), p.2))⟩).continuous _
  source' := Subtype.ext (ContinuousMap.ext hx)
  target' := Subtype.ext (ContinuousMap.ext hy)

omit [NormedSpace ℝ V] in
@[simp] theorem path_apply (P : ℝ → ℝ → V) (hc hp h0) (hx : ∀ t, P 0 t = x.1 t)
    (hy : ∀ t, P 1 t = y.1 t) (a : I) (t : ℝ) :
    (path P hc hp h0 hx hy a).1 t = P a t := rfl

omit [NormedSpace ℝ V] in
/-- Paths are homotopic if a family without zeros joins them. -/
theorem homotopic_of_family (γ γ' : Path x y) (H : ℝ → ℝ → ℝ → V)
    (hc : Continuous fun p : ℝ × ℝ × ℝ => H p.1 p.2.1 p.2.2)
    (hp : ∀ u a t, H u a (t + 1) = H u a t)
    (h0 : ∀ u ∈ Icc (0 : ℝ) 1, ∀ a ∈ Icc (0 : ℝ) 1, ∀ t, H u a t ≠ 0)
    (hγ : ∀ (a : I) t, H 0 a t = (γ a).1 t) (hγ' : ∀ (a : I) t, H 1 a t = (γ' a).1 t)
    (hx : ∀ u t, H u 0 t = x.1 t) (hy : ∀ u t, H u 1 t = y.1 t) : γ.Homotopic γ' := by
  refine ⟨{
    toFun := fun p => ⟨⟨H p.1 p.2, hc.comp (by fun_prop :
      Continuous fun t : ℝ => ((p.1 : ℝ), (p.2 : ℝ), t))⟩,
        fun t => ⟨hp _ _ t, h0 _ p.1.2 _ p.2.2 t⟩⟩
    continuous_toFun := Continuous.subtype_mk (ContinuousMap.curry
      ⟨fun q : (I × I) × ℝ => H q.1.1 q.1.2 q.2, hc.comp (by fun_prop : Continuous
        fun q : (I × I) × ℝ => ((q.1.1 : ℝ), (q.1.2 : ℝ), q.2))⟩).continuous _
    map_zero_left := fun a => Subtype.ext (ContinuousMap.ext (hγ a))
    map_one_left := fun a => Subtype.ext (ContinuousMap.ext (hγ' a))
    prop' := fun u a ha => ?_ }⟩
  rcases ha with rfl | rfl
  · exact Subtype.ext (ContinuousMap.ext fun t => (hx u t).trans (by simp))
  · exact Subtype.ext (ContinuousMap.ext fun t => (hy u t).trans (by simp))

/-- Paths whose values are never opposite are homotopic. -/
theorem homotopic_of_segments (γ γ' : Path x y)
    (h : ∀ (a : I) t, ∀ s ∈ Icc (0 : ℝ) 1, (1 - s) • (γ a).1 t + s • (γ' a).1 t ≠ 0) :
    γ.Homotopic γ' := by
  refine homotopic_of_family γ γ' (fun u a t => (1 - u) • (γ (projIcc 0 1 zero_le_one a)).1 t +
    u • (γ' (projIcc 0 1 zero_le_one a)).1 t) ?_ (fun u a t => ?_) (fun u hu a ha t => h _ t u hu)
    (fun a t => by simp [projIcc_val]) (fun a t => by simp [projIcc_val]) (fun u t => ?_)
    fun u t => ?_
  · exact ((continuous_const.sub continuous_fst).smul
      (continuous_path_apply γ (continuous_projIcc.comp (by fun_prop)) (by fun_prop))).add
      (continuous_fst.smul
        (continuous_path_apply γ' (continuous_projIcc.comp (by fun_prop)) (by fun_prop)))
  · simp only [((γ _).2 t).1, ((γ' _).2 t).1]
  · simp [← add_smul]
  · simp [← add_smul]

/-- The straight path. -/
def segmentPath (x y : LoopOffZero V)
    (h : ∀ t, ∀ s ∈ Icc (0 : ℝ) 1, (1 - s) • x.1 t + s • y.1 t ≠ 0) : Path x y :=
  path (fun a t => (1 - a) • x.1 t + a • y.1 t) (by fun_prop)
    (fun a t => by simp only [(x.2 t).1, (y.2 t).1]) (fun a ha t => h t a ha) (fun t => by simp)
    fun t => by simp

@[simp] theorem segmentPath_apply (h) (a : I) (t : ℝ) :
    (segmentPath x y h a).1 t = (1 - (a : ℝ)) • x.1 t + (a : ℝ) • y.1 t := rfl

/-- A path from whose values a loop is never opposite is the straight path through that loop. -/
theorem homotopic_cone (γ : Path x y)
    (h : ∀ (a : I) t, ∀ s ∈ Icc (0 : ℝ) 1, (1 - s) • (γ a).1 t + s • e.1 t ≠ 0)
    (hx : ∀ t, ∀ s ∈ Icc (0 : ℝ) 1, (1 - s) • x.1 t + s • e.1 t ≠ 0)
    (hy : ∀ t, ∀ s ∈ Icc (0 : ℝ) 1, (1 - s) • e.1 t + s • y.1 t ≠ 0) :
    γ.Homotopic ((segmentPath x e hx).trans (segmentPath e y hy)) := by
  let r : ℝ → ℝ := fun a => max 0 (min 1 (3 * a - 1))
  let b : ℝ → ℝ := fun a => max 0 (min 1 (min (3 * a) (3 - 3 * a)))
  let pr : ℝ → I := projIcc 0 1 zero_le_one
  have hr : Continuous r := by fun_prop
  have hb : Continuous b := by fun_prop
  have hr0 : r 0 = 0 := by norm_num [r]
  have hr1 : r 1 = 1 := by norm_num [r]
  have hb0 : b 0 = 0 := by norm_num [b]
  have hb1 : b 1 = 0 := by norm_num [b]
  let C : ℝ → ℝ → V := fun a t => (1 - b a) • (γ (pr (r a))).1 t + b a • e.1 t
  have hC : Continuous ↿C :=
    ((continuous_const.sub (hb.comp continuous_fst)).smul (continuous_path_apply γ
      (continuous_projIcc.comp (hr.comp continuous_fst)) continuous_snd)).add
      ((hb.comp continuous_fst).smul (e.1.continuous.comp continuous_snd))
  have hbI : ∀ a, b a ∈ Icc (0 : ℝ) 1 := fun a =>
    ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩
  let δ : Path x y := path C hC (fun a t => by simp only [C, ((γ _).2 t).1, (e.2 t).1])
    (fun a _ t => h _ t _ (hbI a)) (fun t => by simp [C, pr, hr0, hb0])
    fun t => by simp [C, pr, hr1, hb1]
  refine (homotopic_of_family γ δ (fun u a t => (1 - u * b a) •
    (γ (pr ((1 - u) * a + u * r a))).1 t + (u * b a) • e.1 t) ?_ ?_ ?_ ?_ ?_ ?_ ?_).trans
    (homotopic_of_segments δ _ fun a t s hs => ?_)
  · exact ((continuous_const.sub (continuous_fst.mul (hb.comp (by fun_prop)))).smul
      (continuous_path_apply γ (continuous_projIcc.comp (by fun_prop)) (by fun_prop))).add
      ((continuous_fst.mul (hb.comp (by fun_prop))).smul (e.1.continuous.comp (by fun_prop)))
  · intro u a t; simp only [((γ _).2 t).1, (e.2 t).1]
  · intro u hu a ha t
    exact h _ t _ ⟨mul_nonneg hu.1 (hbI a).1, mul_le_one₀ hu.2 (hbI a).1 (hbI a).2⟩
  · intro a t; simp [pr, projIcc_val]
  · intro a t; simp [δ, C]
  · intro u t; simp [pr, hr0, hb0]
  · intro u t; simp [pr, hr1, hb1]
  -- both are on the segments at the two ends
  · have ha := a.2
    rw [path_apply]
    rw [Path.trans_apply]
    split_ifs with hh
    · rw [segmentPath_apply]
      simp only [C]
      rcases le_total (a : ℝ) (1 / 3) with h3 | h3
      · rw [show r a = 0 from max_eq_left (min_le_of_right_le (by linarith)),
          show pr 0 = 0 from projIcc_left _, γ.source]
        convert hx t ((1 - s) * b a + s * (2 * a)) ⟨?_, ?_⟩ using 1
        · module
        · exact add_nonneg (mul_nonneg (sub_nonneg.2 hs.2) (hbI a).1)
            (mul_nonneg hs.1 (by linarith [ha.1]))
        · nlinarith [(hbI a).2, hs.1, hs.2]
      · rw [show b a = 1 from le_antisymm (hbI a).2 ((le_min le_rfl (le_min (by linarith)
          (by linarith))).trans (le_max_right _ _))]
        convert hx t ((1 - s) + s * (2 * a)) ⟨?_, ?_⟩ using 1
        · module
        · nlinarith [hs.1, hs.2]
        · nlinarith [hs.1, hs.2]
    · rw [segmentPath_apply]
      simp only [C]
      push Not at hh
      rcases le_total (a : ℝ) (2 / 3) with h3 | h3
      · rw [show b a = 1 from le_antisymm (hbI a).2 ((le_min le_rfl (le_min (by linarith)
          (by linarith))).trans (le_max_right _ _))]
        convert hy t (s * (2 * a - 1)) ⟨?_, ?_⟩ using 1
        · module
        · nlinarith [hs.1, hs.2]
        · nlinarith [hs.1, hs.2]
      · rw [show r a = 1 from le_antisymm (max_le zero_le_one (min_le_left _ _))
          ((le_min le_rfl (by linarith)).trans (le_max_right _ _)),
          show pr 1 = 1 from projIcc_right _, γ.target]
        convert hy t ((1 - s) * (1 - b a) + s * (2 * a - 1)) ⟨?_, ?_⟩ using 1
        · module
        · exact add_nonneg (mul_nonneg (sub_nonneg.2 hs.2) (sub_nonneg.2 (hbI a).2))
            (mul_nonneg hs.1 (by linarith))
        · nlinarith [(hbI a).1, hs.1, hs.2, ha.2]

/-- Cancelling in the groupoid of loops. -/
theorem cancel_turn {X : Type*} [TopologicalSpace X] {x e' r' d r e k y : X}
    (a₁ : Path.Homotopic.Quotient x e') (b₁ : Path.Homotopic.Quotient e' r')
    (c₁ : Path.Homotopic.Quotient r' d) (a₂ : Path.Homotopic.Quotient y e)
    (b₂ : Path.Homotopic.Quotient e r) (c₂ : Path.Homotopic.Quotient r d)
    (p : Path.Homotopic.Quotient e' k) (q : Path.Homotopic.Quotient k e)
    (h : ((a₁.trans b₁).trans c₁).trans ((a₂.trans b₂).trans c₂).symm =
      (a₁.trans p).trans (q.trans a₂.symm)) :
    c₁.trans c₂.symm = (b₁.symm.trans p).trans (q.trans b₂) := by
  open Path.Homotopic.Quotient in
  have hcancel : ∀ {u v w : X} (p : Path.Homotopic.Quotient u v) (q : Path.Homotopic.Quotient v w),
      p.symm.trans (p.trans q) = q := fun p q => by
    rw [← trans_assoc, symm_trans, refl_trans]
  have hcancel' : ∀ {u v w : X} (p : Path.Homotopic.Quotient v u) (q : Path.Homotopic.Quotient v w),
      p.trans (p.symm.trans q) = q := fun p q => by
    rw [← trans_assoc, trans_symm, refl_trans]
  have hrev : ∀ {u v w : X} (p : Path.Homotopic.Quotient u v) (q : Path.Homotopic.Quotient v w),
      (p.trans q).symm = q.symm.trans p.symm := fun p q => by
    induction p using Path.Homotopic.Quotient.ind with | mk p =>
    induction q using Path.Homotopic.Quotient.ind with | mk q =>
    rw [← mk_trans, ← mk_symm, ← mk_symm, ← mk_symm, ← mk_trans, Path.trans_symm]
  have h' := congrArg (fun z => b₁.symm.trans (a₁.symm.trans (z.trans (a₂.trans b₂)))) h
  simpa only [hrev, trans_assoc, hcancel, hcancel', symm_trans, trans_refl] using h'

omit [NormedSpace ℝ V] in
/-- A periodic family takes the same values at the fractional part. -/
theorem apply_fract {α : Type*} {f : ℝ → α} (hf : ∀ t, f (t + 1) = f t) (t u : ℝ) :
    f (u - ⌊t⌋) = f u := by
  simpa using (show Function.Periodic f 1 from hf).sub_int_mul_eq (x := u) ⌊t⌋

/-- Reversing the straight path gives the straight path. -/
theorem segmentPath_symm (h) (h') : (segmentPath x y h).symm = segmentPath y x h' := by
  refine Path.ext (funext fun a => Subtype.ext (ContinuousMap.ext fun t => ?_))
  rw [Path.symm_apply, Function.comp_apply, segmentPath_apply, segmentPath_apply,
    unitInterval.coe_symm_eq]
  module

/-- Positive values of one functional keep a combination from vanishing. -/
theorem combination_ne_zero (L : V →L[ℝ] ℝ) {u w : V} (hu : 0 < L u) (hw : 0 < L w) {s : ℝ}
    (hs : s ∈ Icc (0 : ℝ) 1) : (1 - s) • u + s • w ≠ 0 := fun h => by
  have := congrArg L h
  rw [map_add, map_smul, map_smul, map_zero, smul_eq_mul, smul_eq_mul] at this
  nlinarith [mul_nonneg hs.1 hw.le, mul_nonneg (sub_nonneg.2 hs.2) hu.le, hs.1, hs.2]

variable (S : ℝ → ℝ → V) (φ : ℝ → V →L[ℝ] ℝ) {c B : ℝ}

/-- Near the end of the radial family its values are independent of the short secants, and away
from it they are much longer. -/
theorem exists_forall_combination_ne_zero (hS : Continuous ↿S)
    (hSp : ∀ r t, S r (t + 1) = S r t) (hS0 : ∀ r ∈ Icc (0 : ℝ) 1, ∀ t, S r t ≠ 0)
    (hφ : Continuous φ) (hφp : ∀ t, φ (t + 1) = φ t) (hφS : ∀ t, φ t (S 1 t) = 0) (hc : 0 < c) :
    ∃ ε₁ > 0, ∀ ε ∈ Ioc 0 ε₁, ∀ r ∈ Icc (0 : ℝ) 1, ∀ b ∈ Icc (0 : ℝ) 1, b ≤ r → ∀ t t' : ℝ,
      |t' - t| ≤ ε → ∀ μ ∈ Icc (0 : ℝ) 1, ∀ X : V, c ≤ φ t X → ‖X‖ ≤ B →
        (1 - b) • ((1 - μ) • S r t' + μ • S r t) + (ε * b) • X ≠ 0 := by
  obtain ⟨g, hg, hgS⟩ : ∃ g > 0, ∀ r ∈ Icc (0 : ℝ) 1, ∀ t, g ≤ ‖S r t‖ := by
    obtain ⟨p, hp, hmin⟩ := (isCompact_Icc.prod isCompact_Icc).exists_isMinOn
      (nonempty_Icc.2 (zero_le_one (α := ℝ)) |>.prod (nonempty_Icc.2 (zero_le_one (α := ℝ))))
      (hS.norm.continuousOn (s := Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1))
    refine ⟨‖S p.1 p.2‖, norm_pos_iff.2 (hS0 _ hp.1 _), fun r hr t => ?_⟩
    rw [← apply_fract (hSp r) t t]
    exact hmin (Set.mk_mem_prod hr ⟨Int.fract_nonneg t, (Int.fract_lt_one t).le⟩)
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (hφ.continuousOn (s := Icc (0 : ℝ) 1))
  have hM' : ∀ t, ‖φ t‖ ≤ max M 1 := fun t => by
    rw [← apply_fract hφp t t]
    exact (hM _ ⟨Int.fract_nonneg t, (Int.fract_lt_one t).le⟩).trans (le_max_left _ _)
  have hM0 : 0 < max M 1 := lt_max_of_lt_right one_pos
  set B' := max B 1
  have hB : 0 < B' := lt_max_of_lt_right one_pos
  set η := min (g / 2) (c * g / (4 * B' * max M 1))
  have hη : 0 < η := lt_min (by linarith) (by positivity)
  obtain ⟨δ, hδ, hδS⟩ := Metric.uniformContinuousOn_iff.1
    ((isCompact_Icc.prod isCompact_Icc).uniformContinuousOn_of_continuous
      (hS.continuousOn (s := Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 2))) η hη
  refine ⟨min (δ / 2) (min 1 (δ * g / (4 * B'))), lt_min (half_pos hδ) (lt_min one_pos
    (by positivity)), fun ε hε r hr b hb hbr t t' htt μ hμ X hφX hX h0 => ?_⟩
  obtain ⟨hε0, hε1⟩ := hε
  simp only [le_min_iff] at hε1
  have ht : t - ⌊t⌋ ∈ Icc (-1 : ℝ) 2 :=
    ⟨(neg_one_lt_zero.le).trans (Int.fract_nonneg t), (Int.fract_lt_one t).le.trans one_le_two⟩
  have ht' : t' - ⌊t⌋ ∈ Icc (-1 : ℝ) 2 := by
    obtain ⟨h1, h2⟩ := abs_le.1 htt
    have := Int.fract_nonneg t
    have := (Int.fract_lt_one t).le
    simp only [Int.fract] at *
    constructor <;> linarith [hε1.2.1]
  -- values at nearby times are close
  have hclose : ∀ r' ∈ Icc (0 : ℝ) 1, |r - r'| < δ → ∀ u, u = t ∨ u = t' →
      ‖S r u - S r' t‖ ≤ η := fun r' hr' hrr u hu => by
    rw [← apply_fract (hSp r) t u, ← apply_fract (hSp r') t t, ← dist_eq_norm]
    refine (hδS (r, _) ⟨hr, ?_⟩ (r', _) ⟨hr', ht⟩ (max_lt hrr ?_)).le
    · rcases hu with rfl | rfl <;> assumption
    · rcases hu with rfl | rfl
      · simpa using hδ
      · rw [Real.dist_eq, sub_sub_sub_cancel_right]; linarith
  set G := (1 - μ) • S r t' + μ • S r t
  have hGclose : ∀ r' ∈ Icc (0 : ℝ) 1, |r - r'| < δ → ‖G - S r' t‖ ≤ η := fun r' hr' hrr => by
    rw [show G - S r' t = (1 - μ) • (S r t' - S r' t) + μ • (S r t - S r' t) by
      simp only [G]; module]
    refine (norm_add_le _ _).trans ?_
    rw [norm_smul, norm_smul, Real.norm_of_nonneg (sub_nonneg.2 hμ.2), Real.norm_of_nonneg hμ.1]
    nlinarith [hclose r' hr' hrr t' (.inr rfl), hclose r' hr' hrr t (.inl rfl), hμ.1, hμ.2]
  have hGg : g / 2 ≤ ‖G‖ := by
    have := hGclose r hr (by simpa using hδ)
    linarith [norm_sub_norm_le (S r t) G, hgS r hr t, norm_sub_rev (S r t) G,
      min_le_left (g / 2) (c * g / (4 * B' * max M 1))]
  rcases hb.2.eq_or_lt with rfl | hb1
  · simp [hε0.ne'] at h0
    rw [h0, map_zero] at hφX
    linarith
  have he : (1 - b) • G = -((ε * b) • X) := eq_neg_of_add_eq_zero_left h0
  have hn : (1 - b) * ‖G‖ = ε * b * ‖X‖ := by
    have := congrArg norm he
    rwa [norm_neg, norm_smul, norm_smul, Real.norm_of_nonneg (sub_nonneg.2 hb.2),
      Real.norm_of_nonneg (mul_nonneg hε0.le hb.1)] at this
  rcases lt_or_ge (1 - r) δ with hr1 | hr1
  · have hφG : |φ t G| ≤ max M 1 * η := by
      have := hGclose 1 (right_mem_Icc.2 zero_le_one) (by
        rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.2 hr.2)]; exact hr1)
      rw [show φ t G = φ t (G - S 1 t) by rw [map_sub, hφS, sub_zero], ← Real.norm_eq_abs]
      exact ((φ t).le_opNorm _).trans (mul_le_mul (hM' t) this (norm_nonneg _) hM0.le)
    have hMη : max M 1 * η ≤ c * g / (4 * B') := by
      refine (mul_le_mul_of_nonneg_left (min_le_right _ _) hM0.le).trans (le_of_eq ?_)
      field_simp
    have h1 : (1 - b) * φ t G = -(ε * b * φ t X) := by
      simpa using congrArg (φ t) he
    have h2 : ε * b * c ≤ (1 - b) * |φ t G| := by
      have := mul_le_mul_of_nonneg_left hφX (mul_nonneg hε0.le hb.1)
      nlinarith [neg_abs_le (φ t G), sub_pos.2 hb1]
    have h3 : (1 - b) * ‖G‖ * c ≤ B' * ((1 - b) * |φ t G|) := by
      rw [hn]
      have := mul_le_mul_of_nonneg_left (hX.trans (le_max_left B 1))
        (mul_nonneg (mul_nonneg hε0.le hb.1) hc.le)
      have := mul_le_mul_of_nonneg_left h2 hB.le
      linarith
    have h4 : B' * |φ t G| ≤ c * g / 4 := by
      have := mul_le_mul_of_nonneg_left (hφG.trans hMη) hB.le
      rw [mul_div_assoc'] at this
      field_simp at this ⊢
      linarith
    have h5 := mul_le_mul_of_nonneg_left h4 (sub_pos.2 hb1).le
    have h6 := mul_le_mul_of_nonneg_left hGg (mul_nonneg (sub_pos.2 hb1).le hc.le)
    nlinarith [mul_pos (mul_pos hc hg) (sub_pos.2 hb1)]
  · have h1 : δ * (g / 2) ≤ ε * B' :=
      calc δ * (g / 2) ≤ (1 - b) * ‖G‖ := mul_le_mul (by linarith) hGg (by linarith) (by linarith)
        _ ≤ ε * B' := hn.le.trans (mul_le_mul (by nlinarith [hb.1]) (hX.trans (le_max_left _ _))
            (norm_nonneg _) hε0.le)
    have h2 := hε1.2.2
    rw [le_div_iff₀ (by positivity)] at h2
    nlinarith [mul_pos hδ hg]

/-- A short quarter turn: the radial family with a short secant added is the straight path through
a loop never opposite to the family, to its end and on to the secant. -/
theorem homotopic_quarterTurn {ε κ : ℝ} (hε : 0 < ε) (hκ : κ ∈ Icc (0 : ℝ) 1) (C : ℝ → V)
    (hS : Continuous ↿S) (hSp : ∀ r t, S r (t + 1) = S r t)
    (hne : ∀ r ∈ Icc (0 : ℝ) 1, ∀ b ∈ Icc (0 : ℝ) 1, b ≤ r → ∀ t t' : ℝ,
      |t' - t| ≤ ε → ∀ μ ∈ Icc (0 : ℝ) 1, ∀ X : V, c ≤ φ t X → ‖X‖ ≤ B →
        (1 - b) • ((1 - μ) • S r t' + μ • S r t) + (ε * b) • X ≠ 0)
    (hC : ∀ t, ∀ h ∈ Ioc 0 ε, c * h ≤ φ t (C (t + h) - C t) ∧ ‖C (t + h) - C t‖ ≤ B * h)
    {R : LoopOffZero V} (hx : ∀ t, x.1 t = S 0 t) (hR : ∀ t, R.1 t = S 1 t)
    (hy : ∀ t, y.1 t = C (t + ε) - C t)
    (hSe : ∀ r ∈ Icc (0 : ℝ) 1, ∀ t, ∀ s ∈ Icc (0 : ℝ) 1, (1 - s) • S r t + s • e.1 t ≠ 0)
    (γ : Path x y)
    (hγ : ∀ (a : I) t, (γ a).1 t =
      (1 - (a : ℝ)) • S a (t + κ * ε * a) + (C (t + ε * a) - C t))
    (h₁ : ∀ t, ∀ s ∈ Icc (0 : ℝ) 1, (1 - s) • x.1 t + s • e.1 t ≠ 0)
    (h₂ : ∀ t, ∀ s ∈ Icc (0 : ℝ) 1, (1 - s) • e.1 t + s • R.1 t ≠ 0)
    (h₃ : ∀ t, ∀ s ∈ Icc (0 : ℝ) 1, (1 - s) • R.1 t + s • y.1 t ≠ 0) :
    γ.Homotopic (((segmentPath x e h₁).trans (segmentPath e R h₂)).trans
      (segmentPath R y h₃)) := by
  let T : ℝ → V := fun t => ε⁻¹ • (C (t + ε) - C t)
  have hTy : ∀ t, ε • T t = y.1 t := fun t => by simp [T, hy, hε.ne']
  have hTp : ∀ t, T (t + 1) = T t := fun t => smul_right_injective V hε.ne'
    (show ε • T (t + 1) = ε • T t by rw [hTy, hTy, (y.2 t).1])
  have hTc : Continuous T :=
    (y.1.continuous.const_smul ε⁻¹).congr fun t => by simp [T, hy]
  have hbound : ∀ t, ∀ h ∈ Ioc 0 ε, c ≤ φ t (h⁻¹ • (C (t + h) - C t)) ∧
      ‖h⁻¹ • (C (t + h) - C t)‖ ≤ B := fun t h hh => by
    obtain ⟨h1, h2⟩ := hC t h hh
    rw [map_smul, smul_eq_mul, norm_smul, norm_inv, Real.norm_of_nonneg hh.1.le,
      inv_mul_eq_div, inv_mul_eq_div, le_div_iff₀ hh.1, div_le_iff₀ hh.1]
    exact ⟨h1, h2⟩
  let r : ℝ → ℝ := fun a => max 0 (min 1 (2 * a))
  let b : ℝ → ℝ := fun a => max 0 (min 1 (2 * a - 1))
  let pI : ℝ → ℝ := fun a => max 0 (min 1 a)
  have hr : Continuous r := by fun_prop
  have hb : Continuous b := by fun_prop
  have hI : ∀ a, pI a ∈ Icc (0 : ℝ) 1 := fun a =>
    ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩
  let N : ℝ → ℝ → ℝ → V := fun u a t => (1 - ((1 - u) * pI a + u * b a)) •
    S ((1 - u) * pI a + u * r a) t + (ε * ((1 - u) * pI a + u * b a)) • T t
  have hN : Continuous fun p : ℝ × ℝ × ℝ => N p.1 p.2.1 p.2.2 :=
    ((by fun_prop : Continuous fun p : ℝ × ℝ × ℝ =>
      1 - ((1 - p.1) * pI p.2.1 + p.1 * b p.2.1)).smul
      (hS.comp (by fun_prop : Continuous fun p : ℝ × ℝ × ℝ =>
        ((1 - p.1) * pI p.2.1 + p.1 * r p.2.1, p.2.2)))).add
      ((by fun_prop : Continuous fun p : ℝ × ℝ × ℝ =>
        ε * ((1 - p.1) * pI p.2.1 + p.1 * b p.2.1)).smul (hTc.comp (by fun_prop)))
  have hNp : ∀ u a t, N u a (t + 1) = N u a t := fun u a t => by simp only [N, hSp, hTp]
  have hN0 : ∀ u ∈ Icc (0 : ℝ) 1, ∀ a t, N u a t ≠ 0 := fun u hu a t => by
    have hba : b a ≤ pI a ∧ pI a ≤ r a := by
      constructor <;> (simp only [b, pI, r, max_def, min_def]; split_ifs <;> linarith)
    have key := hne ((1 - u) * pI a + u * r a) ⟨?_, ?_⟩ ((1 - u) * pI a + u * b a) ⟨?_, ?_⟩
      ?_ t t (by simpa using hε.le) 0 ⟨le_rfl, zero_le_one⟩ (T t)
      (hbound t ε ⟨hε, le_rfl⟩).1 (hbound t ε ⟨hε, le_rfl⟩).2
    · simpa [N] using key
    all_goals
      have hb0 : 0 ≤ b a := le_max_left _ _
      have hr1 : r a ≤ 1 := max_le zero_le_one (min_le_left _ _)
      nlinarith [hu.1, hu.2, (hI a).1, (hI a).2, hba.1, hba.2, hb0, hr1]
  let δ : Path x y := path (N 0) (hN.comp (by fun_prop : Continuous fun p : ℝ × ℝ =>
    ((0 : ℝ), p.1, p.2))) (hNp 0) (fun a _ t => hN0 0 ⟨le_rfl, zero_le_one⟩ a t)
    (fun t => by simp [N, pI, hx]) fun t => by simp [N, pI, hTy]
  -- the shifted family is the unshifted one
  refine (homotopic_of_segments γ δ fun a t s hs => ?_).trans ?_
  · have ha := a.2
    have e0 : pI a = a := by simp [pI, ha.1, ha.2]
    simp only [δ, path_apply, hγ, N, zero_mul, add_zero, sub_zero, one_mul, e0]
    rcases ha.1.eq_or_lt with h | h
    · rw [← h]
      have := hne 0 ⟨le_rfl, zero_le_one⟩ 0 ⟨le_rfl, zero_le_one⟩ le_rfl t t (by simpa using hε.le)
        0 ⟨le_rfl, zero_le_one⟩ (T t) (hbound t ε ⟨hε, le_rfl⟩).1 (hbound t ε ⟨hε, le_rfl⟩).2
      simp [← add_smul] at this ⊢
      exact this
    · have hh : ε * (a : ℝ) ∈ Ioc 0 ε := ⟨mul_pos hε h, mul_le_of_le_one_right hε.le ha.2⟩
      have := hne a ha a ha le_rfl t (t + κ * ε * a) ?_ s hs
        ((1 - s) • ((ε * a)⁻¹ • (C (t + ε * a) - C t)) + s • T t) ?_ ?_
      · have e1 : (ε * (a : ℝ)) • ((ε * a)⁻¹ • (C (t + ε * a) - C t)) = C (t + ε * a) - C t :=
          smul_inv_smul₀ hh.1.ne' _
        convert this using 1
        rw [smul_add (ε * (a : ℝ)), smul_comm (ε * (a : ℝ)) (1 - s), e1]
        module
      · rw [add_sub_cancel_left, abs_of_nonneg (mul_nonneg (mul_nonneg hκ.1 hε.le) ha.1)]
        nlinarith [mul_le_mul hκ.2 ha.2 ha.1 zero_le_one]
      · rw [map_add, map_smul (φ t) (1 - s), map_smul (φ t) s, smul_eq_mul, smul_eq_mul]
        linarith [mul_le_mul_of_nonneg_left (hbound t _ hh).1 (sub_nonneg.2 hs.2),
          mul_le_mul_of_nonneg_left (hbound t ε ⟨hε, le_rfl⟩).1 hs.1]
      · refine (norm_add_le _ _).trans ?_
        rw [norm_smul (1 - s), norm_smul s, Real.norm_of_nonneg (sub_nonneg.2 hs.2),
          Real.norm_of_nonneg hs.1]
        linarith [mul_le_mul_of_nonneg_left (hbound t _ hh).2 (sub_nonneg.2 hs.2),
          mul_le_mul_of_nonneg_left (hbound t ε ⟨hε, le_rfl⟩).2 hs.1]
  -- first along the family, then straight to the secant
  let radial : Path x R := path (fun a t => S (pI a) t) (hS.comp (by fun_prop :
      Continuous fun p : ℝ × ℝ => (pI p.1, p.2))) (fun a t => hSp _ t)
    (fun a _ t => by simpa using hSe (pI a) (hI a) t 0 ⟨le_rfl, zero_le_one⟩)
    (fun t => by simp [pI, hx]) fun t => by simp [pI, hR]
  refine (homotopic_of_family δ (radial.trans (segmentPath R y h₃)) N hN hNp
    (fun u hu a _ t => hN0 u hu a t) (fun a t => rfl) (fun a t => ?_)
    (fun u t => by simp [N, pI, r, b, hx])
    (fun u t => by norm_num [N, pI, r, b, hTy])).trans
    (Path.Homotopic.hcomp (homotopic_cone radial (fun a t s hs => ?_) h₁ h₂) (.refl _))
  · have ha := a.2
    rw [Path.trans_apply]
    split_ifs with hh
    · have e1 : b a = 0 := max_eq_left (min_le_of_right_le (by linarith))
      have e2 : r a = 2 * a := by simp [r, ha.1, show 2 * (a : ℝ) ≤ 1 by linarith]
      simp [N, radial, e1, e2, pI, ha.1, show 2 * (a : ℝ) ≤ 1 by linarith]
    · push Not at hh
      have e2 : r a = 1 := by
        rw [show r a = max 0 (min 1 (2 * (a : ℝ))) from rfl, min_eq_left (by linarith),
          max_eq_right zero_le_one]
      have e1 : b a = 2 * a - 1 := by
        rw [show b a = max 0 (min 1 (2 * (a : ℝ) - 1)) from rfl, min_eq_right (by linarith [ha.2]),
          max_eq_right (by linarith)]
      simp [N, e1, e2, hR, ← hTy, smul_smul, mul_comm]
  · simpa [radial] using hSe _ (hI a) t s hs

omit [NormedSpace ℝ V] in
/-- Secants of different loops of a periodic family are periodic. -/
theorem secant_periodic {k : V} (F : ℝ → ℝ → V) (hFp : ∀ r t, F r (t + 1) = F r t + k)
    (r r' g t : ℝ) : F r (t + 1 + g) - F r' (t + 1) = F r (t + g) - F r' t := by
  rw [add_right_comm, hFp, hFp, add_sub_add_right_eq_sub]

/-- Long secants of a periodic family point along the period. -/
theorem exists_long_secant {k : V} {χ : V →L[ℝ] ℝ} (hχk : 0 < χ k) (F : ℝ → ℝ → V)
    (hF : Continuous ↿F) (hFp : ∀ r t, F r (t + 1) = F r t + k) :
    ∃ n > 0, ∀ r ∈ Icc (0 : ℝ) 1, ∀ r' ∈ Icc (0 : ℝ) 1, ∀ t, 0 < χ (F r (t + n) - F r' t) := by
  obtain ⟨M, hM⟩ := (isCompact_Icc.prod isCompact_Icc).exists_bound_of_continuousOn
    (((χ.continuous.comp hF).sub (continuous_snd.mul continuous_const)).continuousOn
      (s := Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1) :
        ContinuousOn (fun p : ℝ × ℝ => χ (F p.1 p.2) - p.2 * χ k) _)
  have hbd : ∀ r ∈ Icc (0 : ℝ) 1, ∀ t, |χ (F r t) - t * χ k| ≤ M := fun r hr t => by
    rw [← apply_fract (f := fun t => χ (F r t) - t * χ k)
      (fun t => by rw [hFp, map_add]; ring) t t]
    exact hM (r, t - ⌊t⌋) (Set.mk_mem_prod hr ⟨Int.fract_nonneg t, (Int.fract_lt_one t).le⟩)
  refine ⟨(2 * |M| + 1) / χ k, by positivity, fun r hr r' hr' t => ?_⟩
  have h1 := abs_le.1 (hbd r hr (t + (2 * |M| + 1) / χ k))
  have h2 := abs_le.1 (hbd r' hr' t)
  have h3 : (2 * |M| + 1) / χ k * χ k = 2 * |M| + 1 := div_mul_cancel₀ _ hχk.ne'
  rw [map_sub]
  nlinarith [le_abs_self M]

/-- Between opposite loops the straight ways through two loops on one side agree. -/
theorem homotopic_segments_through {R R' D m : LoopOffZero V} {φ : ℝ → V →L[ℝ] ℝ}
    (hφR : ∀ t, φ t (R.1 t) = 0) (hR : ∀ t, R'.1 t = -R.1 t) (hD : ∀ t, 0 < φ t (D.1 t))
    (hm : ∀ t, 0 < φ t (m.1 t)) (h₁ h₂ h₃ h₄) :
    ((segmentPath R' D h₁).trans (segmentPath D R h₂)).Homotopic
      ((segmentPath R' m h₃).trans (segmentPath m R h₄)) := by
  refine homotopic_of_segments _ _ fun a t s hs h0 => ?_
  have ha := a.2
  have hpos : 0 < (1 - s) * φ t (D.1 t) + s * φ t (m.1 t) := by
    rcases hs.1.eq_or_lt with rfl | h
    · simpa using hD t
    · exact add_pos_of_nonneg_of_pos (mul_nonneg (sub_nonneg.2 hs.2) (hD t).le) (mul_pos h (hm t))
  have hφ0 := congrArg (φ t) h0
  rw [Path.trans_apply, Path.trans_apply] at h0 hφ0
  split_ifs at h0 hφ0 with hh
  · simp only [segmentPath_apply, map_add, map_smul, smul_eq_mul, hR, map_neg, hφR, neg_zero,
      mul_zero, zero_add, map_zero] at h0 hφ0
    obtain rfl : a = 0 := Subtype.ext (show (a : ℝ) = 0 by nlinarith [ha.1])
    simp [← add_smul, -smul_neg, R.apply_ne_zero] at h0
  · simp only [segmentPath_apply, map_add, map_smul, smul_eq_mul, hφR, mul_zero, add_zero,
      map_zero] at h0 hφ0
    obtain rfl : a = 1 := Subtype.ext (show (a : ℝ) = 1 by nlinarith [ha.2])
    norm_num [← add_smul, R.apply_ne_zero] at h0

/-- The secant turn stretched: the way out along the family by secants of length `ε` and back is the
straight way through the period. -/
theorem homotopic_stretchedTurn {k : V} {ψ χ : V →L[ℝ] ℝ} (hψk : ψ k = 0) (hχk : 0 < χ k)
    (F : ℝ → ℝ → V) (hF : Continuous ↿F) (hFp : ∀ r t, F r (t + 1) = F r t + k)
    (hinj : ∀ r ∈ Icc (0 : ℝ) 1, ∀ r' ∈ Icc (0 : ℝ) 1, ∀ t t', F r t = F r' t' → t = t')
    (hdepth : ∀ t t', ψ (F 0 t') < ψ (F 1 t)) {e₀ : V} (hψe : 0 < ψ e₀) (hχe : χ e₀ = 0)
    {ε : ℝ} (hε : 0 < ε) {D E E' K : LoopOffZero V} (hx : ∀ t, x.1 t = F 0 t - F 1 t)
    (hy : ∀ t, y.1 t = F 1 t - F 0 t) (hE : ∀ t, E.1 t = e₀) (hE' : ∀ t, E'.1 t = -e₀)
    (hK : ∀ t, K.1 t = k) (γ₁ : Path x D) (γ₂ : Path y D)
    (hγ₁ : ∀ (a : I) t, (γ₁ a).1 t = F a (t + ε * a) - F 1 t)
    (hγ₂ : ∀ (a : I) t, (γ₂ a).1 t = F 1 (t + ε * a) - F a t) (h₁ h₂ h₃ h₄) :
    (γ₁.trans γ₂.symm).Homotopic (((segmentPath x E' h₁).trans (segmentPath E' K h₂)).trans
      ((segmentPath K E h₃).trans (segmentPath E y h₄))) := by
  obtain ⟨n, hn0, hlong⟩ := exists_long_secant hχk F hF hFp
  have hψ : ∀ t, ψ (x.1 t) < 0 ∧ 0 < ψ (y.1 t) := fun t => by
    rw [hx, hy, map_sub, map_sub]
    constructor <;> linarith [hdepth t t]
  let cl : ℝ → ℝ := fun a => max 0 (min 1 a)
  have hcl : ∀ a, cl a ∈ Icc (0 : ℝ) 1 := fun a =>
    ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩
  let lA : ℝ → ℝ := fun a => cl (2 * a)
  let lB : ℝ → ℝ := fun a => cl (6 * a - 2)
  let gA : ℝ → ℝ := fun a => ε * cl (min (2 * a) (2 - 2 * a))
  let gB : ℝ → ℝ := fun a => n * cl (min (3 * a) (3 - 3 * a))
  let H : ℝ → ℝ → ℝ → V := fun u a t =>
    F ((1 - u) * lA a + u * lB a) (t + ((1 - u) * gA a + u * gB a)) -
      F ((1 - u) * lA (1 - a) + u * lB (1 - a)) t
  have hHc : Continuous fun p : ℝ × ℝ × ℝ => H p.1 p.2.1 p.2.2 :=
    (hF.comp (by fun_prop : Continuous fun p : ℝ × ℝ × ℝ =>
      ((1 - p.1) * lA p.2.1 + p.1 * lB p.2.1,
        p.2.2 + ((1 - p.1) * gA p.2.1 + p.1 * gB p.2.1)))).sub
      (hF.comp (by fun_prop : Continuous fun p : ℝ × ℝ × ℝ =>
        ((1 - p.1) * lA (1 - p.2.1) + p.1 * lB (1 - p.2.1), p.2.2)))
  have h0x : ∀ u t, H u 0 t = x.1 t := fun u t => by norm_num [H, lA, lB, gA, gB, cl, hx]
  have h1y : ∀ u t, H u 1 t = y.1 t := fun u t => by norm_num [H, lA, lB, gA, gB, cl, hy]
  have hH0 : ∀ u ∈ Icc (0 : ℝ) 1, ∀ a ∈ Icc (0 : ℝ) 1, ∀ t, H u a t ≠ 0 := by
    intro u hu a ha t h
    rcases ha.1.eq_or_lt with rfl | h0a
    · exact x.apply_ne_zero t (h0x u t ▸ h)
    rcases ha.2.eq_or_lt with rfl | h1a
    · exact y.apply_ne_zero t (h1y u t ▸ h)
    have hmem : ∀ p q, (1 - u) * cl p + u * cl q ∈ Icc (0 : ℝ) 1 := fun p q =>
      ⟨add_nonneg (mul_nonneg (sub_nonneg.2 hu.2) (hcl p).1) (mul_nonneg hu.1 (hcl q).1),
        by nlinarith [(hcl p).2, (hcl q).2, hu.1, hu.2]⟩
    have hA : 0 < gA a :=
      mul_pos hε (lt_max_of_lt_right (lt_min one_pos (lt_min (by linarith) (by linarith))))
    have hB : 0 < gB a :=
      mul_pos hn0 (lt_max_of_lt_right (lt_min one_pos (lt_min (by linarith) (by linarith))))
    have e := hinj _ (hmem _ _) _ (hmem _ _) _ _ (sub_eq_zero.1 h)
    rcases hu.1.eq_or_lt with rfl | hu'
    · linarith
    · nlinarith [mul_nonneg (sub_nonneg.2 hu.2) hA.le, mul_pos hu' hB]
  let big : Path x y := path (H 1) (hHc.comp (by fun_prop : Continuous fun p : ℝ × ℝ =>
    ((1 : ℝ), p.1, p.2))) (fun a t => secant_periodic F hFp _ _ _ t)
    (fun a ha t => hH0 1 ⟨zero_le_one, le_rfl⟩ a ha t) (h0x 1) (h1y 1)
  refine Path.Homotopic.trans (homotopic_of_family _ big H hHc
    (fun u a t => secant_periodic F hFp _ _ _ t) hH0 (fun a t => ?_) (fun a t => rfl) h0x h1y)
    (homotopic_of_segments _ _ fun a t s hs => ?_)
  · have ha := a.2
    rw [Path.trans_apply]
    split_ifs with hh
    · simp [H, hγ₁, lA, gA, cl, ha.1, show 2 * (a : ℝ) ≤ 1 by linarith,
        show (1 : ℝ) ≤ 2 * (1 - (a : ℝ)) by linarith, show 2 * (a : ℝ) ≤ 2 - 2 * a by linarith]
    · push Not at hh
      simp [H, hγ₂, lA, gA, cl, ha.2, show (1 : ℝ) ≤ 2 * a by linarith,
        show 2 - 2 * (a : ℝ) ≤ 2 * a by linarith, show 2 * (1 - (a : ℝ)) = 2 - 2 * a by ring,
        show 1 - (2 * (a : ℝ) - 1) = 2 - 2 * a by ring, show 2 - 2 * (a : ℝ) ≤ 1 by linarith]
  have ha := a.2
  set w := ((((segmentPath x E' h₁).trans (segmentPath E' K h₂)).trans
    ((segmentPath K E h₃).trans (segmentPath E y h₄))) a).1 t with hw
  obtain ⟨hx', hy'⟩ := hψ t
  have hneg : (a : ℝ) < 1 / 2 → ψ w < 0 := fun h => by
    rw [hw, Path.trans_apply, dif_pos h.le, Path.trans_apply]
    split_ifs with h5 <;> simp only [segmentPath_apply, map_add, map_smul, smul_eq_mul, hE', hK,
      map_neg, hψk, mul_zero, add_zero]
    · simp only at h5
      rcases lt_or_ge (2 * (2 * (a : ℝ))) (1 / 2) with h6 | h6
      · linarith [mul_pos (show 0 < 1 - 2 * (2 * (a : ℝ)) by linarith) (neg_pos.2 hx'),
          mul_nonneg (show 0 ≤ 2 * (2 * (a : ℝ)) by linarith [ha.1]) hψe.le]
      · linarith [mul_nonpos_of_nonneg_of_nonpos (show 0 ≤ 1 - 2 * (2 * (a : ℝ)) by linarith)
          hx'.le,
          mul_pos (show 0 < 2 * (2 * (a : ℝ)) by linarith) hψe]
    · nlinarith
  have hpos : 1 / 2 < (a : ℝ) → 0 < ψ w := fun h => by
    rw [hw, Path.trans_apply, dif_neg h.not_ge, Path.trans_apply]
    split_ifs <;> simp only [segmentPath_apply, map_add, map_smul, smul_eq_mul, hE, hK, hψk,
      mul_zero, zero_add] <;> nlinarith [ha.2]
  have hmid : 1 / 4 < (a : ℝ) → (a : ℝ) < 3 / 4 → 0 < χ w := fun h h' => by
    rw [hw, Path.trans_apply]
    split_ifs with h5
    · rw [Path.trans_apply, dif_neg (by linarith)]
      simp only [segmentPath_apply, map_add, map_smul, smul_eq_mul, hE', hK, map_neg, hχe,
        neg_zero, mul_zero, zero_add]
      exact mul_pos (by linarith) hχk
    · rw [Path.trans_apply, dif_pos (by linarith)]
      simp only [segmentPath_apply, map_add, map_smul, smul_eq_mul, hE, hK, hχe, mul_zero,
        add_zero]
      exact mul_pos (by linarith) hχk
  show (1 - s) • H 1 a t + s • w ≠ 0
  have hH1 : H 1 a t = F (lB a) (t + gB a) - F (lB (1 - (a : ℝ))) t := by simp [H]
  rcases le_or_gt (a : ℝ) (1 / 3) with h3 | h3
  · refine combination_ne_zero (-ψ) ?_ (by simpa using hneg (by linarith)) hs
    rw [hH1, show lB a = 0 from max_eq_left (min_le_of_right_le (by linarith)),
      show lB (1 - (a : ℝ)) = 1 by simp [lB, cl, show (1 : ℝ) ≤ 6 * (1 - a) - 2 by linarith],
      neg_apply, map_sub]
    linarith [hdepth t (t + gB a)]
  rcases le_or_gt (a : ℝ) (2 / 3) with h4 | h4
  · refine combination_ne_zero χ ?_ (hmid (by linarith) (by linarith)) hs
    rw [hH1, show gB a = n by
      simp [gB, cl, show (1 : ℝ) ≤ 3 * a by linarith, show (1 : ℝ) ≤ 3 - 3 * a by linarith]]
    exact hlong _ (hcl _) _ (hcl _) t
  · refine combination_ne_zero ψ ?_ (hpos (by linarith)) hs
    rw [hH1, show lB (1 - (a : ℝ)) = 0 from max_eq_left (min_le_of_right_le (by linarith)),
      show lB a = 1 by simp [lB, cl, show (1 : ℝ) ≤ 6 * (a : ℝ) - 2 by linarith], map_sub]
    linarith [hdepth (t + gB a) t]

/-- **The secant turn**: the half turn from minus the radial loop through a loop across the curve
to the radial loop is the half turn through the period of the curve. -/
theorem halfTurn_homotopic_of_secants {k : V} {ψ χ : V →L[ℝ] ℝ} (hψk : ψ k = 0) (hχk : 0 < χ k)
    (F : ℝ → ℝ → V) (hF : Continuous ↿F) (hFp : ∀ r t, F r (t + 1) = F r t + k)
    (hinj : ∀ r ∈ Icc (0 : ℝ) 1, ∀ r' ∈ Icc (0 : ℝ) 1, ∀ t t', F r t = F r' t' → t = t')
    (hdepth : ∀ t t', ψ (F 0 t') < ψ (F 1 t))
    (G : ℝ → ℝ → V) (hG : Continuous ↿G) (hGp : ∀ r t, G r (t + 1) = G r t)
    (hFG : ∀ r ∈ Icc (0 : ℝ) 1, ∀ t, F 1 t - F r t = (1 - r) • G r t)
    {e₀ : V} (hψe : 0 < ψ e₀) (hχe : χ e₀ = 0)
    (hGe : ∀ r ∈ Icc (0 : ℝ) 1, ∀ t, ∀ s ∈ Icc (0 : ℝ) 1, (1 - s) • G r t + s • e₀ ≠ 0)
    (hφ : Continuous φ) (hφp : ∀ t, φ (t + 1) = φ t) (hφG : ∀ t, φ t (G 1 t) = 0)
    {h₀ : ℝ} (hh₀ : 0 < h₀) (hc : 0 < c) (hC : ∀ t, ∀ h ∈ Ioc 0 h₀,
      c * h ≤ φ t (F 1 (t + h) - F 1 t) ∧ ‖F 1 (t + h) - F 1 t‖ ≤ B * h)
    {R R' m E E' K : LoopOffZero V} (hR : ∀ t, R.1 t = G 1 t) (hR' : ∀ t, R'.1 t = -G 1 t)
    (hm : ∀ t, 0 < φ t (m.1 t)) (hE : ∀ t, E.1 t = e₀) (hE' : ∀ t, E'.1 t = -e₀)
    (hK : ∀ t, K.1 t = k) (h₁ h₂ h₃ h₄ h₅ h₆) :
    ((segmentPath R' m h₁).trans (segmentPath m R h₂)).Homotopic
      (((segmentPath R' E' h₃).trans (segmentPath E' K h₄)).trans
        ((segmentPath K E h₅).trans (segmentPath E R h₆))) := by
  have one : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  have zero : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have hG0 : ∀ r ∈ Icc (0 : ℝ) 1, ∀ t, G r t ≠ 0 := fun r hr t h => by
    simpa [h] using hGe r hr t 0 zero
  have hGn : Continuous ↿fun r t => -G r t := hG.neg
  obtain ⟨ε₁, hε₁, hp⟩ := exists_forall_combination_ne_zero G φ (B := B) hG hGp hG0 hφ hφp hφG hc
  obtain ⟨ε₂, hε₂, hn⟩ := exists_forall_combination_ne_zero (fun r t => -G r t) φ (B := B) hGn
    (fun r t => by rw [hGp]) (fun r hr t => neg_ne_zero.2 (hG0 r hr t)) hφ hφp
    (fun t => by simp [hφG]) hc
  set ε := min h₀ (min ε₁ ε₂)
  have hε : 0 < ε := lt_min hh₀ (lt_min hε₁ hε₂)
  have hCε : ∀ t, ∀ h ∈ Ioc 0 ε, c * h ≤ φ t (F 1 (t + h) - F 1 t) ∧
      ‖F 1 (t + h) - F 1 t‖ ≤ B * h :=
    fun t h hh => hC t h ⟨hh.1, hh.2.trans (min_le_left _ _)⟩
  have hF0 : ∀ t, F 1 t - F 0 t = G 0 t := fun t => by simpa using hFG 0 zero t
  have hD0 : ∀ t, 0 < φ t (F 1 (t + ε) - F 1 t) := fun t =>
    (mul_pos hc hε).trans_le (hCε t ε ⟨hε, le_rfl⟩).1
  -- the loops
  have hG' : Continuous fun t => G 0 t := hG.comp (continuous_const.prodMk continuous_id)
  let x : LoopOffZero V := ⟨⟨fun t => -G 0 t, hG'.neg⟩,
    fun t => ⟨congrArg Neg.neg (hGp 0 t), neg_ne_zero.2 (hG0 0 zero t)⟩⟩
  let y : LoopOffZero V := ⟨⟨fun t => G 0 t, hG'⟩, fun t => ⟨hGp 0 t, hG0 0 zero t⟩⟩
  let D : LoopOffZero V := ⟨⟨fun t => F 1 (t + ε) - F 1 t,
    (hF.comp (by fun_prop : Continuous fun t : ℝ => ((1 : ℝ), t + ε))).sub
      (hF.comp (by fun_prop : Continuous fun t : ℝ => ((1 : ℝ), t)))⟩,
    fun t => ⟨secant_periodic F hFp 1 1 ε t, fun h => by
      simpa [show F 1 (t + ε) - F 1 t = 0 from h] using hD0 t⟩⟩
  let cl : ℝ → ℝ := fun a => max 0 (min 1 a)
  have hcl : ∀ a, cl a ∈ Icc (0 : ℝ) 1 := fun a =>
    ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩
  have hsec : ∀ a t, F (cl a) (t + ε * cl a) - F 1 t ≠ 0 ∧
      F 1 (t + ε * cl a) - F (cl a) t ≠ 0 := fun a t => by
    constructor <;> intro h <;>
      [have e := hinj _ (hcl a) 1 one _ _ (sub_eq_zero.1 h);
       have e := hinj 1 one _ (hcl a) _ _ (sub_eq_zero.1 h)] <;>
      (have e' : cl a = 0 := by nlinarith [(hcl a).1]
       rw [e'] at h
       simp only [mul_zero, add_zero] at h)
    · exact hG0 0 zero t (by rw [← hF0, ← neg_sub, h, neg_zero])
    · exact hG0 0 zero t ((hF0 t).symm.trans h)
  let γ₁ : Path x D := path (fun a t => F (cl a) (t + ε * cl a) - F 1 t)
    ((hF.comp (by fun_prop : Continuous fun p : ℝ × ℝ => (cl p.1, p.2 + ε * cl p.1))).sub
      (hF.comp (by fun_prop : Continuous fun p : ℝ × ℝ => ((1 : ℝ), p.2))))
    (fun a t => secant_periodic F hFp _ _ _ t) (fun a _ t => (hsec a t).1)
    (fun t => by simp [cl, x, ← hF0]) fun t => by simp [cl, D]
  let γ₂ : Path y D := path (fun a t => F 1 (t + ε * cl a) - F (cl a) t)
    ((hF.comp (by fun_prop : Continuous fun p : ℝ × ℝ => ((1 : ℝ), p.2 + ε * cl p.1))).sub
      (hF.comp (by fun_prop : Continuous fun p : ℝ × ℝ => (cl p.1, p.2))))
    (fun a t => secant_periodic F hFp _ _ _ t) (fun a _ t => (hsec a t).2)
    (fun t => by simp [cl, y, ← hF0]) fun t => by simp [cl, D]
  have hγ₁ : ∀ (a : I) t, (γ₁ a).1 t = F a (t + ε * a) - F 1 t := fun a t => by
    simp [γ₁, cl, a.2.1, a.2.2]
  have hγ₂ : ∀ (a : I) t, (γ₂ a).1 t = F 1 (t + ε * a) - F a t := fun a t => by
    simp [γ₂, cl, a.2.1, a.2.2]
  have hRe : ∀ r ∈ Icc (0 : ℝ) 1, ∀ t, ∀ s ∈ Icc (0 : ℝ) 1,
      (1 - s) • -G r t + s • E'.1 t ≠ 0 := fun r hr t s hs => by
    rw [hE', smul_neg, smul_neg, ← neg_add]; exact neg_ne_zero.2 (hGe r hr t s hs)
  have hGE : ∀ r ∈ Icc (0 : ℝ) 1, ∀ t, ∀ s ∈ Icc (0 : ℝ) 1,
      (1 - s) • G r t + s • E.1 t ≠ 0 := fun r hr t s hs => hE t ▸ hGe r hr t s hs
  have swap : ∀ {u w : V}, (∀ s ∈ Icc (0 : ℝ) 1, (1 - s) • u + s • w ≠ 0) →
      ∀ s ∈ Icc (0 : ℝ) 1, (1 - s) • w + s • u ≠ 0 := fun h s hs => by
    simpa [add_comm] using h (1 - s) ⟨sub_nonneg.2 hs.2, sub_le_self _ hs.1⟩
  have hRD : ∀ (d : ℝ), d ≠ 0 → ∀ t, ∀ s ∈ Icc (0 : ℝ) 1,
      (1 - s) • d • G 1 t + s • (F 1 (t + ε) - F 1 t) ≠ 0 := fun d hd t s hs h => by
    have := congrArg (φ t) h
    simp only [map_add, map_smul, smul_eq_mul, hφG, mul_zero, zero_add, map_zero, mul_eq_zero,
      (hD0 t).ne', or_false] at this
    subst this
    simp [hd, hG0 1 one t] at h
  have a₁ : ∀ t, ∀ s ∈ Icc (0 : ℝ) 1, (1 - s) • x.1 t + s • E'.1 t ≠ 0 := hRe 0 zero
  have a₂ : ∀ t, ∀ s ∈ Icc (0 : ℝ) 1, (1 - s) • y.1 t + s • E.1 t ≠ 0 := hGE 0 zero
  have a₃ : ∀ t, ∀ s ∈ Icc (0 : ℝ) 1, (1 - s) • E'.1 t + s • R'.1 t ≠ 0 := fun t => swap (h₃ t)
  have a₄ : ∀ t, ∀ s ∈ Icc (0 : ℝ) 1, (1 - s) • R'.1 t + s • D.1 t ≠ 0 := fun t s hs => by
    simpa [hR', D] using hRD (-1) (by norm_num) t s hs
  have a₅ : ∀ t, ∀ s ∈ Icc (0 : ℝ) 1, (1 - s) • R.1 t + s • D.1 t ≠ 0 := fun t s hs => by
    simpa [hR, D] using hRD 1 one_ne_zero t s hs
  have a₆ : ∀ t, ∀ s ∈ Icc (0 : ℝ) 1, (1 - s) • E.1 t + s • y.1 t ≠ 0 := fun t => swap (a₂ t)
  have q₁ := homotopic_quarterTurn (fun r t => -G r t) φ (x := x) (y := D) (e := E') hε
    ⟨zero_le_one, le_rfl⟩ (F 1) hGn (fun r t => by rw [hGp])
    (hn ε ⟨hε, (min_le_right _ _).trans (min_le_right _ _)⟩) hCε (fun t => rfl) hR' (fun t => rfl)
    hRe γ₁ (fun a t => by
      rw [hγ₁, smul_neg, one_mul, ← hFG a a.2]
      abel) a₁ a₃ a₄
  have q₂ := homotopic_quarterTurn G φ (x := y) (y := D) (e := E) hε
    ⟨le_rfl, zero_le_one⟩ (F 1) hG hGp
    (hp ε ⟨hε, (min_le_right _ _).trans (min_le_left _ _)⟩) hCε (fun t => rfl) hR (fun t => rfl)
    hGE γ₂ (fun a t => by
      rw [hγ₂, zero_mul, zero_mul, add_zero, ← hFG a a.2]
      abel) a₂ h₆ a₅
  have e2 := homotopic_stretchedTurn (x := x) (y := y) hψk hχk F hF hFp hinj hdepth hψe hχe hε
    (fun t => by rw [← neg_sub, hF0]; rfl) (fun t => (hF0 t).symm) hE hE' hK γ₁ γ₂ hγ₁ hγ₂
    a₁ h₄ h₅ a₆
  have e3 := homotopic_segments_through (R := R) (R' := R') (D := D) (m := m) (φ := φ)
    (fun t => by rw [hR, hφG]) (fun t => by rw [hR', hR]) hD0 hm a₄
    (fun t => swap (a₅ t)) h₁ h₂
  rw [← segmentPath_symm a₅] at e3
  -- cancel in the groupoid
  simp only [← Path.Homotopic.Quotient.eq, Path.Homotopic.Quotient.mk_trans,
    Path.Homotopic.Quotient.mk_symm] at q₁ q₂ e2 e3 ⊢
  rw [q₁, q₂, ← segmentPath_symm a₂ a₆, Path.Homotopic.Quotient.mk_symm] at e2
  rw [← e3, ← segmentPath_symm a₃ h₃, Path.Homotopic.Quotient.mk_symm]
  exact cancel_turn _ _ _ _ _ _ _ _ e2

end LoopOffZero

end Canon

end
