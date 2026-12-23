/-
The standard drawing of a bent coupon.
-/
import Canon.Lemmas.RibbonGraph.StructureDiagrams
import Canon.Lemmas.RibbonGraph.ZigzagProfile
import Canon.TensorCat.ExtendedModularFunctor.Proofs.SMove.Picture.BentLevel

/-!
# The standard bent coupon

An arc over the centre, above it a strand beside a coupon and above these a slide of the two
points to their places make one drawing with level bases.  Its turning ribbon is run so that it
turns at a prescribed parameter.

## Main definitions

* `BordismPresentation.ModularFunctor.modelLeft`, `modelRight`: the two curves.
* `BordismPresentation.ModularFunctor.bentModel`: the drawing on the graph of a diagram.

## Main results

* `BordismPresentation.ModularFunctor.IsBentCoupon.isLevelBend_bentModel`: it is a level bend.
* `BordismPresentation.ModularFunctor.exists_runTime`: the changes of parameter.
-/

open CategoryTheory MonoidalCategory Set Filter RibbonGraphB
open scoped ContDiff Topology

universe v u

noncomputable section

namespace BordismPresentation.ModularFunctor

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  {A B : Boundary C}

/-- An increasing change of parameter of the unit interval with a prescribed value at a point
inside. -/
theorem exists_runTime {μ κ : ℝ} (hμ : μ ∈ Ioo (0 : ℝ) 1) (hκ : κ ∈ Ioo (0 : ℝ) 1) :
    ∃ ψ : ℝ → ℝ, ContDiff ℝ ∞ ψ ∧ ψ 0 = 0 ∧ ψ 1 = 1 ∧ ψ μ = κ ∧
      ∀ s ∈ Icc (0 : ℝ) 1, 0 < deriv ψ s := by
  have hμ' : (1 - μ) ∈ Ioo (0 : ℝ) 1 := ⟨by linarith [hμ.2], by linarith [hμ.1]⟩
  rcases le_total κ μ with hle | hle
  · obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one hκ.1 hμ.2
    set l := (κ - μ ^ (n + 1)) / (μ - μ ^ (n + 1)) with hl
    have hn' : μ ^ (n + 1) < κ := lt_of_le_of_lt
      (pow_le_pow_of_le_one hμ.1.le hμ.2.le n.le_succ) hn
    have hd : 0 < μ - μ ^ (n + 1) := by linarith
    have hl0 : 0 < l := div_pos (by linarith) hd
    have hl1 : l ≤ 1 := (div_le_one hd).2 (by linarith)
    refine ⟨fun s => l * s + (1 - l) * s ^ (n + 1), by fun_prop, by simp, by simp, ?_,
      fun s hs => ?_⟩
    · show l * μ + (1 - l) * μ ^ (n + 1) = κ
      have e := div_mul_cancel₀ (κ - μ ^ (n + 1)) hd.ne'
      rw [← hl] at e
      linarith
    · rw [((hasDerivAt_id' s).const_mul l |>.fun_add
        ((hasDerivAt_pow (n + 1) s).const_mul (1 - l))).deriv]
      simp only [mul_one, Nat.add_sub_cancel]
      exact add_pos_of_pos_of_nonneg hl0 (mul_nonneg (by linarith)
        (mul_nonneg (Nat.cast_nonneg _) (pow_nonneg hs.1 _)))
  · obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one (sub_pos.2 hκ.2) hμ'.2
    set l := (1 - κ - (1 - μ) ^ (n + 1)) / (1 - μ - (1 - μ) ^ (n + 1)) with hl
    have hn' : (1 - μ) ^ (n + 1) < 1 - κ := lt_of_le_of_lt
      (pow_le_pow_of_le_one hμ'.1.le hμ'.2.le n.le_succ) hn
    have hd : 0 < 1 - μ - (1 - μ) ^ (n + 1) := by linarith
    have hl0 : 0 < l := div_pos (by linarith) hd
    have hl1 : l ≤ 1 := (div_le_one hd).2 (by linarith)
    refine ⟨fun s => 1 - (l * (1 - s) + (1 - l) * (1 - s) ^ (n + 1)), by fun_prop, by simp,
      by simp, ?_, fun s hs => ?_⟩
    · show 1 - (l * (1 - μ) + (1 - l) * (1 - μ) ^ (n + 1)) = κ
      have e := div_mul_cancel₀ (1 - κ - (1 - μ) ^ (n + 1)) hd.ne'
      rw [← hl] at e
      linarith
    · have h1 := (hasDerivAt_id' s).const_sub 1
      rw [(((h1.const_mul l).fun_add ((h1.fun_pow (n + 1)).const_mul (1 - l))).const_sub 1).deriv]
      simp only [mul_neg, mul_one, Nat.add_sub_cancel, neg_add_rev, neg_neg]
      exact add_pos_of_nonneg_of_pos (mul_nonneg (by linarith)
        (mul_nonneg (Nat.cast_nonneg _) (pow_nonneg (by linarith [hs.2]) _))) hl0

/-- The curve through the arc: for `s` below `0` it rises on the left to its place `y` on the
face `top`, for `s` above `1` it falls on the right to the coupon. -/
def modelLeft (top : Bool) (y s : ℝ) : ℝ × ℝ :=
  (1 / 4 + smoothStep (1 / 3) (2 / 3) s / 2 +
      (y - 1 / 4) * smoothStep (1 / 3) (2 / 3) (-(1 / 2) - s / 2),
    level top - outward top * (3 / 4 + arcHeight s / 4))

/-- The height of the curve on the other base of the coupon. -/
def modelHeight (top : Bool) (σ : ℝ) : ℝ :=
  7 / 12 * σ + if top then 5 / 12 else 0

/-- The curve on the other base of the coupon, to its place `y` on the face `top`. -/
def modelRight (top : Bool) (y σ : ℝ) : ℝ × ℝ :=
  (3 / 4 + (y - 3 / 4) * smoothStep (1 / 3) (2 / 3) (outward top * (2 * modelHeight top σ - 1)),
    modelHeight top σ)

/-- The parameter of `modelLeft` at the parameter `σ`, run by `ψ` from or to the coupon. -/
def modelParam (top : Bool) (ψ : ℝ → ℝ) (σ : ℝ) : ℝ :=
  4 / 3 - 13 / 3 * (if top then ψ σ else 1 - ψ σ)

/-- The standard drawing on the graph of `D`, with the free ends of `D`. -/
def bentModel (D : Diagram A B) (top : Bool) (r₀ r₁ : Fin D.graph.ribbons) (ψ : ℝ → ℝ) :
    PlanarCurves D.graph where
  curve r σ := if r = r₀ then modelLeft top (D.strand r₀ (level top)).2.1 (modelParam top ψ σ)
    else modelRight top (D.strand r₁ (level top)).2.1 σ
  across _ q := 5 / 8 + q.1 / 4
  low _ := if top then 1 / 3 else 7 / 12
  high _ := 1 / 12

/-- The curve through the arc is smooth. -/
theorem contDiff_modelLeft (top : Bool) (y : ℝ) : ContDiff ℝ ∞ (modelLeft top y) :=
  ((contDiff_const.add ((contDiff_smoothStep _ _).div_const _)).add (contDiff_const.mul
    ((contDiff_smoothStep _ _).comp (contDiff_const.sub (contDiff_id.div_const _))))).prodMk
      (contDiff_const.sub (contDiff_const.mul (contDiff_const.add
        (contDiff_arcHeight.div_const _))))

/-- The curve on the other base is smooth. -/
theorem contDiff_modelRight (top : Bool) (y : ℝ) : ContDiff ℝ ∞ (modelRight top y) := by
  have hT : ContDiff ℝ ∞ (modelHeight top) := (contDiff_const.mul contDiff_id).add contDiff_const
  exact (contDiff_const.add (contDiff_const.mul ((contDiff_smoothStep _ _).comp
    (contDiff_const.mul ((contDiff_const.mul hT).sub contDiff_const))))).prodMk hT

/-- The profile of an arc prolonged straight on both sides stays below `1 / 2` and, from
`-1 / 3` up to `4 / 3`, above `-1 / 3`. -/
theorem neg_third_le_arcHeight {s : ℝ} (h : -(1 / 3) ≤ s) (h' : s ≤ 4 / 3) :
    -(1 / 3) ≤ arcHeight s := by
  rcases le_or_gt s (1 / 3) with h1 | h1
  · rwa [arcHeight_of_le h1]
  rcases le_or_gt (2 / 3) s with h2 | h2
  · rw [arcHeight_of_ge h2]; linarith
  · linarith [arcHeight_nonneg (s := s) ⟨by linarith, by linarith⟩]

namespace IsBentCoupon

variable {D : Diagram A B} {top : Bool} {c : Fin D.graph.coupons}
  {r₀ r₁ : Fin D.graph.ribbons} {μ : ℝ} (h : IsBentCoupon D top c r₀ r₁ μ)

include h

/-- The two ribbons differ. -/
theorem r₁_ne : r₁ ≠ r₀ := fun e => by
  have hne : ((c, top) : Fin D.graph.coupons × Bool) ≠ (c, !top) := by cases top <;> simp
  refine D.graph.legs_disjoint c top c (!top) hne (a := (r₁, !top)) ?_ ?_
  · rw [h.legs₁]; exact List.mem_singleton_self _
  · rw [h.legs₀, e]; exact List.mem_singleton_self _

/-- The free end of `r₀` is left of that of `r₁`. -/
theorem free_lt : (D.strand r₀ (level top)).2.1 < (D.strand r₁ (level top)).2.1 := by
  have h0 := h.beside _ (level_mem_Icc top) (h.turn_ne _)
  obtain ⟨hμ0, hμ1⟩ := h.turn_mem
  have h1 := h.after₁ _ (level_mem_Icc top)
  rw [h.attached₁] at h1
  have h2 := h.turn_lt_column (level_mem_Icc top)
  cases top <;> simp only [outward, level, if_true, if_false, Bool.false_eq_true] at h0 h1 h2 ⊢ <;>
    nlinarith

/-- The free ends are inside the square across. -/
theorem free_mem (r : Fin D.graph.ribbons) :
    (D.strand r (level top)).2.1 ∈ Ioo (0 : ℝ) 1 := by
  obtain ⟨t, a, ha, -, -, h1, -⟩ := D.free_end (r, top) ((h.isFree_iff _).2 rfl)
  rw [show (D.strand r (level top)).2.1 = a.1.2 from congrArg (fun p => p.2.1) h1]
  cases t
  exacts [(A.mem_openSquare a ha).2, (B.mem_openSquare a ha).2]

/-- **The standard drawing is a level bend.** -/
theorem isLevelBend_bentModel {ψ : ℝ → ℝ} (hψ : ContDiff ℝ ∞ ψ) (hψ0 : ψ 0 = 0) (hψ1 : ψ 1 = 1)
    (hψμ : ψ μ = if top then 5 / 26 else 21 / 26) (hψd : ∀ s ∈ Icc (0 : ℝ) 1, 0 < deriv ψ s) :
    IsLevelBend D top c r₀ r₁ μ (bentModel D top r₀ r₁ ψ) := by
  set y₀ := (D.strand r₀ (level top)).2.1 with hy₀
  set y₁ := (D.strand r₁ (level top)).2.1 with hy₁
  set s' := modelParam top ψ with hs'
  obtain ⟨hμ0, hμ1⟩ := h.turn_mem
  have hy : y₀ < y₁ := h.free_lt
  have hm₀ : y₀ ∈ Ioo (0 : ℝ) 1 := h.free_mem r₀
  have hm₁ : y₁ ∈ Ioo (0 : ℝ) 1 := h.free_mem r₁
  have hl : (bentModel D top r₀ r₁ ψ).curve r₀ = fun σ => modelLeft top y₀ (s' σ) :=
    funext fun _ => if_pos rfl
  have hr : (bentModel D top r₀ r₁ ψ).curve r₁ = modelRight top y₁ :=
    funext fun _ => if_neg h.r₁_ne
  have hsd : ∀ σ, HasDerivAt s' (-(13 / 3) * (outward top * deriv ψ σ)) σ := fun σ => by
    have hp := (hψ.differentiable (by simp) σ).hasDerivAt
    rw [hs']
    cases top <;> simp only [outward, if_true, if_false, Bool.false_eq_true]
    · exact (((hp.const_sub 1).const_mul (13 / 3)).const_sub (4 / 3)).congr_deriv (by ring)
    · exact ((hp.const_mul (13 / 3)).const_sub (4 / 3)).congr_deriv (by ring)
  have hmono : StrictMonoOn ψ (Icc 0 1) := strictMonoOn_of_deriv_pos (convex_Icc 0 1)
    hψ.continuous.continuousOn fun s hs => hψd s (interior_subset hs)
  have hψm : ∀ σ ∈ Icc (0 : ℝ) 1, ψ σ ∈ Icc (0 : ℝ) 1 := fun σ hσ => by
    constructor
    · rw [← hψ0]; exact hmono.monotoneOn (left_mem_Icc.2 zero_le_one) hσ hσ.1
    · rw [← hψ1]; exact hmono.monotoneOn hσ (right_mem_Icc.2 zero_le_one) hσ.2
  have hsm : ∀ σ ∈ Icc (0 : ℝ) 1, s' σ ∈ Icc (-3 : ℝ) (4 / 3) := fun σ hσ => by
    obtain ⟨a, b⟩ := hψm σ hσ
    rw [hs']
    constructor <;> unfold modelParam <;> split <;> linarith
  have hsfree : s' (level top) = -3 := by
    rw [hs']; cases top <;> norm_num [modelParam, level, hψ0, hψ1]
  have hscoupon : s' (level (!top)) = 4 / 3 := by
    rw [hs']; cases top <;> norm_num [modelParam, level, hψ0, hψ1]
  -- the sides of the turn
  have hside : ∀ σ ∈ Icc (0 : ℝ) 1, (0 < outward top * (σ - μ) → s' σ < 1 / 2) ∧
      (outward top * (σ - μ) < 0 → 1 / 2 < s' σ) ∧
      (0 ≤ outward top * (σ - μ) → s' σ ≤ 1 / 2) := by
    intro σ hσ
    have hlt : ∀ {a b}, a ∈ Icc (0 : ℝ) 1 → b ∈ Icc (0 : ℝ) 1 → a ≤ b → ψ a ≤ ψ b :=
      fun ha hb hab => hmono.monotoneOn ha hb hab
    rw [hs']
    cases top <;> simp only [modelParam, outward, if_true, if_false, Bool.false_eq_true]
      at hψμ ⊢ <;> refine ⟨fun e => ?_, fun e => ?_, fun e => ?_⟩
    · have := hmono hσ ⟨hμ0.le, hμ1.le⟩ (show σ < μ by linarith); linarith
    · have := hmono ⟨hμ0.le, hμ1.le⟩ hσ (show μ < σ by linarith); linarith
    · have := hlt hσ ⟨hμ0.le, hμ1.le⟩ (show σ ≤ μ by linarith); linarith
    · have := hmono ⟨hμ0.le, hμ1.le⟩ hσ (show μ < σ by linarith); linarith
    · have := hmono hσ ⟨hμ0.le, hμ1.le⟩ (show σ < μ by linarith); linarith
    · have := hlt ⟨hμ0.le, hμ1.le⟩ hσ (show μ ≤ σ by linarith); linarith
  have hS0 : ∀ {t : ℝ}, t ≤ 1 / 3 → smoothStep (1 / 3) (2 / 3) t = 0 := fun ht =>
    smoothStep_of_le (by norm_num) ht
  have hS1 : ∀ {t : ℝ}, 2 / 3 ≤ t → smoothStep (1 / 3) (2 / 3) t = 1 := fun ht =>
    smoothStep_of_ge (by norm_num) ht
  have hnear : ∀ {s : ℝ}, -(5 / 3) ≤ s →
      (modelLeft top y₀ s).1 = 1 / 4 + smoothStep (1 / 3) (2 / 3) s / 2 := fun hs => by
    simp only [modelLeft]
    rw [hS0 (show -(1 / 2) - _ / 2 ≤ 1 / 3 by linarith), mul_zero, add_zero]
  have hdl : ∀ σ, deriv ((bentModel D top r₀ r₁ ψ).curve r₀) σ =
      (-(13 / 3) * (outward top * deriv ψ σ)) • deriv (modelLeft top y₀) (s' σ) := fun σ => by
    rw [hl]
    exact (((contDiff_modelLeft top y₀).differentiable (by simp) _).hasDerivAt.scomp σ
      (hsd σ)).deriv
  have hdT : ∀ s, (deriv (modelLeft top y₀) s).2 = -(outward top * (deriv arcHeight s / 4)) :=
    fun s => by
      have hh := (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt s
        ((contDiff_modelLeft top y₀).differentiable (by simp) s).hasDerivAt
      exact hh.unique ((((contDiff_arcHeight.differentiable (by simp) s).hasDerivAt.div_const
        4).const_add (3 / 4)).const_mul (outward top) |>.const_sub (level top))
  have hdR : ∀ σ, (deriv (modelRight top y₁) σ).2 = 7 / 12 := fun σ => by
    have hh := (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt σ
      ((contDiff_modelRight top y₁).differentiable (by simp) σ).hasDerivAt
    exact (hh.unique ((((hasDerivAt_id' σ).const_mul (7 / 12)).add_const
      (if top then (5 : ℝ) / 12 else 0)))).trans (mul_one _)
  have hconv : ∀ {a b t : ℝ}, a ∈ Ioo (0 : ℝ) 1 → b ∈ Ioo (0 : ℝ) 1 →
      a + (b - a) * smoothStep (1 / 3) (2 / 3) t ∈ Ioo (0 : ℝ) 1 := fun ha hb =>
    convex_Ioo (0 : ℝ) 1 ha hb (sub_nonneg.2 (smoothStep_le_one _ _ _))
      (smoothStep_nonneg _ _ _) (by ring) |> fun e => by
        convert e using 1; simp only [smul_eq_mul]; ring
  have hquarter : (1 / 4 : ℝ) ∈ Ioo (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  refine
  { contDiff := fun r => ?_
    contDiff_across := fun _ => contDiff_const.add (contDiff_fst.div_const _)
    across_increases := fun q _ => ?_
    high_pos := by norm_num [bentModel]
    square_mem := fun q hq => ?_
    ends := fun r => ?_
    vertical := fun r => ?_
    mem := fun r σ hσ hne => ?_
    attached₀ := ?_
    attached₁ := ?_
    turns := fun σ hσ hne => ?_
    across_turn := ?_
    rises₁ := fun σ _ => by rw [hr, hdR]; norm_num
    sides_order := fun σ hσ τ hτ hl' hr' e => ?_
    ribbons_order := fun σ hσ τ hτ hl' e => ?_
    square_order := fun σ hσ q hq hl' e => ?_ }
  · rcases h.ribbon_eq r with rfl | rfl
    · rw [hl]
      exact (contDiff_modelLeft top y₀).comp (contDiff_const.sub (contDiff_const.mul
        (by cases top <;> simp <;> [exact contDiff_const.sub hψ; exact hψ])))
    · rw [hr]
      exact contDiff_modelRight top y₁
  · have hd : HasFDerivAt ((bentModel D top r₀ r₁ ψ).across c) _ q :=
      ((hasFDerivAt_fst (𝕜 := ℝ) (p := q)).mul_const (4⁻¹ : ℝ)).const_add (5 / 8)
    rw [hd.fderiv]
    norm_num
  · obtain ⟨⟨a, a'⟩, b, b'⟩ := hq
    cases top <;> simp only [PlanarCurves.square, bentModel, openSquare, mem_prod, mem_Ioo,
      if_true, if_false, Bool.false_eq_true] <;>
      refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> linarith
  · rcases h.ribbon_eq r with rfl | rfl
    · rw [hl]
      simp only [modelLeft, hsfree, arcHeight_of_le (show (-3 : ℝ) ≤ 1 / 3 by norm_num),
        hS0 (show (-3 : ℝ) ≤ 1 / 3 by norm_num),
        hS1 (show 2 / 3 ≤ -(1 / 2) - (-3 : ℝ) / 2 by norm_num)]
      exact Prod.ext (by simp [hy₀]) (by ring)
    · rw [hr]
      have ht : outward top * (2 * modelHeight top (level top) - 1) = 1 := by
        cases top <;> norm_num [modelHeight, outward, level]
      simp only [modelRight, ht, hS1 (show (2 / 3 : ℝ) ≤ 1 by norm_num)]
      refine Prod.ext (by simp [hy₁]) ?_
      cases top <;> norm_num [modelHeight, level]
  · rcases h.ribbon_eq r with rfl | rfl
    · filter_upwards [nhdsWithin_le_nhds (((hsd _).continuousAt).eventually_lt continuousAt_const
        (show s' (level top) < -(7 / 3) by rw [hsfree]; norm_num))] with σ hσ
      rw [hl]
      simp only [modelLeft, hS0 (show s' σ ≤ 1 / 3 by linarith),
        hS1 (show 2 / 3 ≤ -(1 / 2) - s' σ / 2 by linarith), hy₀]
      ring
    · have ht : (2 / 3 : ℝ) < outward top * (2 * modelHeight top (level top) - 1) := by
        cases top <;> norm_num [modelHeight, outward, level]
      filter_upwards [nhdsWithin_le_nhds (continuousAt_const.eventually_lt
        (by unfold modelHeight; fun_prop : ContinuousAt
          (fun σ => outward top * (2 * modelHeight top σ - 1)) (level top)) ht)] with σ hσ
      rw [hr]
      simp only [modelRight, hS1 hσ.le, hy₁]
      ring
  · rcases h.ribbon_eq r with rfl | rfl
    · rw [hl]
      obtain ⟨a, b⟩ := hsm σ hσ
      have ha : -3 < s' σ := lt_of_le_of_ne a fun e => hne <| by
        have hψσ : ψ σ = ψ (level top) := by
          rw [← hsfree, hs'] at e
          cases top <;> simp [modelParam] at e <;> linarith
        exact hmono.injOn hσ (level_mem_Icc top) hψσ
      refine ⟨?_, ?_⟩
      · rcases le_or_gt (-(5 / 3)) (s' σ) with h1 | h1
        · show (modelLeft top y₀ (s' σ)).1 ∈ _
          rw [hnear h1]
          constructor <;> linarith [smoothStep_nonneg (1 / 3) (2 / 3) (s' σ),
            smoothStep_le_one (1 / 3) (2 / 3) (s' σ)]
        · simp only [modelLeft, hS0 (show s' σ ≤ 1 / 3 by linarith), zero_div, add_zero]
          exact hconv hquarter hm₀
      · have h1 : -3 < arcHeight (s' σ) := by
          rcases le_or_gt (-(1 / 3)) (s' σ) with h1 | h1
          · linarith [neg_third_le_arcHeight h1 b]
          · rwa [arcHeight_of_le (by linarith)]
        have h2 := arcHeight_le_half (s' σ)
        cases top <;> simp only [modelLeft, outward, level, if_true, if_false, Bool.false_eq_true,
          mem_Ioo] <;> constructor <;> linarith
    · rw [hr]
      refine ⟨hconv ⟨by norm_num, by norm_num⟩ hm₁, ?_⟩
      cases top <;> simp only [modelRight, modelHeight, level, if_true, if_false,
        Bool.false_eq_true, mem_Ioo] at hne ⊢
      · have := lt_of_le_of_ne hσ.1 (Ne.symm hne); constructor <;> linarith [hσ.2]
      · have := lt_of_le_of_ne hσ.2 hne; constructor <;> linarith [hσ.1]
  · rw [hl]
    simp only [modelLeft, hscoupon, arcHeight_of_ge (show (2 / 3 : ℝ) ≤ 4 / 3 by norm_num),
      hS0 (show -(1 / 2) - (4 / 3 : ℝ) / 2 ≤ 1 / 3 by norm_num),
      hS1 (show (2 / 3 : ℝ) ≤ 4 / 3 by norm_num)]
    cases top <;> simp [PlanarCurves.square, bentModel, level, outward] <;> norm_num
  · rw [hr]
    have ht : outward top * (2 * modelHeight top (level (!top)) - 1) = -(1 / 6) := by
      cases top <;> norm_num [modelHeight, outward, level]
    simp only [modelRight, ht, hS0 (show -(1 / 6 : ℝ) ≤ 1 / 3 by norm_num)]
    cases top <;> simp [PlanarCurves.square, bentModel, level, modelHeight] <;> norm_num
  · have hp := hψd σ hσ
    rw [hdl, Prod.smul_snd, hdT, smul_eq_mul]
    obtain ⟨hlt, hgt, -⟩ := hside σ hσ
    rcases lt_or_gt_of_ne (mul_ne_zero (by cases top <;> simp [outward] : outward top ≠ 0)
      (sub_ne_zero.2 hne)) with hs | hs
    · have := deriv_arcHeight_neg (hgt hs)
      cases top <;> simp only [outward, if_true, if_false, Bool.false_eq_true] at hs ⊢ <;>
        nlinarith [mul_pos hp (neg_pos.2 this)]
    · have := deriv_arcHeight_pos (hlt hs)
      cases top <;> simp only [outward, if_true, if_false, Bool.false_eq_true] at hs ⊢ <;>
        nlinarith [mul_pos hp this]
  · have hp := hψd μ ⟨hμ0.le, hμ1.le⟩
    have hsμ : s' μ = 1 / 2 := by
      rw [hs']; cases top <;> norm_num [modelParam, hψμ]
    have hd : (deriv (modelLeft top y₀) (1 / 2)).1 =
        deriv (smoothStep (1 / 3) (2 / 3)) (1 / 2) / 2 := by
      refine ((ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt (1 / 2 : ℝ)
        ((contDiff_modelLeft top y₀).differentiable (by simp) _).hasDerivAt).unique ?_
      refine ((((contDiff_smoothStep _ _).differentiable (by simp) _).hasDerivAt.div_const
        2).const_add (1 / 4)).congr_of_eventuallyEq ?_
      filter_upwards [Ioi_mem_nhds (show (-(5 / 3) : ℝ) < 1 / 2 by norm_num)] with s hs
      exact hnear (le_of_lt hs)
    rw [hdl, hsμ, Prod.smul_fst, hd, smul_eq_mul]
    have hm : 0 < deriv (smoothStep (1 / 3) (2 / 3)) (1 / 2) := by
      have := deriv_smoothStep_midpoint_pos (show (1 / 3 : ℝ) < 2 / 3 by norm_num)
      norm_num at this ⊢
      exact this
    cases top <;> simp only [outward, if_true, if_false, Bool.false_eq_true] <;>
      nlinarith [mul_pos hp hm]
  · rw [hl] at e ⊢
    have hs := (hside σ hσ).1 hl'
    have ht := (hside τ hτ).2.1 hr'
    have e2 : arcHeight (s' σ) = arcHeight (s' τ) := by
      cases top <;> simp only [modelLeft, outward, if_true, if_false, Bool.false_eq_true] at e <;>
        linarith
    have hτ' : -(1 / 3) ≤ arcHeight (s' τ) :=
      neg_third_le_arcHeight (by linarith) (hsm τ hτ).2
    have hσ' : -(1 / 3) ≤ s' σ := by
      by_contra hlt
      rw [arcHeight_of_le (by linarith)] at e2
      linarith
    rw [hnear (by linarith), hnear (by linarith)]
    linarith [smoothStep_third_lt_half hs, half_lt_smoothStep_third ht]
  · rw [hl, hr] at e ⊢
    have hs := (hside σ hσ).2.2 hl'
    have e2 : 3 / 4 + arcHeight (s' σ) / 4 = outward top * (level top - modelHeight top τ) := by
      cases top <;> simp only [modelLeft, modelRight, outward, level, if_true, if_false,
        Bool.false_eq_true] at e ⊢ <;> linarith
    have hs' : s' σ ≤ -(2 / 3) := by
      by_contra hlt
      have : -(2 / 3) < arcHeight (s' σ) := by
        rcases le_or_gt (-(1 / 3)) (s' σ) with h1 | h1
        · linarith [neg_third_le_arcHeight h1 (hsm σ hσ).2]
        · rw [arcHeight_of_le (by linarith)]; linarith
      cases top <;> simp only [modelHeight, outward, level, if_true, if_false,
        Bool.false_eq_true] at e2 <;> linarith [hτ.1, hτ.2]
    rw [arcHeight_of_le (by linarith)] at e2
    have ht : outward top * (2 * modelHeight top τ - 1) = -(1 / 2) - s' σ / 2 := by
      cases top <;> simp only [modelHeight, outward, level, if_true, if_false,
        Bool.false_eq_true] at e2 ⊢ <;> linarith
    simp only [modelLeft, modelRight, hS0 (show s' σ ≤ 1 / 3 by linarith), ht]
    have a := smoothStep_nonneg (1 / 3) (2 / 3) (-(1 / 2) - s' σ / 2)
    have b := smoothStep_le_one (1 / 3) (2 / 3) (-(1 / 2) - s' σ / 2)
    rcases a.eq_or_lt with h0 | h0
    · rw [← h0]; linarith
    · nlinarith [mul_pos h0 (sub_pos.2 hy)]
  · rw [hl] at e ⊢
    have hs := (hside σ hσ).2.2 hl'
    obtain ⟨⟨a, a'⟩, b, b'⟩ := hq
    have e2 : arcHeight (s' σ) ∈ Icc (-(2 / 3) : ℝ) (-(1 / 3)) := by
      cases top <;> simp only [modelLeft, bentModel, PlanarCurves.square, outward, level,
        if_true, if_false, Bool.false_eq_true] at e <;> constructor <;> linarith
    have h1 : s' σ ≤ 0 := by
      by_contra hlt
      linarith [arcHeight_pos (s := s' σ) ⟨by linarith, by linarith⟩, e2.2]
    rw [arcHeight_of_le (by linarith)] at e2
    rw [hnear (by linarith [e2.1]), hS0 (by linarith)]
    show _ < 5 / 8 + q.1 / 4
    linarith

end IsBentCoupon

end BordismPresentation.ModularFunctor

end
