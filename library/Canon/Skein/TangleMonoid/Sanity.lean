/-
Tests for the stacking of boundary tangles.
-/
import Canon.Skein.TangleMonoid
import Canon.Lemmas.Skein.TangleEndOrder

/-!
# Tests for `Skein.StatedTangle.stack`

* Properties: the first tangle sits in the stack at the heights `exp h`, the second at the
  heights `-exp (-h)`, where `h` runs through its own heights; so the part of the stack at
  positive heights lies exactly over the first tangle and the part at negative heights exactly
  over the second, and the same holds for the ends with a given label.  Up to isotopy the stack
  depends only on the isotopy classes of the two tangles, it is associative, and the empty tangle
  is a unit; the product of the monoid of isotopy classes is the class of the stack.  The choice
  of the two height changes is harmless: the first tangle pushed along any increasing height
  change, united with the second pushed along any other whose values lie below those of the
  first, is isotopic to the stack.
* Real examples, in the half-plane with its boundary line as end locus, the tangles being given
  by explicit sets of points: the U-turn stacked above the empty tangle lies at positive heights,
  and stacked below it at negative heights.
* Things that fail: stacking is not commutative up to isotopy.  The stack of the U-turn with ends
  labelled `true` above the U-turn with ends labelled `false` is not isotopic to the stack in the
  other order.
-/

namespace Skein.TangleMonoidSanity

open scoped Manifold ContDiff
open Set

/-! ### Properties -/

section Properties

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {S : Type*} [TopologicalSpace S] [ChartedSpace H S] {X : Set S}
  {L : Type*}

/-- The first tangle sits in the stack at the heights `exp h`: a point `(x, h)` lies on the first
tangle exactly when `(x, exp h)` lies on the stack. -/
theorem mem_stack_exp (T₁ T₂ : StatedTangle I X L) (x : S) (h : ℝ) :
    (x, Real.exp h) ∈ (T₁.stack T₂).1.1 ↔ (x, h) ∈ T₁.1.1 := by
  constructor
  · rintro (⟨q, hq, e⟩ | ⟨q, hq, e⟩)
    · have e2 : Real.exp q.2 = Real.exp h := congrArg Prod.snd e
      have e1 : q.1 = x := congrArg Prod.fst e
      rw [← e1, ← Real.exp_injective e2]
      exact hq
    · have e2 : -Real.exp (-q.2) = Real.exp h := congrArg Prod.snd e
      linarith [Real.exp_pos h, Real.exp_pos (-q.2)]
  · exact fun hx => Or.inl ⟨(x, h), hx, rfl⟩

/-- The second tangle sits in the stack at the heights `-exp (-h)`: a point `(x, h)` lies on the
second tangle exactly when `(x, -exp (-h))` lies on the stack. -/
theorem mem_stack_neg_exp (T₁ T₂ : StatedTangle I X L) (x : S) (h : ℝ) :
    (x, -Real.exp (-h)) ∈ (T₁.stack T₂).1.1 ↔ (x, h) ∈ T₂.1.1 := by
  constructor
  · rintro (⟨q, hq, e⟩ | ⟨q, hq, e⟩)
    · have e2 : Real.exp q.2 = -Real.exp (-h) := congrArg Prod.snd e
      linarith [Real.exp_pos q.2, Real.exp_pos (-h)]
    · have e2 : -Real.exp (-q.2) = -Real.exp (-h) := congrArg Prod.snd e
      have e1 : q.1 = x := congrArg Prod.fst e
      have e3 : q.2 = h := neg_injective (Real.exp_injective (neg_injective e2))
      rw [← e1, ← e3]
      exact hq
  · exact fun hx => Or.inr ⟨(x, h), hx, rfl⟩

/-- The part of a stack at positive heights lies exactly over the first tangle, and the part at
negative heights exactly over the second; no point of a stack has height zero. -/
theorem stack_pos_neg (T₁ T₂ : StatedTangle I X L) :
    {x | ∃ h : ℝ, 0 < h ∧ (x, h) ∈ (T₁.stack T₂).1.1} = Prod.fst '' T₁.1.1 ∧
      {x | ∃ h : ℝ, h < 0 ∧ (x, h) ∈ (T₁.stack T₂).1.1} = Prod.fst '' T₂.1.1 ∧
      ∀ p ∈ (T₁.stack T₂).1.1, p.2 ≠ 0 := by
  refine ⟨?_, ?_, ?_⟩
  · ext x
    constructor
    · rintro ⟨h, hpos, ⟨q, hq, e⟩ | ⟨q, hq, e⟩⟩
      · exact ⟨q, hq, congrArg Prod.fst e⟩
      · have e2 : -Real.exp (-q.2) = h := congrArg Prod.snd e
        linarith [Real.exp_pos (-q.2)]
    · rintro ⟨q, hq, rfl⟩
      exact ⟨Real.exp q.2, Real.exp_pos _, Or.inl ⟨q, hq, rfl⟩⟩
  · ext x
    constructor
    · rintro ⟨h, hneg, ⟨q, hq, e⟩ | ⟨q, hq, e⟩⟩
      · have e2 : Real.exp q.2 = h := congrArg Prod.snd e
        linarith [Real.exp_pos q.2]
      · exact ⟨q, hq, congrArg Prod.fst e⟩
    · rintro ⟨q, hq, rfl⟩
      exact ⟨-Real.exp (-q.2), neg_lt_zero.2 (Real.exp_pos _), Or.inr ⟨q, hq, rfl⟩⟩
  · rintro p (⟨q, hq, rfl⟩ | ⟨q, hq, rfl⟩)
    · exact (Real.exp_pos q.2).ne'
    · exact (neg_lt_zero.2 (Real.exp_pos _)).ne

/-- The ends of a stack keep their labels: an end point `(x, h)` of the first tangle with the
label `l` gives the end point `(x, exp h)` of the stack with the label `l`, and an end point of
the second tangle the end point `(x, -exp (-h))`. -/
theorem mem_stack_ends (T₁ T₂ : StatedTangle I X L) (l : L) (x : S) (h : ℝ) :
    ((x, h) ∈ T₁.1.2 l → (x, Real.exp h) ∈ (T₁.stack T₂).1.2 l) ∧
      ((x, h) ∈ T₂.1.2 l → (x, -Real.exp (-h)) ∈ (T₁.stack T₂).1.2 l) :=
  ⟨fun hx => Or.inl ⟨(x, h), hx, rfl⟩, fun hx => Or.inr ⟨(x, h), hx, rfl⟩⟩

/-- Up to isotopy, the stack depends only on the isotopy classes of the two tangles. -/
theorem stack_isotopic {T₁ T₁' T₂ T₂' : StatedTangle I X L} (h₁ : T₁.IsotopicB T₁')
    (h₂ : T₂.IsotopicB T₂') :
    (T₁.stack T₂).IsotopicB (T₁'.stack T₂) ∧ (T₁.stack T₂).IsotopicB (T₁.stack T₂') :=
  ⟨StatedTangle.stack_isotopic_left T₂ h₁, StatedTangle.stack_isotopic_right T₁ h₂⟩

/-- Stacking is associative up to isotopy. -/
theorem stack_assoc (T₁ T₂ T₃ : StatedTangle I X L) :
    ((T₁.stack T₂).stack T₃).IsotopicB (T₁.stack (T₂.stack T₃)) :=
  StatedTangle.stack_assoc_isotopic T₁ T₂ T₃

/-- A tangle without points is a unit for stacking, up to isotopy, on both sides. -/
theorem stack_empty (T T₀ : StatedTangle I X L) (hT₀ : T₀.1.1 = ∅) :
    (T.stack T₀).IsotopicB T ∧ (T₀.stack T).IsotopicB T := by
  obtain rfl := StatedTangle.eq_empty_of_fst_eq_empty hT₀
  exact ⟨StatedTangle.stack_empty_isotopic T, StatedTangle.empty_stack_isotopic T⟩

/-- The choice of the two height changes is harmless.  Push the first tangle along any smooth
height change `g₁` with positive derivative and the second along any such `g₂` whose values lie
below those of `g₁`: a tangle whose points and labelled ends are the union of the two pushed
tangles is isotopic to the stack. -/
theorem isotopic_stack_of_layers (T₁ T₂ U : StatedTangle I X L) {g₁ g₂ : ℝ → ℝ}
    (hg₁ : ContDiff ℝ ∞ g₁) (hd₁ : ∀ t, 0 < deriv g₁ t) (hg₂ : ContDiff ℝ ∞ g₂)
    (hd₂ : ∀ t, 0 < deriv g₂ t) (hlt : ∀ s t, g₂ t < g₁ s)
    (hU : U.1.1 = Prod.map id g₁ '' T₁.1.1 ∪ Prod.map id g₂ '' T₂.1.1)
    (hU' : ∀ l, U.1.2 l = Prod.map id g₁ '' T₁.1.2 l ∪ Prod.map id g₂ '' T₂.1.2 l) :
    U.IsotopicB (T₁.stack T₂) := by
  obtain ⟨n₁, m₁, c₁, a₁, σ₁, ht₁, hB₁, he₁⟩ := T₁.2
  obtain ⟨n₂, m₂, c₂, a₂, σ₂, ht₂, hB₂, he₂⟩ := T₂.2
  let H₁ : ℝ → ℝ → ℝ := fun u t => (1 - u) * g₁ t + u * Height.up t
  let H₂ : ℝ → ℝ → ℝ := fun u t => (1 - u) * g₂ t + u * Height.down t
  have hH₁ : ContDiff ℝ ∞ fun q : ℝ × ℝ => H₁ q.1 q.2 :=
    ((contDiff_const.sub contDiff_fst).mul (hg₁.comp contDiff_snd)).add
      (contDiff_fst.mul (Height.contDiff_up.comp contDiff_snd))
  have hH₂ : ContDiff ℝ ∞ fun q : ℝ × ℝ => H₂ q.1 q.2 :=
    ((contDiff_const.sub contDiff_fst).mul (hg₂.comp contDiff_snd)).add
      (contDiff_fst.mul (Height.contDiff_down.comp contDiff_snd))
  have hsm : ∀ {Hf : ℝ → ℝ → ℝ}, ContDiff ℝ ∞ (fun q : ℝ × ℝ => Hf q.1 q.2) →
      ∀ u, ContDiff ℝ ∞ (Hf u) := fun hH u => hH.comp (contDiff_const.prodMk contDiff_id)
  have hder : ∀ {g k : ℝ → ℝ}, ContDiff ℝ ∞ g → ContDiff ℝ ∞ k → (∀ t, 0 < deriv g t) →
      (∀ t, 0 < deriv k t) → ∀ u ∈ Icc (0 : ℝ) 1, ∀ t,
        0 < deriv (fun t => (1 - u) * g t + u * k t) t := by
    intro g k hg hk hdg hdk u hu t
    have dg : DifferentiableAt ℝ g t := (hg.differentiable (by simp)).differentiableAt
    have dk : DifferentiableAt ℝ k t := (hk.differentiable (by simp)).differentiableAt
    have e : deriv (fun t => (1 - u) * g t + u * k t) t = (1 - u) * deriv g t + u * deriv k t := by
      rw [deriv_fun_add (dg.const_mul _) (dk.const_mul _), deriv_const_mul _ dg,
        deriv_const_mul _ dk]
    rw [e]
    rcases eq_or_lt_of_le hu.1 with h0 | h0
    · rw [← h0]
      simpa using hdg t
    · have := mul_nonneg (sub_nonneg.2 hu.2) (hdg t).le
      have := mul_pos h0 (hdk t)
      linarith
  have hsep : ∀ u ∈ Icc (0 : ℝ) 1, ∀ s t, H₁ u s ≠ H₂ u t := by
    intro u hu s t
    have h1 : (1 - u) * g₂ t ≤ (1 - u) * g₁ s :=
      mul_le_mul_of_nonneg_left (hlt s t).le (sub_nonneg.2 hu.2)
    have h3 : H₂ u t < H₁ u s := by
      rcases eq_or_lt_of_le hu.1 with h0 | h0
      · simp only [H₁, H₂, ← h0]
        simpa using hlt s t
      · have := mul_lt_mul_of_pos_left ((Height.down_neg t).trans (Height.up_pos s)) h0
        simp only [H₁, H₂]
        linarith
    exact h3.ne'
  refine ⟨n₁ + n₂, m₁ + m₂,
    fun u => Fin.append (fun i => Prod.map (id : S → S) (H₁ u) ∘ c₁ i)
      (fun i => Prod.map (id : S → S) (H₂ u) ∘ c₂ i),
    fun u => Fin.append (fun j => Prod.map (id : S → S) (H₁ u) ∘ a₁ j)
      (fun j => Prod.map (id : S → S) (H₂ u) ∘ a₂ j), Fin.append σ₁ σ₂,
    TangleStack.isSmoothBandDeformation_append
      (TangleStack.isSmoothBandDeformation_push
        (TangleStack.isSmoothBandDeformation_const ht₁.1) hH₁)
      (TangleStack.isSmoothBandDeformation_push
        (TangleStack.isSmoothBandDeformation_const ht₂.1) hH₂),
    fun u hu => TangleStack.isTangleParam_layers ht₁ ht₂ (hsm hH₁ u)
      (hder hg₁ Height.contDiff_up hd₁ Height.deriv_up_pos u hu) (hsm hH₂ u)
      (hder hg₂ Height.contDiff_down hd₂ Height.deriv_down_pos u hu)
      fun p _ q _ => hsep u hu p.2 q.2, ?_, ?_⟩
  · have e₁ : H₁ 0 = g₁ := funext fun t => by simp [H₁]
    have e₂ : H₂ 0 = g₂ := funext fun t => by simp [H₂]
    beta_reduce
    rw [e₁, e₂]
    refine Prod.ext ?_ (funext fun l => ?_)
    · simp only [TangleStack.bandSystemSet_append, TangleStack.bandSystemSet_comp]
      rw [hU, hB₁, hB₂]
    · simp only [TangleStack.bandEnds_append, TangleStack.bandEnds_comp]
      rw [hU' l, he₁, he₂]
  · have e₁ : H₁ 1 = Height.up := funext fun t => by simp [H₁]
    have e₂ : H₂ 1 = Height.down := funext fun t => by simp [H₂]
    beta_reduce
    rw [e₁, e₂]
    refine Prod.ext ?_ (funext fun l => ?_)
    · simp only [TangleStack.bandSystemSet_append, TangleStack.bandSystemSet_comp]
      simp only [StatedTangle.stack, hB₁, hB₂]
    · simp only [TangleStack.bandEnds_append, TangleStack.bandEnds_comp]
      simp only [StatedTangle.stack, he₁, he₂]

/-- The product of the monoid of isotopy classes is the class of the stack. -/
theorem mk_mul_mk (T₁ T₂ : StatedTangle I X L) (a b : StatedTangle.Class I X L)
    (ha : a = Quot.mk _ T₁) (hb : b = Quot.mk _ T₂) : a * b = Quot.mk _ (T₁.stack T₂) := by
  subst ha hb
  rfl

/-- When the end locus is connected, a stack with an end labelled `l` in the first tangle only
and an end labelled `l' ≠ l` in the second tangle only is not isotopic to the stack in the other
order: stacking is not commutative up to isotopy. -/
theorem not_isotopic_stack (hX : IsPreconnected X) {l l' : L} (hl : l ≠ l')
    (T₁ T₂ : StatedTangle I X L) (h₁ : (T₁.1.2 l).Nonempty) (h₁' : T₁.1.2 l' = ∅)
    (h₂ : T₂.1.2 l = ∅) (h₂' : (T₂.1.2 l').Nonempty) :
    ¬(T₁.stack T₂).IsotopicB (T₂.stack T₁) := fun h =>
  StatedTangle.not_hasEndAbove_stack h₂ h₂'
    ((h.hasEndAbove_iff hX hl).1 (StatedTangle.hasEndAbove_stack h₁ h₁'))

end Properties

/-! ### Examples in the half-plane -/

section Examples

/-- The band of half-width `r` standing vertically over the curve `t ↦ (t (1 - t), g t)`,
`0 ≤ t ≤ 1`, of the half-plane, at the heights `η t`: the curve leaves the boundary point
`(0, g 0)` at the height `η 0` and reaches the boundary point `(0, g 1)` at the height `η 1`. -/
def archBand (g η : ℝ → ℝ) (r : ℝ) : Set (EuclideanHalfSpace 2 × ℝ) :=
  {p | ∃ t ∈ Icc (0 : ℝ) 1, ∃ s ∈ Icc (-1 : ℝ) 1,
    p.1.val 0 = t * (1 - t) ∧ p.1.val 1 = g t ∧ p.2 = η t + r * s}

/-- The U-turn, the arc over the curve `t ↦ (t (1 - t), t)` from the boundary point `(0, 0)` at
height `0` to the boundary point `(0, 1)` at height `2`, stacked above the empty tangle lies at
positive heights, and stacked below the empty tangle it lies at negative heights. -/
theorem exists_stack_uTurn_empty :
    ∃ U T₀ : StatedTangle (𝓡∂ 2) ((𝓡∂ 2).boundary (EuclideanHalfSpace 2)) Unit,
      U.1.1 = archBand (fun t => t) (fun t => 0 + (2 - 0) * t) (1 / 2) ∧ T₀.1.1 = ∅ ∧
      (U.stack T₀).1.1.Nonempty ∧ (∀ p ∈ (U.stack T₀).1.1, 0 < p.2) ∧
      ∀ p ∈ (T₀.stack U).1.1, p.2 < 0 := by
  refine ⟨uTurnTangle 0 2 (by norm_num) () (), StatedTangle.empty _ _ _,
    MarkedHalfPlane.arcTangle_arch_fst _ () (), rfl, ?_, ?_, ?_⟩
  · obtain ⟨p, hp⟩ := arcTangle_snd_nonempty (isTangleParam_uTurn (h₀ := 0) (h₁ := 2)
      (by norm_num)) ()
    have hp' : p ∈ (uTurnTangle 0 2 (by norm_num) () ()).1.1 ∩
        ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)).boundary (EuclideanHalfSpace 2 × ℝ) := by
      rw [← StatedTangle.iUnion_ends_eq_inter_boundary]
      exact ⟨(), hp⟩
    exact ⟨_, Or.inl (mem_image_of_mem _ hp'.1)⟩
  · rintro p (⟨q, -, rfl⟩ | ⟨q, hq, rfl⟩)
    · exact Real.exp_pos _
    · exact absurd hq (notMem_empty q)
  · rintro p (⟨q, hq, rfl⟩ | ⟨q, -, rfl⟩)
    · exact absurd hq (notMem_empty q)
    · exact neg_lt_zero.2 (Real.exp_pos _)

/-- The stack of the U-turn with both ends labelled `true` above the U-turn with both ends
labelled `false` is not isotopic to the stack in the other order. -/
theorem exists_not_isotopic_stack_uTurn :
    ∃ T₁ T₂ : StatedTangle (𝓡∂ 2) ((𝓡∂ 2).boundary (EuclideanHalfSpace 2)) Bool,
      T₁.1.1 = archBand (fun t => t) (fun t => 0 + (2 - 0) * t) (1 / 2) ∧ T₁.1.2 false = ∅ ∧
      T₂.1.1 = archBand (fun t => t) (fun t => 0 + (2 - 0) * t) (1 / 2) ∧ T₂.1.2 true = ∅ ∧
      ¬(T₁.stack T₂).IsotopicB (T₂.stack T₁) :=
  ⟨uTurnTangle 0 2 (by norm_num) true true, uTurnTangle 0 2 (by norm_num) false false,
    MarkedHalfPlane.arcTangle_arch_fst _ true true, arcTangle_snd_eq_empty _ (by decide),
    MarkedHalfPlane.arcTangle_arch_fst _ false false, arcTangle_snd_eq_empty _ (by decide),
    not_isotopic_stack isPreconnected_boundary_halfPlane (by decide) _ _
      (arcTangle_snd_nonempty _ true) (arcTangle_snd_eq_empty _ (by decide))
      (arcTangle_snd_eq_empty _ (by decide)) (arcTangle_snd_nonempty _ false)⟩

end Examples

end Skein.TangleMonoidSanity
