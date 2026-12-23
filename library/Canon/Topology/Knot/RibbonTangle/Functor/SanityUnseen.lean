import Canon.Topology.Knot.RibbonTangle.Functor
import Canon.Topology.Knot.RibbonTangle.Functor.SanityCupCap
import Canon.Topology.Knot.RibbonTangle.Functor.SanityCrossing
import Canon.Topology.Knot.RibbonTangle.Functor.SanityTwist

/-!
# Proofs of sanity tests for the standard generators of ribbon tangles

Sections 1 to 5 contain 37 test statements, each proved
here against `IsStdCup`, `IsStdCap`, `IsStdCrossing` and `IsStdTwist`.

These are checks of definitions only; no theorem of the library is stated or proved. The helper
lemmas (section `Aux`) are computations of the formulas at particular points and facts about the
ends of an arbitrary ribbon tangle. Section 6 contains further tests.

Original citation: Turaev, Quantum Invariants of Knots and 3-Manifolds.
See more: Brochier, Virtual tangles and fiber functors, arXiv:1602.03080, Definition 1.2; Theorem 1.3
(after Reshetikhin and Turaev, 1990).
-/

open Set Topology
open scoped unitInterval

noncomputable section

universe w

namespace RibbonTangle.SanityBlind

variable {Lab : Type w}

/-! ## Aux: computations used by the proofs (no definitions are introduced) -/

section Aux

/-- Two standard ends with the same direction and transverse parameter are equal only if they
have the same slot and the same height. -/
theorem ribbonEnd_inj_aux {k k' : ℕ} {u : Bool} {z z' : ℝ} {s : I}
    (e : ribbonEnd k u z s = ribbonEnd k' u z' s) : k = k' ∧ z = z' := by
  simp only [ribbonEnd, Prod.mk.injEq] at e
  obtain ⟨e1, -, e3⟩ := e
  exact ⟨by exact_mod_cast (by linarith : (k : ℝ) = k'), e3⟩

/-- If the end `e` of band `b` is the standard end `k₀` of the top level, then the slot of
`(b, e)` is the top slot `k₀`, and the target lists the colour of `b` and `e` there. -/
theorem end_top_aux (T : RibbonTangle Lab) (b : Fin T.bands) (e : Bool) (t : I)
    (ht : t = if e then 1 else 0) (k₀ : ℕ)
    (hv : ∀ s, T.toFun (.inl (b, t, s)) = ribbonEnd k₀ e 1 s) :
    ∃ k : Fin T.target.length, T.slot (b, e) = .inr k ∧ (k : ℕ) = k₀ ∧
      T.target[k] = (T.label (.inl b), e) := by
  have hs := T.slot_spec b e
  subst ht
  rcases hsl : T.slot (b, e) with k | k
  · rw [hsl] at hs
    obtain ⟨-, h2⟩ := hs
    have e2 := congrArg (fun q => q.2.2) ((h2 0).symm.trans (hv 0))
    simp [ribbonEnd] at e2
  · rw [hsl] at hs
    obtain ⟨h1, h2⟩ := hs
    exact ⟨k, rfl, (ribbonEnd_inj_aux ((h2 0).symm.trans (hv 0))).1, h1⟩

/-- If the end `e` of band `b` is the standard end `k₀` of the bottom level, then the slot of
`(b, e)` is the bottom slot `k₀`, and the source lists the colour of `b` and `!e` there. -/
theorem end_bot_aux (T : RibbonTangle Lab) (b : Fin T.bands) (e : Bool) (t : I)
    (ht : t = if e then 1 else 0) (k₀ : ℕ)
    (hv : ∀ s, T.toFun (.inl (b, t, s)) = ribbonEnd k₀ (!e) 0 s) :
    ∃ k : Fin T.source.length, T.slot (b, e) = .inl k ∧ (k : ℕ) = k₀ ∧
      T.source[k] = (T.label (.inl b), !e) := by
  have hs := T.slot_spec b e
  subst ht
  rcases hsl : T.slot (b, e) with k | k
  · rw [hsl] at hs
    obtain ⟨h1, h2⟩ := hs
    exact ⟨k, rfl, (ribbonEnd_inj_aux ((h2 0).symm.trans (hv 0))).1, h1⟩
  · rw [hsl] at hs
    obtain ⟨-, h2⟩ := hs
    have e2 := congrArg (fun q => q.2.2) ((h2 0).symm.trans (hv 0))
    simp [ribbonEnd] at e2

/-- Each band has two ends, each end sits in exactly one slot. -/
theorem card_ends_aux (T : RibbonTangle Lab) :
    T.bands * 2 = T.source.length + T.target.length := by
  have := Fintype.card_congr T.slot
  simpa using this

/-! ### Values of the formulas at the ends -/

theorem cup_val0_aux (s : I) : stdCupPoint (0, s) = ribbonEnd 0 false 1 s := by
  rw [CupCap.stdCupPoint_eq, CupCap.cupExt_left _ (by simp)]
  simp [ribbonEnd, stdOffset]
  ring

theorem cup_val1_aux (s : I) : stdCupPoint (1, s) = ribbonEnd 1 true 1 s := by
  rw [CupCap.stdCupPoint_eq, CupCap.cupExt_right _ (by norm_num)]
  simp [ribbonEnd, stdOffset]

theorem cap_val0_aux (s : I) : stdCapPoint (0, s) = ribbonEnd 0 true 0 s := by
  rw [CupCap.stdCapPoint_eq, CupCap.capExt_left _ (by simp)]
  simp [ribbonEnd, stdOffset]

theorem cap_val1_aux (s : I) : stdCapPoint (1, s) = ribbonEnd 1 false 0 s := by
  rw [CupCap.stdCapPoint_eq, CupCap.capExt_right _ (by norm_num)]
  simp [ribbonEnd, stdOffset]
  ring

theorem twist_val0_aux (s : I) : stdTwistPoint (0, s) = ribbonEnd 0 true 0 s := by
  have h : Real.smoothTransition (3 * ((0 : I) : ℝ) - 1) = 0 :=
    Real.smoothTransition.zero_of_nonpos (by simp)
  simp only [stdTwistPoint, h, ribbonEnd]
  simp

theorem twist_val1_aux (s : I) : stdTwistPoint (1, s) = ribbonEnd 0 true 1 s := by
  have h : Real.smoothTransition (3 * ((1 : I) : ℝ) - 1) = 1 :=
    Real.smoothTransition.one_of_one_le (by norm_num)
  simp only [stdTwistPoint, h, ribbonEnd]
  simp

/-- The edge `s = 1` of the standard twist at core parameter `t`. -/
theorem twist_edge_aux (t : I) :
    stdTwistPoint (t, 1) =
      (Real.cos (2 * Real.pi * Real.smoothTransition (3 * (t : ℝ) - 1)) / 4,
        Real.sin (2 * Real.pi * Real.smoothTransition (3 * (t : ℝ) - 1)) / 4, (t : ℝ)) := by
  simp only [stdTwistPoint, Set.Icc.coe_one, Prod.mk.injEq]
  refine ⟨by ring, by ring, trivial⟩

/-! ### The angle `2π · Real.smoothTransition (3t - 1)` of the twist -/

theorem theta_nonneg_aux (x : ℝ) : 0 ≤ 2 * Real.pi * Real.smoothTransition (3 * x - 1) :=
  mul_nonneg (by positivity) (Real.smoothTransition.nonneg _)

theorem theta_le_aux (x : ℝ) :
    2 * Real.pi * Real.smoothTransition (3 * x - 1) ≤ 2 * Real.pi :=
  mul_le_of_le_one_right (by positivity) (Real.smoothTransition.le_one _)

theorem theta_mono_aux {x y : ℝ} (h : x ≤ y) :
    2 * Real.pi * Real.smoothTransition (3 * x - 1) ≤
      2 * Real.pi * Real.smoothTransition (3 * y - 1) :=
  mul_le_mul_of_nonneg_left (Real.smoothTransition.monotone (by linarith)) (by positivity)

theorem theta_continuous_aux :
    Continuous fun x : ℝ => 2 * Real.pi * Real.smoothTransition (3 * x - 1) :=
  continuous_const.mul (Real.smoothTransition.continuous.comp
    ((continuous_const.mul continuous_id).sub continuous_const))

theorem theta_zero_aux : 2 * Real.pi * Real.smoothTransition (3 * (0 : ℝ) - 1) = 0 := by
  rw [Real.smoothTransition.zero_of_nonpos (by norm_num), mul_zero]

theorem theta_one_aux : 2 * Real.pi * Real.smoothTransition (3 * (1 : ℝ) - 1) = 2 * Real.pi := by
  rw [Real.smoothTransition.one_of_one_le (by norm_num), mul_one]

theorem theta_half_aux {x : ℝ} (hx : x = 1 / 2) :
    2 * Real.pi * Real.smoothTransition (3 * x - 1) = Real.pi := by
  rw [hx, show (3 : ℝ) * (1 / 2) - 1 = 1 / 2 by norm_num, Real.smoothTransition_half]
  ring

/-! ### The crossing -/

theorem crossAngle_mem_aux (z : ℝ) : 0 ≤ stdCrossAngle z ∧ stdCrossAngle z ≤ Real.pi :=
  ⟨mul_nonneg Real.pi_pos.le (Real.smoothTransition.nonneg _),
    mul_le_of_le_one_right Real.pi_pos.le (Real.smoothTransition.le_one _)⟩

theorem sin_pos_of_abs_cos_aux {φ : ℝ} (h0 : 0 ≤ φ) (h1 : φ ≤ Real.pi)
    (hc : |Real.cos φ| ≤ 1 / 2) : 0 < Real.sin φ := by
  have hs := Real.sin_nonneg_of_nonneg_of_le_pi h0 h1
  have := Real.sin_sq_add_cos_sq φ
  rw [abs_le] at hc
  by_contra hn
  have h0' : Real.sin φ = 0 := le_antisymm (not_lt.mp hn) hs
  rw [h0'] at this
  nlinarith [hc.1, hc.2]

theorem cross_end0_aux (ε : Bool) (i : Fin 2) (d : Bool) (s : I) :
    stdCrossPoint ε i d (if d then 0 else 1, s) = ribbonEnd i d 0 s := by
  rw [CrossingSanity.stdCrossPoint_low _ _ _ _ (by cases d <;> simp [stdCrossHeight])]
  cases d <;> simp [ribbonEnd, stdCrossHeight]

theorem cross_end1_aux (ε : Bool) (i : Fin 2) (d : Bool) (s : I) :
    stdCrossPoint ε i d (if d then 1 else 0, s) = ribbonEnd i.rev d 1 s := by
  rw [CrossingSanity.stdCrossPoint_high _ _ _ _
    (by cases d <;> simp [stdCrossHeight] <;> norm_num)]
  cases d <;> simp [ribbonEnd, stdCrossHeight]

theorem cross_bands_aux (T : RibbonTangle Lab) (ε d₀ d₁ : Bool) (h : T.IsStdCrossing ε d₀ d₁)
    (b₀ b₁ : Fin T.bands) (h₀ : (b₀ : ℕ) = 0) (h₁ : (b₁ : ℕ) = 1) :
    (∀ p, T.toFun (.inl (b₀, p)) = stdCrossPoint ε 0 d₀ p) ∧
      ∀ p, T.toFun (.inl (b₁, p)) = stdCrossPoint ε 1 d₁ p := by
  obtain ⟨hb, -, hf⟩ := h
  have c0 : Fin.cast hb b₀ = 0 := Fin.ext h₀
  have c1 : Fin.cast hb b₁ = 1 := Fin.ext h₁
  exact ⟨fun p => by rw [hf, c0]; rfl, fun p => by rw [hf, c1]; rfl⟩

theorem crossing_ends_aux (T : RibbonTangle Lab) (ε d₀ d₁ : Bool) (h : T.IsStdCrossing ε d₀ d₁)
    (b₀ b₁ : Fin T.bands) (h₀ : (b₀ : ℕ) = 0) (h₁ : (b₁ : ℕ) = 1) (s : I) :
    T.toFun (.inl (b₀, if d₀ then 0 else 1, s)) = ribbonEnd 0 d₀ 0 s ∧
      T.toFun (.inl (b₀, if d₀ then 1 else 0, s)) = ribbonEnd 1 d₀ 1 s ∧
      T.toFun (.inl (b₁, if d₁ then 0 else 1, s)) = ribbonEnd 1 d₁ 0 s ∧
      T.toFun (.inl (b₁, if d₁ then 1 else 0, s)) = ribbonEnd 0 d₁ 1 s := by
  obtain ⟨e0, e1⟩ := cross_bands_aux T ε d₀ d₁ h b₀ b₁ h₀ h₁
  rw [e0, e0, e1, e1]
  exact ⟨cross_end0_aux ε 0 d₀ s, cross_end1_aux ε 0 d₀ s, cross_end0_aux ε 1 d₁ s,
    cross_end1_aux ε 1 d₁ s⟩

end Aux


/-! ## 1. Not vacuous: the hypotheses of the fields of `RibbonTangleFunctor` can be met -/

/-- Some ribbon tangle with the ends of `map_cup` passes `IsStdCup`, for any label. Excludes every
cup formula that is not smooth with injective derivative or not straight near its ends. -/
theorem cup_exists (a : Lab) :
    ∃ T : RibbonTangle Lab, T.source = [] ∧ T.target = [(a, false), (a, true)] ∧ T.IsStdCup := by
  exact CupCap.exists_isStdCup a

/-- Some ribbon tangle with the ends of `map_cap` passes `IsStdCap`, for any label. Excludes every
cap formula that is not smooth with injective derivative or not straight near its ends. -/
theorem cap_exists (a : Lab) :
    ∃ T : RibbonTangle Lab, T.source = [(a, true), (a, false)] ∧ T.target = [] ∧ T.IsStdCap := by
  exact CupCap.exists_isStdCap a

/-- For each of the 8 choices of `ε d₀ d₁` and any labels, some ribbon tangle with the ends of
`map_crossing` passes `IsStdCrossing ε d₀ d₁`. Excludes non-smooth or non-straight crossings, and
crossings whose downward strands are parametrised the wrong way. -/
theorem crossing_exists (ε d₀ d₁ : Bool) (a b : Lab) :
    ∃ T : RibbonTangle Lab, T.source = [(a, d₀), (b, d₁)] ∧ T.target = [(b, d₁), (a, d₀)] ∧
      T.IsStdCrossing ε d₀ d₁ := by
  exact CrossingSanity.exists_isStdCrossing a b ε d₀ d₁

/-- Some ribbon tangle with the ends of `map_twist` passes `IsStdTwist`, for any label. Excludes
non-smooth twists and twists by an odd number of half turns (whose top end is reversed). -/
theorem twist_exists (a : Lab) :
    ∃ T : RibbonTangle Lab, T.source = [(a, true)] ∧ T.target = [(a, true)] ∧ T.IsStdTwist := by
  exact TwistSanity.exists_isStdTwist a

/-! ## 2. Not everything: what passing a test forces on the ends and components -/

/-- A plain tangle (here: some tangle) passes none of the four tests, so none of them is
`True`. Excludes a "repair" that weakens a test to something every tangle meets. -/
theorem exists_passes_none :
    ∃ T : RibbonTangle Lab, ¬T.IsStdCup ∧ ¬T.IsStdCap ∧
      (∀ ε d₀ d₁ : Bool, ¬T.IsStdCrossing ε d₀ d₁) ∧ ¬T.IsStdTwist := by
  -- the empty tangle: no band, no annulus, no end (it needs no colour, so `Lab` may be empty)
  refine ⟨RibbonTangle.mk [] [] 0 0 ⟨fun _ => 0, continuous_const⟩
      (Topology.IsEmbedding.of_subsingleton _) (fun b => b.elim0) (fun j => j.elim0)
      (fun c => c.elim (fun b => b.elim0) (fun j => j.elim0))
      (Equiv.equivOfIsEmpty (Fin 0 × Bool) (Fin 0 ⊕ Fin 0))
      (fun b => b.elim0) (fun x => isEmptyElim x) (fun x => isEmptyElim x)
      ⟨1, one_pos, fun b => b.elim0, fun x => isEmptyElim x⟩,
    fun h => absurd h.1 (by simp), fun h => absurd h.1 (by simp),
    fun _ _ _ h => absurd h.1 (by simp), fun h => absurd h.1 (by simp)⟩

/-- A standard cup has one band, no annulus, no bottom end, and top ends `(a, down), (a, up)` in
slots 0 and 1, `a` its colour. Excludes cups with ends on the wrong level, slots or directions. -/
theorem cup_shape (T : RibbonTangle Lab) (h : T.IsStdCup) (b : Fin T.bands) :
    T.bands = 1 ∧ T.annuli = 0 ∧ T.source = [] ∧
      T.target = [(T.label (.inl b), false), (T.label (.inl b), true)] := by
  obtain ⟨hb, ha, hf⟩ := h
  obtain ⟨k₀, -, hk₀, ht₀⟩ :=
    end_top_aux T b false 0 rfl 0 (fun s => by rw [hf]; exact cup_val0_aux s)
  obtain ⟨k₁, -, hk₁, ht₁⟩ :=
    end_top_aux T b true 1 rfl 1 (fun s => by rw [hf]; exact cup_val1_aux s)
  have hc := card_ends_aux T
  have hlt := k₁.isLt
  have hsrc : T.source.length = 0 := by rw [hb] at hc; omega
  have htgt : T.target.length = 2 := by rw [hb] at hc; omega
  refine ⟨hb, ha, List.eq_nil_of_length_eq_zero hsrc, ?_⟩
  apply List.ext_getElem (by simp [htgt])
  intro i h1 h2
  have : i < 2 := by simpa using h2
  interval_cases i
  · rcases k₀ with ⟨k, hk⟩; simp only at hk₀; subst hk₀; simpa using ht₀
  · rcases k₁ with ⟨k, hk⟩; simp only at hk₁; subst hk₁; simpa using ht₁

/-- A standard cap has one band, no annulus, no top end, and bottom ends `(a, up), (a, down)` in
slots 0 and 1. Excludes caps with ends on the wrong level, slots or directions. -/
theorem cap_shape (T : RibbonTangle Lab) (h : T.IsStdCap) (b : Fin T.bands) :
    T.bands = 1 ∧ T.annuli = 0 ∧ T.target = [] ∧
      T.source = [(T.label (.inl b), true), (T.label (.inl b), false)] := by
  obtain ⟨hb, ha, hf⟩ := h
  obtain ⟨k₀, -, hk₀, ht₀⟩ :=
    end_bot_aux T b false 0 rfl 0 (fun s => by rw [hf]; exact cap_val0_aux s)
  obtain ⟨k₁, -, hk₁, ht₁⟩ :=
    end_bot_aux T b true 1 rfl 1 (fun s => by rw [hf]; exact cap_val1_aux s)
  have hc := card_ends_aux T
  have hlt := k₁.isLt
  have htgt : T.target.length = 0 := by rw [hb] at hc; omega
  have hsrc : T.source.length = 2 := by rw [hb] at hc; omega
  refine ⟨hb, ha, List.eq_nil_of_length_eq_zero htgt, ?_⟩
  apply List.ext_getElem (by simp [hsrc])
  intro i h1 h2
  have : i < 2 := by simpa using h2
  interval_cases i
  · rcases k₀ with ⟨k, hk⟩; simp only at hk₀; subst hk₀; simpa using ht₀
  · rcases k₁ with ⟨k, hk⟩; simp only at hk₁; subst hk₁; simpa using ht₁

/-- A standard crossing has two bands and no annulus; band 0 runs from bottom slot 0 to top slot
1 and band 1 from bottom slot 1 to top slot 0, with directions `d₀`, `d₁`. Excludes crossings
that do not exchange the slots or that mismatch the directions. -/
theorem crossing_shape (T : RibbonTangle Lab) (ε d₀ d₁ : Bool) (h : T.IsStdCrossing ε d₀ d₁)
    (b₀ b₁ : Fin T.bands) (h₀ : (b₀ : ℕ) = 0) (h₁ : (b₁ : ℕ) = 1) :
    T.bands = 2 ∧ T.annuli = 0 ∧
      T.source = [(T.label (.inl b₀), d₀), (T.label (.inl b₁), d₁)] ∧
      T.target = [(T.label (.inl b₁), d₁), (T.label (.inl b₀), d₀)] := by
  have hb : T.bands = 2 := h.1
  have ha : T.annuli = 0 := h.2.1
  have E := crossing_ends_aux T ε d₀ d₁ h b₀ b₁ h₀ h₁
  obtain ⟨k₀, -, hk₀, ht₀⟩ := end_bot_aux T b₀ (!d₀) (if d₀ then 0 else 1) (by cases d₀ <;> rfl) 0
    (fun s => by rw [Bool.not_not]; exact (E s).1)
  obtain ⟨k₁, -, hk₁, ht₁⟩ := end_top_aux T b₀ d₀ (if d₀ then 1 else 0) rfl 1 (fun s => (E s).2.1)
  obtain ⟨k₂, -, hk₂, ht₂⟩ := end_bot_aux T b₁ (!d₁) (if d₁ then 0 else 1) (by cases d₁ <;> rfl) 1
    (fun s => by rw [Bool.not_not]; exact (E s).2.2.1)
  obtain ⟨k₃, -, hk₃, ht₃⟩ := end_top_aux T b₁ d₁ (if d₁ then 1 else 0) rfl 0 (fun s => (E s).2.2.2)
  have hc := card_ends_aux T
  have hl1 := k₁.isLt
  have hl2 := k₂.isLt
  have hsrc : T.source.length = 2 := by rw [hb] at hc; omega
  have htgt : T.target.length = 2 := by rw [hb] at hc; omega
  refine ⟨hb, ha, ?_, ?_⟩
  · apply List.ext_getElem (by simp [hsrc])
    intro i h1 h2
    have : i < 2 := by simpa using h2
    interval_cases i
    · rcases k₀ with ⟨k, hk⟩; simp only at hk₀; subst hk₀; simpa using ht₀
    · rcases k₂ with ⟨k, hk⟩; simp only at hk₂; subst hk₂; simpa using ht₂
  · apply List.ext_getElem (by simp [htgt])
    intro i h1 h2
    have : i < 2 := by simpa using h2
    interval_cases i
    · rcases k₃ with ⟨k, hk⟩; simp only at hk₃; subst hk₃; simpa using ht₃
    · rcases k₁ with ⟨k, hk⟩; simp only at hk₁; subst hk₁; simpa using ht₁

/-- A standard twist has one band, no annulus, and one upward end in slot 0 on each level.
Excludes twists by a half turn (top end reversed) and twists on the wrong slot. -/
theorem twist_shape (T : RibbonTangle Lab) (h : T.IsStdTwist) (b : Fin T.bands) :
    T.bands = 1 ∧ T.annuli = 0 ∧ T.source = [(T.label (.inl b), true)] ∧
      T.target = [(T.label (.inl b), true)] := by
  obtain ⟨hb, ha, hf⟩ := h
  obtain ⟨k₀, -, hk₀, ht₀⟩ :=
    end_bot_aux T b false 0 rfl 0 (fun s => by rw [hf]; exact twist_val0_aux s)
  obtain ⟨k₁, -, hk₁, ht₁⟩ :=
    end_top_aux T b true 1 rfl 0 (fun s => by rw [hf]; exact twist_val1_aux s)
  have hc := card_ends_aux T
  have hl0 := k₀.isLt
  have hl1 := k₁.isLt
  have hsrc : T.source.length = 1 := by rw [hb] at hc; omega
  have htgt : T.target.length = 1 := by rw [hb] at hc; omega
  refine ⟨hb, ha, ?_, ?_⟩
  · apply List.ext_getElem (by simp [hsrc])
    intro i h1 h2
    have : i < 1 := by simpa using h2
    interval_cases i
    rcases k₀ with ⟨k, hk⟩; simp only at hk₀; subst hk₀; simpa using ht₀
  · apply List.ext_getElem (by simp [htgt])
    intro i h1 h2
    have : i < 1 := by simpa using h2
    interval_cases i
    rcases k₁ with ⟨k, hk⟩; simp only at hk₁; subst hk₁; simpa using ht₁

/-! ## 3. The picture is the intended one -/

/-- The cup's band starts (`t = 0`) at top slot 0 pointing down and ends (`t = 1`) at top slot 1
pointing up. Excludes a cup run backwards or with its ends on the wrong slots. -/
theorem cup_ends (T : RibbonTangle Lab) (h : T.IsStdCup) (b : Fin T.bands) (s : I) :
    T.toFun (.inl (b, 0, s)) = ribbonEnd 0 false 1 s ∧
      T.toFun (.inl (b, 1, s)) = ribbonEnd 1 true 1 s := by
  rw [h.2.2, h.2.2]
  exact ⟨cup_val0_aux s, cup_val1_aux s⟩

/-- The cup's band stays in the plane `y = 0`. Part of the intended picture (a planar cup); excludes
cups whose band leaves the plane, e.g. with a twist or a kink in it. -/
theorem cup_planar (T : RibbonTangle Lab) (h : T.IsStdCup) (b : Fin T.bands) (p : I × I) :
    (T.toFun (.inl (b, p))).2.1 = 0 := by
  rw [h.2.2]
  rfl

/-- The cup lies below its ends: every interior point (`0 < t < 1`) is strictly between the
levels, and no point of the cup reaches the bottom level. Excludes a cup drawn as a cap. -/
theorem cup_below (T : RibbonTangle Lab) (h : T.IsStdCup) :
    (∀ (b : Fin T.bands) (t s : I), 0 < (t : ℝ) → (t : ℝ) < 1 →
      (T.toFun (.inl (b, t, s))).2.2 ∈ Ioo 0 1) ∧
    ∀ x, 0 < (T.toFun x).2.2 := by
  obtain ⟨hb, ha, hf⟩ := h
  refine ⟨fun b t s ht0 ht1 => ?_, fun x => ?_⟩
  · rw [hf, CupCap.stdCupPoint_eq]
    exact ⟨by linarith [CupCap.cupExt_height_ge (t := (t : ℝ)) s.2.1 s.2.2],
      CupCap.cupExt_height_lt_one ht0 ht1 s.2.1⟩
  · rcases x with ⟨b, p⟩ | ⟨j, _⟩
    · rw [hf, CupCap.stdCupPoint_eq]
      linarith [CupCap.cupExt_height_ge (t := (p.1 : ℝ)) p.2.2.1 p.2.2.2]
    · exact absurd j.isLt (by omega)

/-- The cap's band starts (`t = 0`) at bottom slot 0 pointing up and ends (`t = 1`) at bottom slot
1 pointing down. Excludes a cap run backwards or with its ends on the wrong slots or level. -/
theorem cap_ends (T : RibbonTangle Lab) (h : T.IsStdCap) (b : Fin T.bands) (s : I) :
    T.toFun (.inl (b, 0, s)) = ribbonEnd 0 true 0 s ∧
      T.toFun (.inl (b, 1, s)) = ribbonEnd 1 false 0 s := by
  rw [h.2.2, h.2.2]
  exact ⟨cap_val0_aux s, cap_val1_aux s⟩

/-- The cap's band stays in the plane `y = 0`. Part of the intended picture (a planar cap); excludes
caps whose band leaves the plane. -/
theorem cap_planar (T : RibbonTangle Lab) (h : T.IsStdCap) (b : Fin T.bands) (p : I × I) :
    (T.toFun (.inl (b, p))).2.1 = 0 := by
  rw [h.2.2]
  rfl

/-- The cap lies above its ends: every interior point is strictly between the levels, and no point
of the cap reaches the top level. Excludes a cap drawn as a cup. -/
theorem cap_above (T : RibbonTangle Lab) (h : T.IsStdCap) :
    (∀ (b : Fin T.bands) (t s : I), 0 < (t : ℝ) → (t : ℝ) < 1 →
      (T.toFun (.inl (b, t, s))).2.2 ∈ Ioo 0 1) ∧
    ∀ x, (T.toFun x).2.2 < 1 := by
  obtain ⟨hb, ha, hf⟩ := h
  refine ⟨fun b t s ht0 ht1 => ?_, fun x => ?_⟩
  · rw [hf, CupCap.stdCapPoint_eq, CupCap.capExt_apply]
    have h1 := CupCap.cupExt_height_ge (t := 1 - (t : ℝ)) (s := 1 - (s : ℝ))
      (by linarith [s.2.2]) (by linarith [s.2.1])
    have h2 := CupCap.cupExt_height_lt_one (t := 1 - (t : ℝ)) (s := 1 - (s : ℝ))
      (by linarith) (by linarith) (by linarith [s.2.2])
    exact ⟨by simp only; linarith, by simp only; linarith⟩
  · rcases x with ⟨b, p⟩ | ⟨j, _⟩
    · rw [hf, CupCap.stdCapPoint_eq, CupCap.capExt_apply]
      have h1 := CupCap.cupExt_height_ge (t := 1 - (p.1 : ℝ)) (s := 1 - (p.2 : ℝ))
        (by linarith [p.2.2.2]) (by linarith [p.2.2.1])
      simp only
      linarith
    · exact absurd j.isLt (by omega)

/-- The ends of the crossing: band 0 joins bottom slot 0 to top slot 1, band 1 joins bottom slot 1
to top slot 0, each run upwards in `t` if its direction is `true` and downwards otherwise.
Excludes crossings without exchange of slots and wrong parametrisations of downward strands. -/
theorem crossing_ends (T : RibbonTangle Lab) (ε d₀ d₁ : Bool) (h : T.IsStdCrossing ε d₀ d₁)
    (b₀ b₁ : Fin T.bands) (h₀ : (b₀ : ℕ) = 0) (h₁ : (b₁ : ℕ) = 1) (s : I) :
    T.toFun (.inl (b₀, if d₀ then 0 else 1, s)) = ribbonEnd 0 d₀ 0 s ∧
      T.toFun (.inl (b₀, if d₀ then 1 else 0, s)) = ribbonEnd 1 d₀ 1 s ∧
      T.toFun (.inl (b₁, if d₁ then 0 else 1, s)) = ribbonEnd 1 d₁ 0 s ∧
      T.toFun (.inl (b₁, if d₁ then 1 else 0, s)) = ribbonEnd 0 d₁ 1 s := by
  exact crossing_ends_aux T ε d₀ d₁ h b₀ b₁ h₀ h₁ s

/-- Over and under, independent of the formula: wherever the two bands meet in the projection to
the `xz`-plane, band 1 (from bottom slot 1) is in front (larger `y`) when `ε = true` and band 0 is
in front when `ε = false`. Excludes a crossing with the signs exchanged. -/
theorem crossing_over (T : RibbonTangle Lab) (ε d₀ d₁ : Bool) (h : T.IsStdCrossing ε d₀ d₁)
    (b₀ b₁ : Fin T.bands) (h₀ : (b₀ : ℕ) = 0) (h₁ : (b₁ : ℕ) = 1) (p q : I × I)
    (hx : (T.toFun (.inl (b₀, p))).1 = (T.toFun (.inl (b₁, q))).1)
    (hz : (T.toFun (.inl (b₀, p))).2.2 = (T.toFun (.inl (b₁, q))).2.2) :
    if ε then (T.toFun (.inl (b₀, p))).2.1 < (T.toFun (.inl (b₁, q))).2.1
    else (T.toFun (.inl (b₁, q))).2.1 < (T.toFun (.inl (b₀, p))).2.1 := by
  obtain ⟨e0, e1⟩ := cross_bands_aux T ε d₀ d₁ h b₀ b₁ h₀ h₁
  rw [e0, e1] at hx hz ⊢
  simp only [stdCrossPoint] at hx hz ⊢
  rw [← hz] at hx ⊢
  have A := CrossingSanity.abs_offset_le d₀ p.2
  have B := CrossingSanity.abs_offset_le d₁ q.2
  have hφ := crossAngle_mem_aux (stdCrossHeight d₀ (p.1 : ℝ))
  generalize stdCrossAngle (stdCrossHeight d₀ (p.1 : ℝ)) = φ at hx hφ ⊢
  generalize (if d₀ then (1 : ℝ) else -1) * ((p.2 : ℝ) - 1 / 2) / 2 = w₀ at hx A
  generalize (if d₁ then (1 : ℝ) else -1) * ((q.2 : ℝ) - 1 / 2) / 2 = w₁ at hx B
  rw [if_neg (show (1 : Fin 2) ≠ 0 by decide)] at hx
  simp only [↓reduceIte] at hx
  have hc : |Real.cos φ| ≤ 1 / 2 := by
    rw [abs_le] at A B ⊢
    constructor <;> linarith
  have hs := sin_pos_of_abs_cos_aux hφ.1 hφ.2 hc
  cases ε <;> simp <;> linarith

/-- At `t = 1/2` the two bands are on opposite sides of the plane `y = 0`: band 0 behind and band 1
in front when `ε = true`, the reverse when `ε = false`. DEPENDS ON A CHOICE: that `t = 1/2` lies in
the crossing region with both bands off the plane; `crossing_over` is the choice-free form. -/
theorem crossing_front_at_mid (T : RibbonTangle Lab) (ε d₀ d₁ : Bool)
    (h : T.IsStdCrossing ε d₀ d₁) (b₀ b₁ : Fin T.bands) (h₀ : (b₀ : ℕ) = 0) (h₁ : (b₁ : ℕ) = 1)
    (t s s' : I) (ht : (t : ℝ) = 1 / 2) :
    if ε then (T.toFun (.inl (b₀, t, s))).2.1 < 0 ∧ 0 < (T.toFun (.inl (b₁, t, s'))).2.1
    else 0 < (T.toFun (.inl (b₀, t, s))).2.1 ∧ (T.toFun (.inl (b₁, t, s'))).2.1 < 0 := by
  obtain ⟨e0, e1⟩ := cross_bands_aux T ε d₀ d₁ h b₀ b₁ h₀ h₁
  rw [e0, e1]
  have hh : ∀ d : Bool, stdCrossHeight d (t : ℝ) = 1 / 2 := by
    intro d; cases d <;> simp [stdCrossHeight, ht] <;> norm_num
  simp only [stdCrossPoint, hh, CrossingSanity.stdCrossAngle_half, Real.sin_pi_div_two]
  cases ε <;> norm_num

/-- The twist's band runs upwards from bottom slot 0 to top slot 0, with the standard upward end at
both levels. Excludes twists by an odd number of half turns and twists run downwards. -/
theorem twist_ends (T : RibbonTangle Lab) (h : T.IsStdTwist) (b : Fin T.bands) (s : I) :
    T.toFun (.inl (b, 0, s)) = ribbonEnd 0 true 0 s ∧
      T.toFun (.inl (b, 1, s)) = ribbonEnd 0 true 1 s := by
  rw [h.2.2, h.2.2]
  exact ⟨twist_val0_aux s, twist_val1_aux s⟩

/-- The core `s = 1/2` of the twist is the vertical segment over the origin (`x = y = 0`). Part of
the intended picture (rotation of the band about its core); excludes twists made by a curl. -/
theorem twist_core_vertical (T : RibbonTangle Lab) (h : T.IsStdTwist) (b : Fin T.bands)
    (t s : I) (hs : (s : ℝ) = 1 / 2) :
    (T.toFun (.inl (b, t, s))).1 = 0 ∧ (T.toFun (.inl (b, t, s))).2.1 = 0 := by
  rw [h.2.2]
  simp [stdTwistPoint, hs]

/-- The edge `s = 1` gets to the other side of the core (`x < 0`) somewhere. Choice-free; excludes a
"twist" that does not turn the band at all. -/
theorem twist_edge_goes_round (T : RibbonTangle Lab) (h : T.IsStdTwist) (b : Fin T.bands) :
    ∃ t : I, (T.toFun (.inl (b, t, 1))).1 < 0 := by
  refine ⟨⟨1 / 2, by norm_num, by norm_num⟩, ?_⟩
  rw [h.2.2, twist_edge_aux, theta_half_aux rfl, Real.cos_pi]
  norm_num

/-- At `t = 1/2` the band is turned by half a turn: the edge `s = 1` is on the other side of the
core (`x < 0`). DEPENDS ON A CHOICE: that the half turn is reached at `t = 1/2`;
`twist_edge_goes_round` is the choice-free form. Excludes a twist by a half turn. -/
theorem twist_half_turn_at_mid (T : RibbonTangle Lab) (h : T.IsStdTwist) (b : Fin T.bands)
    (t : I) (ht : (t : ℝ) = 1 / 2) :
    (T.toFun (.inl (b, t, 1))).1 < 0 := by
  rw [h.2.2, twist_edge_aux, theta_half_aux ht, Real.cos_pi]
  norm_num

/-- Sense of rotation, choice-free: the first time the edge `s = 1` leaves the half-space `x > 0` it
passes in front (`y > 0`), as for `(cos θ · w, sin θ · w, t)` with `θ` increasing. Excludes a twist
in the opposite sense. -/
theorem twist_sense_first (T : RibbonTangle Lab) (h : T.IsStdTwist) (b : Fin T.bands) (t : I)
    (hx : (T.toFun (.inl (b, t, 1))).1 ≤ 0)
    (hfirst : ∀ t' : I, t' < t → 0 < (T.toFun (.inl (b, t', 1))).1) :
    0 < (T.toFun (.inl (b, t, 1))).2.1 := by
  rw [h.2.2, twist_edge_aux] at hx ⊢
  simp only at hx ⊢
  have hf : ∀ t' : I, t' < t →
      0 < Real.cos (2 * Real.pi * Real.smoothTransition (3 * (t' : ℝ) - 1)) := by
    intro t' ht'
    have := hfirst t' ht'
    rw [h.2.2, twist_edge_aux] at this
    simp only at this
    linarith
  have hx' : Real.cos (2 * Real.pi * Real.smoothTransition (3 * (t : ℝ) - 1)) ≤ 0 := by linarith
  have h0 := theta_nonneg_aux (t : ℝ)
  have hge : Real.pi / 2 ≤ 2 * Real.pi * Real.smoothTransition (3 * (t : ℝ) - 1) := by
    by_contra hlt
    push Not at hlt
    have := Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], hlt⟩
    linarith
  obtain ⟨x, ⟨hx0, hxt⟩, hxv⟩ := intermediate_value_Icc t.2.1 theta_continuous_aux.continuousOn
    (show Real.pi / 2 ∈ Icc _ _ from ⟨theta_zero_aux.trans_le (by positivity), hge⟩)
  beta_reduce at hxv
  rcases lt_or_eq_of_le hxt with hlt | heq
  · have := hf ⟨x, hx0, hxt.trans t.2.2⟩ hlt
    rw [hxv, Real.cos_pi_div_two] at this
    exact absurd this (lt_irrefl 0)
  · rw [← heq, hxv, Real.sin_pi_div_two]
    norm_num

/-- Sense of rotation, choice-free: the last time the edge `s = 1` is in the half-space `x ≤ 0` it
is behind (`y < 0`), so it comes back round from behind. Excludes a twist in the opposite sense. -/
theorem twist_sense_last (T : RibbonTangle Lab) (h : T.IsStdTwist) (b : Fin T.bands) (t : I)
    (hx : (T.toFun (.inl (b, t, 1))).1 ≤ 0)
    (hlast : ∀ t' : I, t < t' → 0 < (T.toFun (.inl (b, t', 1))).1) :
    (T.toFun (.inl (b, t, 1))).2.1 < 0 := by
  rw [h.2.2, twist_edge_aux] at hx ⊢
  simp only at hx ⊢
  have hf : ∀ t' : I, t < t' →
      0 < Real.cos (2 * Real.pi * Real.smoothTransition (3 * (t' : ℝ) - 1)) := by
    intro t' ht'
    have := hlast t' ht'
    rw [h.2.2, twist_edge_aux] at this
    simp only at this
    linarith
  have hx' : Real.cos (2 * Real.pi * Real.smoothTransition (3 * (t : ℝ) - 1)) ≤ 0 := by linarith
  have h2 := theta_le_aux (t : ℝ)
  have hle : 2 * Real.pi * Real.smoothTransition (3 * (t : ℝ) - 1) ≤ Real.pi / 2 + Real.pi := by
    by_contra hlt
    push Not at hlt
    have := Real.cos_pos_of_mem_Ioo
      (x := 2 * Real.pi * Real.smoothTransition (3 * (t : ℝ) - 1) - 2 * Real.pi)
      ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
    rw [Real.cos_sub_two_pi] at this
    linarith
  obtain ⟨x, ⟨hxt, hx1⟩, hxv⟩ := intermediate_value_Icc t.2.2 theta_continuous_aux.continuousOn
    (show Real.pi / 2 + Real.pi ∈ Icc _ _ from
      ⟨hle, (by linarith [Real.pi_pos] : Real.pi / 2 + Real.pi ≤ 2 * Real.pi).trans_eq
        theta_one_aux.symm⟩)
  beta_reduce at hxv
  rcases lt_or_eq_of_le hxt with hlt | heq
  · have := hf ⟨x, t.2.1.trans hxt, hx1⟩ hlt
    rw [hxv, Real.cos_add_pi, Real.cos_pi_div_two] at this
    norm_num at this
  · rw [heq, hxv, Real.sin_add_pi, Real.sin_pi_div_two]
    norm_num

/-- Sense of rotation by halves: in the lower half (`t ≤ 1/2`) the edge `s = 1` is never behind and
in the upper half never in front. DEPENDS ON A CHOICE: monotone rotation with the half turn at `t =
1/2`. Excludes the opposite sense and twists by two or more full turns. -/
theorem twist_sense_halves (T : RibbonTangle Lab) (h : T.IsStdTwist) (b : Fin T.bands) (t : I) :
    ((t : ℝ) ≤ 1 / 2 → 0 ≤ (T.toFun (.inl (b, t, 1))).2.1) ∧
      (1 / 2 ≤ (t : ℝ) → (T.toFun (.inl (b, t, 1))).2.1 ≤ 0) := by
  rw [h.2.2, twist_edge_aux]
  simp only
  have h0 := theta_nonneg_aux (t : ℝ)
  have h2 := theta_le_aux (t : ℝ)
  have hhalf := theta_half_aux (x := (1 / 2 : ℝ)) rfl
  refine ⟨fun ht => ?_, fun ht => ?_⟩
  · have := theta_mono_aux ht
    rw [hhalf] at this
    have := Real.sin_nonneg_of_nonneg_of_le_pi h0 this
    positivity
  · have := theta_mono_aux ht
    rw [hhalf] at this
    have hs := Real.sin_nonneg_of_nonneg_of_le_pi
      (x := 2 * Real.pi * Real.smoothTransition (3 * (t : ℝ) - 1) - Real.pi)
      (by linarith) (by linarith)
    rw [Real.sin_sub_pi] at hs
    linarith

/-- One full turn only, choice-free: the edge `s = 1` never goes from behind (`y < 0`), across the
ray `y = 0, x > 0`, back to the front (`y > 0`). Excludes twists by two or more full turns. -/
theorem twist_single_turn (T : RibbonTangle Lab) (h : T.IsStdTwist) (b : Fin T.bands) :
    ¬∃ t₁ t₂ t₃ : I, t₁ < t₂ ∧ t₂ < t₃ ∧ (T.toFun (.inl (b, t₁, 1))).2.1 < 0 ∧
      (T.toFun (.inl (b, t₂, 1))).2.1 = 0 ∧ 0 < (T.toFun (.inl (b, t₂, 1))).1 ∧
      0 < (T.toFun (.inl (b, t₃, 1))).2.1 := by
  rintro ⟨t₁, t₂, t₃, h12, h23, hy1, hy2, -, hy3⟩
  rw [h.2.2, twist_edge_aux] at hy1 hy2 hy3
  simp only at hy1 hy2 hy3
  have m12 := theta_mono_aux (x := (t₁ : ℝ)) (y := t₂) h12.le
  have m23 := theta_mono_aux (x := (t₂ : ℝ)) (y := t₃) h23.le
  have n1 := theta_nonneg_aux (t₁ : ℝ)
  have l2 := theta_le_aux (t₂ : ℝ)
  have l3 := theta_le_aux (t₃ : ℝ)
  have g1 : Real.pi < 2 * Real.pi * Real.smoothTransition (3 * (t₁ : ℝ) - 1) := by
    by_contra hn
    push Not at hn
    have := Real.sin_nonneg_of_nonneg_of_le_pi n1 hn
    linarith
  have e2 : 2 * Real.pi * Real.smoothTransition (3 * (t₂ : ℝ) - 1) = 2 * Real.pi := by
    by_contra hn
    have hlt := lt_of_le_of_ne l2 hn
    have := Real.sin_pos_of_pos_of_lt_pi
      (x := 2 * Real.pi * Real.smoothTransition (3 * (t₂ : ℝ) - 1) - Real.pi)
      (by linarith) (by linarith)
    rw [Real.sin_sub_pi] at this
    linarith
  have e3 : 2 * Real.pi * Real.smoothTransition (3 * (t₃ : ℝ) - 1) = 2 * Real.pi := by linarith
  rw [e3, Real.sin_two_pi] at hy3
  linarith

/-! ## 4. Tells the generators apart -/

/-- No tangle is both a standard cup and a standard cap. Excludes a cap formula equal to the cup's.
-/
theorem not_cup_and_cap (T : RibbonTangle Lab) : ¬(T.IsStdCup ∧ T.IsStdCap) := by
  exact CupCap.not_isStdCup_and_isStdCap T

/-- No tangle is both a standard cup and a standard twist. Excludes degenerate formulas sharing
their values. -/
theorem not_cup_and_twist (T : RibbonTangle Lab) : ¬(T.IsStdCup ∧ T.IsStdTwist) := by
  rintro ⟨⟨hb, -, hcup⟩, ⟨-, -, htw⟩⟩
  let b : Fin T.bands := ⟨0, by omega⟩
  have e := (hcup b (0, 0)).symm.trans (htw b (0, 0))
  rw [cup_val0_aux, twist_val0_aux] at e
  have := congrArg (fun q => q.2.2) e
  simp [ribbonEnd] at this

/-- No tangle is both a standard cap and a standard twist. Excludes degenerate formulas sharing
their values. -/
theorem not_cap_and_twist (T : RibbonTangle Lab) : ¬(T.IsStdCap ∧ T.IsStdTwist) := by
  rintro ⟨⟨hb, -, hcap⟩, ⟨-, -, htw⟩⟩
  let b : Fin T.bands := ⟨0, by omega⟩
  have e := (hcap b (1, 0)).symm.trans (htw b (1, 0))
  rw [cap_val1_aux, twist_val1_aux] at e
  have := congrArg (fun q => q.2.2) e
  simp [ribbonEnd] at this

/-- A standard crossing is not a standard cup, cap or twist. Excludes a change of component count.
-/
theorem crossing_not_other (T : RibbonTangle Lab) (ε d₀ d₁ : Bool)
    (h : T.IsStdCrossing ε d₀ d₁) : ¬T.IsStdCup ∧ ¬T.IsStdCap ∧ ¬T.IsStdTwist := by
  obtain ⟨hb, -, -⟩ := h
  exact ⟨fun h' => by have := h'.1; omega, fun h' => by have := h'.1; omega,
    fun h' => by have := h'.1; omega⟩

/-- A crossing of sign `true` does not pass the test of sign `false` (same directions). Excludes a
crossing formula that ignores `ε`. -/
theorem crossing_sign_differs (T : RibbonTangle Lab) (d₀ d₁ : Bool)
    (h : T.IsStdCrossing true d₀ d₁) : ¬T.IsStdCrossing false d₀ d₁ := by
  exact CrossingSanity.not_isStdCrossing_false_of_true T d₀ d₁ h

/-- A tangle passes the crossing test for at most one choice of `ε d₀ d₁`. Excludes formulas that
ignore the sign or a direction. -/
theorem crossing_params_unique (T : RibbonTangle Lab) (ε d₀ d₁ ε' d₀' d₁' : Bool)
    (h : T.IsStdCrossing ε d₀ d₁) (h' : T.IsStdCrossing ε' d₀' d₁') :
    ε = ε' ∧ d₀ = d₀' ∧ d₁ = d₁' := by
  obtain ⟨hb, -, hf⟩ := h
  obtain ⟨hb', -, hf'⟩ := h'
  have E : ∀ (i : Fin 2) (p : I × I),
      stdCrossPoint ε i (![d₀, d₁] i) p = stdCrossPoint ε' i (![d₀', d₁'] i) p := by
    intro i p
    have e := (hf (Fin.cast hb.symm i) p).symm.trans (hf' (Fin.cast hb.symm i) p)
    have c : Fin.cast hb (Fin.cast hb.symm i) = i := Fin.ext rfl
    have c' : Fin.cast hb' (Fin.cast hb.symm i) = i := Fin.ext rfl
    rw [c] at e
    exact e
  have z0 := congrArg (fun q => q.2.2) (E 0 (0, 0))
  have z1 := congrArg (fun q => q.2.2) (E 1 (0, 0))
  have y0 := congrArg (fun q => q.2.1) (E 0 (⟨1 / 2, by norm_num, by norm_num⟩, 0))
  simp only [stdCrossPoint, stdCrossHeight, Matrix.cons_val_zero, Matrix.cons_val_one,
    Set.Icc.coe_zero] at z0 z1
  simp only [Matrix.cons_val_zero] at y0
  rw [CrossingSanity.stdCrossPoint_mid_y, CrossingSanity.stdCrossPoint_mid_y] at y0
  refine ⟨?_, ?_, ?_⟩
  · cases ε <;> cases ε' <;> simp at y0 <;> norm_num at y0 <;> rfl
  · cases d₀ <;> cases d₀' <;> simp at z0 <;> rfl
  · cases d₁ <;> cases d₁' <;> simp at z1 <;> rfl

/-- A tangle passing the twist test is not the straight upward strand over slot 0. Excludes a twist
formula with no rotation. -/
theorem twist_not_straight (T : RibbonTangle Lab) (h : T.IsStdTwist) :
    ¬∀ (b : Fin T.bands) (t s : I), T.toFun (.inl (b, t, s)) = ribbonEnd 0 true t s := by
  intro H
  have hb := h.1
  let b : Fin T.bands := ⟨0, by omega⟩
  have e := (H b ⟨1 / 2, by norm_num, by norm_num⟩ 1).symm.trans
    (h.2.2 b (⟨1 / 2, by norm_num, by norm_num⟩, 1))
  rw [twist_edge_aux, theta_half_aux rfl, Real.cos_pi] at e
  have := congrArg (fun q => q.1) e
  simp [ribbonEnd] at this
  norm_num at this

/-! ## 5. Determines the tangle -/

/-- Two standard cups have the same underlying map (one band, no annulus). Excludes a test that only
constrains part of the band. -/
theorem cup_unique (T T' : RibbonTangle Lab) (h : T.IsStdCup) (h' : T'.IsStdCup)
    (b : Fin T.bands) (b' : Fin T'.bands) (p : I × I) :
    T.toFun (.inl (b, p)) = T'.toFun (.inl (b', p)) := by
  rw [h.2.2, h'.2.2]

/-- Two standard caps have the same underlying map. Excludes a test that only constrains part of
the band. -/
theorem cap_unique (T T' : RibbonTangle Lab) (h : T.IsStdCap) (h' : T'.IsStdCap)
    (b : Fin T.bands) (b' : Fin T'.bands) (p : I × I) :
    T.toFun (.inl (b, p)) = T'.toFun (.inl (b', p)) := by
  rw [h.2.2, h'.2.2]

/-- Two crossings with the same `ε d₀ d₁` have the same underlying map, band by band. Excludes a
test that leaves part of a band free. -/
theorem crossing_unique (T T' : RibbonTangle Lab) (ε d₀ d₁ : Bool)
    (h : T.IsStdCrossing ε d₀ d₁) (h' : T'.IsStdCrossing ε d₀ d₁)
    (b : Fin T.bands) (b' : Fin T'.bands) (hb : (b : ℕ) = b') (p : I × I) :
    T.toFun (.inl (b, p)) = T'.toFun (.inl (b', p)) := by
  obtain ⟨hT, -, hf⟩ := h
  obtain ⟨hT', -, hf'⟩ := h'
  rw [hf, hf']
  have c : Fin.cast hT b = Fin.cast hT' b' := Fin.ext hb
  rw [c]

/-- Two standard twists have the same underlying map. Excludes a test that only constrains part of
the band. -/
theorem twist_unique (T T' : RibbonTangle Lab) (h : T.IsStdTwist) (h' : T'.IsStdTwist)
    (b : Fin T.bands) (b' : Fin T'.bands) (p : I × I) :
    T.toFun (.inl (b, p)) = T'.toFun (.inl (b', p)) := by
  rw [h.2.2, h'.2.2]

/-! ## 6. Further tests, not among the independently written ones -/

/-- The hypotheses of `crossing_over` are met: for every standard crossing, at
`p = q = (1/2, 1/2)` the two bands have the same `x` coordinate `1/2` and the same height `1/2`.
So `crossing_over` does not hold emptily. -/
theorem crossing_over_hyps_met (T : RibbonTangle Lab) (ε d₀ d₁ : Bool)
    (h : T.IsStdCrossing ε d₀ d₁) (b₀ b₁ : Fin T.bands) (h₀ : (b₀ : ℕ) = 0) (h₁ : (b₁ : ℕ) = 1) :
    (T.toFun (.inl (b₀, CrossingSanity.half, CrossingSanity.half))).1 =
        (T.toFun (.inl (b₁, CrossingSanity.half, CrossingSanity.half))).1 ∧
      (T.toFun (.inl (b₀, CrossingSanity.half, CrossingSanity.half))).2.2 =
        (T.toFun (.inl (b₁, CrossingSanity.half, CrossingSanity.half))).2.2 ∧
      (T.toFun (.inl (b₀, CrossingSanity.half, CrossingSanity.half))).1 = 1 / 2 ∧
      (T.toFun (.inl (b₀, CrossingSanity.half, CrossingSanity.half))).2.2 = 1 / 2 := by
  obtain ⟨e0, e1⟩ := cross_bands_aux T ε d₀ d₁ h b₀ b₁ h₀ h₁
  rw [e0, e1]
  obtain ⟨t1, t0, f1, f0⟩ := CrossingSanity.stdCrossPoint_mid_core d₀ d₁
  cases ε
  · rw [f1, f0]; norm_num
  · rw [t1, t0]; norm_num

end RibbonTangle.SanityBlind
