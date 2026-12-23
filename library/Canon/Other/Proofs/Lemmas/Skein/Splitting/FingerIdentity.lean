import Canon.Other.Proofs.Lemmas.Skein.Splitting.FingerCurves
import Canon.Other.Proofs.Lemmas.Skein.Splitting.LoneCap
import Canon.Other.Proofs.Lemmas.Skein.Splitting.SlotPairExchange
import Canon.Other.Proofs.Lemmas.Skein.Splitting.SlotPairMove

/-!
# A finger across a cut

A finger pushed across a cut leaves two straight arms in one slot and a cap in the other, and
before the push there is a bend short of the edge and nothing in the other slot. Summed over the
signs at the two crossings with the cut, the arms and the cap have the value of the bend.

## Main results

* `Canon.Skein.Splitting.SlotPair.sum_finger`
-/

noncomputable section

open Set Filter Function
open scoped Manifold ContDiff Topology TensorProduct

namespace Canon.Skein.Splitting

open Bigon (StripCurve coordSet IsUShape graphCurve uCurve rightHeight strandCapY turnedArc turnedX
  loneCap)
open BigonSkeinAlgebra (capValue)

/-! ### The parts -/

/-- The arms with sign `a` at the higher and `b` at the lower end on the edge. -/
def armPart (bl bt : ℝ) (a b : ℤˣ) : Part :=
  Part.of (fun i : Fin 0 => i.elim0) (fingerArms bl bt) (if bt < bl then ![a, b] else ![b, a])
    ![1, 1]

/-- The arms as graphs of pair heights. -/
lemma fingerArms_eq (bl bt : ℝ) : fingerArms bl bt = fun i =>
    graphCurve (![fun _ => -(1 / 4), fun _ => 1 / 4] i)
      (![Bigon.pairChordHeight bl bl, Bigon.pairChordHeight bt bt] i) := by
  funext i
  fin_cases i <;> simp [fingerArms, graphCurve] <;> funext v <;> simp [Bigon.pairChordHeight]

/-- The cap of a finger with sign `a` at the higher and `b` at the lower end. -/
def capPart (x y : ℝ) (a b : ℤˣ) : Part :=
  Part.of (fun i : Fin 0 => i.elim0) (fun _ : Fin 1 => fingerCap x y)
    (fun _ => if y < x then a else b) fun _ => if y < x then b else a

/-- The bend that a finger replaces. -/
def bendPart (bl bt : ℝ) : Part :=
  Part.of (fun i : Fin 0 => i.elim0) (fun _ : Fin 1 => fingerBend bl bt) (fun _ => 1) fun _ => 1

/-- Nothing in a slot. -/
def emptyPart : Part :=
  Part.of (fun i : Fin 0 => i.elim0) (fun i : Fin 0 => i.elim0) (fun i => i.elim0) fun i => i.elim0

/-! ### Curves with one bend -/

variable {a σ e : ℝ} {ξ η ζ ξ' η' ζ' : ℝ → ℝ}

/-- A curve with one bend is a configuration in a slot if its ends on the edge have middle
heights. -/
lemma isSlotPart_uCurve (h : IsUShape a σ e ξ η ζ) (ha : a ∈ Ioo (0 : ℝ) 1) (he : e = 0 ∨ e = 1)
    (hζ : ζ (-1) ≠ ζ 1)
    (hmid : e = 0 → ζ (-1) ∈ Ioo (1 / 4 : ℝ) (3 / 4) ∧ ζ 1 ∈ Ioo (1 / 4 : ℝ) (3 / 4)) :
    IsSlotPart (fun i : Fin 0 => i.elim0) (fun _ : Fin 1 => uCurve ξ η ζ) := by
  refine ⟨Bigon.isStripTangle_single (h.isArc ha he hζ), fun i b hx => ?_⟩
  have e0 : e = 0 := by
    cases b <;> norm_num [uCurve, endTime, h.ends.1, h.ends.2] at hx <;> exact hx
  obtain ⟨h1, h2⟩ := hmid e0
  cases b <;> norm_num [uCurve, endTime]
  exacts [by norm_num at h1; exact h1, by norm_num at h2; exact h2]

/-- A height between two middle heights is a middle height. -/
lemma rightHeight_middle {x y v : ℝ} (hx : x ∈ Ioo (1 / 4 : ℝ) (3 / 4))
    (hy : y ∈ Ioo (1 / 4 : ℝ) (3 / 4)) (hv : |v| ≤ 1 / 4) :
    rightHeight x y v ∈ Ioo (1 / 4 : ℝ) (3 / 4) := by
  obtain ⟨h1, h2⟩ := abs_le.1 hv
  convert convex_Ioo (1 / 4 : ℝ) (3 / 4) hx hy (show 0 ≤ 1 / 2 - 2 * v by linarith)
    (show 0 ≤ 1 / 2 + 2 * v by linarith) (by ring) using 1
  simp only [rightHeight, smul_eq_mul]
  ring

lemma strandCapY_ends : strandCapY (-1) = -(1 / 4) ∧ strandCapY 1 = 1 / 4 := by
  norm_num [strandCapY, turnWidth_of_le, turnWidth_of_ge]

lemma isUShape_fingerCap {x y : ℝ} (hx : x ∈ Ioo (1 / 4 : ℝ) (3 / 4))
    (hy : y ∈ Ioo (1 / 4 : ℝ) (3 / 4)) :
    IsUShape (1 / 64) (-1) 0 (fun v => 1 / 2 - v ^ 2 / 2) strandCapY
      fun v => rightHeight x y (strandCapY v) := by
  have h := Bigon.isCap_strands.shape
  refine ⟨⟨by fun_prop, h.smooth.2.1, ?_⟩, by norm_num, fun s hs => ?_, fun s _ => ?_,
    h.deriv_nonneg, h.deriv_pos, fun s _ hs' => ?_⟩
  · exact contDiff_const.add (contDiff_const.mul h.smooth.2.1)
  · constructor <;> nlinarith [hs.1, hs.2, sq_nonneg s]
  · exact Ioo_subset_Ioo (by norm_num) (by norm_num)
      (rightHeight_middle hx hy (abs_turnWidth_le _))
  · have hd : deriv (fun v : ℝ => 1 / 2 - v ^ 2 / 2) s = -s :=
      ((((hasDerivAt_id' s).pow 2).div_const 2).const_sub (1 / 2)).deriv.trans (by simp)
    rw [hd]
    nlinarith [sq_abs s, abs_nonneg s]

/-! ### The bend, run through so as to end like a turnback -/

/-- Across the strip in the bend, near the ends as in a turnback. -/
def bendX (s : ℝ) : ℝ :=
  1 / 2 + s ^ 2 / 2 +
    Real.smoothTransition (8 * s ^ 2 - 6) * (turnedX s - (1 / 2 + s ^ 2 / 2))

lemma turnedX_of_half_le {s : ℝ} (h : 1 / 2 ≤ |s|) : turnedX s = 1 / 4 + 3 * |s| / 4 := by
  rw [turnedX, smoothingWidth_of_half_le_abs (by rw [abs_mul]; norm_num; linarith), abs_mul]
  norm_num
  ring

lemma bendX_of_sq_le {s : ℝ} (h : s ^ 2 ≤ 3 / 4) : bendX s = 1 / 2 + s ^ 2 / 2 := by
  rw [bendX, Real.smoothTransition.zero_of_nonpos (by linarith), zero_mul, add_zero]

lemma bendX_of_le_sq {s : ℝ} (h : 7 / 8 ≤ s ^ 2) : bendX s = turnedX s := by
  rw [bendX, Real.smoothTransition.one_of_one_le (by linarith)]
  ring

lemma bendX_neg (s : ℝ) : bendX (-s) = bendX s := by
  simp [bendX, turnedX, smoothingWidth]

lemma contDiff_bendX : ContDiff ℝ ∞ bendX := by
  have h := (Bigon.isTurn_smoothing (bl := 1 / 2) (bt := 1 / 2) (by norm_num)
    (by norm_num)).shape.smooth.1
  exact ContDiff.add (by fun_prop) ((Real.smoothTransition.contDiff.comp (by fun_prop)).mul
    (h.sub (by fun_prop)))

lemma isUShape_bend {bl bt : ℝ} (hl : bl ∈ Ioo (1 / 4 : ℝ) (3 / 4))
    (ht : bt ∈ Ioo (1 / 4 : ℝ) (3 / 4)) :
    IsUShape (1 / 192) 1 1 bendX strandCapY fun v => rightHeight bl bt (strandCapY v) := by
  have h := Bigon.isCap_strands.shape
  have hT := (Bigon.isTurn_smoothing (bl := 1 / 2) (bt := 1 / 2) (by norm_num) (by norm_num)).shape
  refine ⟨⟨contDiff_bendX, h.smooth.2.1, contDiff_const.add (contDiff_const.mul h.smooth.2.1)⟩,
    ⟨?_, ?_⟩, fun s hs => ?_, fun s _ => ?_, h.deriv_nonneg,
    fun s hs => h.deriv_pos s (hs.trans (by norm_num)), fun s hs hs' => ?_⟩
  · rw [bendX_of_le_sq (by norm_num), hT.ends.1]
  · rw [bendX_of_le_sq (by norm_num), hT.ends.2]
  · have hp : 1 / 2 + s ^ 2 / 2 ∈ Ioo (0 : ℝ) 1 := by
      constructor <;> nlinarith [hs.1, hs.2, sq_nonneg s]
    have h0 := Real.smoothTransition.nonneg (8 * s ^ 2 - 6)
    have h1 := Real.smoothTransition.le_one (8 * s ^ 2 - 6)
    convert convex_Ioo (0 : ℝ) 1 hp (hT.interior s hs) (sub_nonneg.2 h1) h0 (by ring) using 1
    simp only [bendX, smul_eq_mul]
    ring
  · exact Ioo_subset_Ioo (by norm_num) (by norm_num)
      (rightHeight_middle hl ht (abs_turnWidth_le _))
  · have hd : HasDerivAt bendX (s + (deriv Real.smoothTransition (8 * s ^ 2 - 6) * (16 * s) *
        (turnedX s - (1 / 2 + s ^ 2 / 2)) +
        Real.smoothTransition (8 * s ^ 2 - 6) * (deriv turnedX s - s))) s := by
      have hb : HasDerivAt (fun v : ℝ => 1 / 2 + v ^ 2 / 2) s s :=
        ((((hasDerivAt_id' s).pow 2).div_const 2).const_add (1 / 2)).congr_deriv (by simp)
      have hi : HasDerivAt (fun v : ℝ => 8 * v ^ 2 - 6) (16 * s) s :=
        ((((hasDerivAt_id' s).pow 2).const_mul 8).sub_const 6).congr_deriv (by simp; ring)
      exact hb.add ((((Real.smoothTransition.contDiff (n := 1)).differentiable (by simp) _
        |>.hasDerivAt.comp s hi)).mul
          ((hT.smooth.1.differentiable (by simp) s).hasDerivAt.sub hb))
    have hx := hT.deriv_side s hs hs'
    have hs0 : 0 < s ^ 2 := by nlinarith [sq_abs s, abs_nonneg s]
    rcases lt_or_ge (s ^ 2) (3 / 4) with hlt | hge
    · have he : bendX =ᶠ[𝓝 s] fun v => 1 / 2 + v ^ 2 / 2 := by
        filter_upwards [(isOpen_Iio.preimage (continuous_pow 2)).mem_nhds
          (show s ∈ (fun v : ℝ => v ^ 2) ⁻¹' Iio (3 / 4) from hlt)] with v hv
        exact bendX_of_sq_le (mem_Iio.1 hv).le
      have hb : HasDerivAt (fun v : ℝ => 1 / 2 + v ^ 2 / 2) s s :=
        ((((hasDerivAt_id' s).pow 2).div_const 2).const_add (1 / 2)).congr_deriv (by simp)
      rw [(hb.congr_of_eventuallyEq he).deriv]
      nlinarith
    · have hhalf : 1 / 2 ≤ |s| := by nlinarith [sq_abs s, abs_nonneg s]
      have hD : 0 ≤ turnedX s - (1 / 2 + s ^ 2 / 2) := by
        rw [turnedX_of_half_le hhalf, ← sq_abs s]
        nlinarith [abs_le.2 (show -1 ≤ s ∧ s ≤ 1 from hs)]
      have h0 := Real.smoothTransition.nonneg (8 * s ^ 2 - 6)
      have h1 := Real.smoothTransition.le_one (8 * s ^ 2 - 6)
      have h2 : 0 ≤ deriv Real.smoothTransition (8 * s ^ 2 - 6) :=
        Real.smoothTransition.monotone.deriv_nonneg
      rw [hd.deriv]
      have key : 0 < (1 - Real.smoothTransition (8 * s ^ 2 - 6)) * s ^ 2 +
          Real.smoothTransition (8 * s ^ 2 - 6) * (s * deriv turnedX s) := by
        rcases h1.lt_or_eq with h | h
        · nlinarith [mul_pos (sub_pos.2 h) hs0, mul_nonneg h0 (le_of_lt hx)]
        · rw [h]; linarith
      nlinarith [mul_nonneg (mul_nonneg h2 hD) hs0.le]

/-- Run through in either way the bend has the same points. -/
lemma bendPart_eq (bl bt : ℝ) :
    bendPart bl bt = Part.of (fun i : Fin 0 => i.elim0)
      (fun _ : Fin 1 => uCurve bendX strandCapY fun v => rightHeight bl bt (strandCapY v))
      (fun _ => 1) fun _ => 1 := by
  have hends : ∀ b : Bool, (1 / 2 + (2 * endTime b - 1) ^ 2 / 2 : ℝ) = 1 ∧
      bendX (2 * endTime b - 1) = 1 := fun b => by
    cases b <;> norm_num [endTime, bendX_of_le_sq, turnedX_of_half_le]
  refine Part.ext ?_ ?_
  swap
  · simp only [bendPart, fingerBend, Part.of]
    rw [edgeEnds_eq_empty fun i b => ?_, edgeEnds_eq_empty fun i b => ?_]
    · simp [uCurve, (hends b).2]
    · simp only [uCurve, (hends b).1]; norm_num
  have hrange : ∀ s : ℝ, |s| ≤ 1 → 1 / 2 ≤ |s| →
      bendX s ∈ Icc (5 / 8 : ℝ) 1 ∧ 1 / 2 + s ^ 2 / 2 ∈ Icc (5 / 8 : ℝ) 1 := fun s h1 h2 => by
    have hT := turnedX_of_half_le h2
    have h0 := Real.smoothTransition.nonneg (8 * s ^ 2 - 6)
    have h3 := Real.smoothTransition.le_one (8 * s ^ 2 - 6)
    have hp : 1 / 2 + s ^ 2 / 2 ∈ Icc (5 / 8 : ℝ) 1 := by
      constructor <;> nlinarith [sq_abs s]
    refine ⟨?_, hp⟩
    convert convex_Icc (5 / 8 : ℝ) 1 hp (show turnedX s ∈ Icc (5 / 8 : ℝ) 1 by
      rw [hT]; constructor <;> linarith) (sub_nonneg.2 h3) h0 (by ring) using 1
    simp only [bendX, smul_eq_mul]
    ring
  have hmove : ∀ f g : ℝ → ℝ, Continuous g → (∀ s, g (-s) = g s) → g (1 / 2) = 5 / 8 → g 1 = 1 →
      (∀ s, |s| ≤ 1 / 2 → f s = g s) → (∀ s, |s| ≤ 1 → 1 / 2 ≤ |s| → f s ∈ Icc (5 / 8 : ℝ) 1) →
      ∀ t ∈ Icc (0 : ℝ) 1, ∃ t' ∈ Icc (0 : ℝ) 1,
        (uCurve g strandCapY fun v => rightHeight bl bt (strandCapY v)).coord t' =
          (uCurve f strandCapY fun v => rightHeight bl bt (strandCapY v)).coord t := by
    intro f g hg he g0 g1 hfg hf t ht
    set s := 2 * t - 1 with hs
    have h1 : |s| ≤ 1 := abs_le.2 (Bigon.two_mul_sub_one_mem ht)
    rcases le_total |s| (1 / 2) with h | h
    · exact ⟨t, ht, by simp only [StripCurve.coord, uCurve, ← hs, hfg s h]⟩
    obtain ⟨v, hv, hgv, hw⟩ := Bigon.exists_same_width hg he (b := 1) (by norm_num)
      (show f s ∈ Icc (g (1 / 2)) (g 1) by rw [g0, g1]; exact hf s h1 h) h
    obtain ⟨v0, v1⟩ := abs_le.1 hv
    refine ⟨(v + 1) / 2, ⟨by linarith, by linarith⟩, ?_⟩
    simp only [StripCurve.coord, uCurve, show 2 * ((v + 1) / 2) - 1 = v by ring, ← hs, hgv,
      strandCapY, hw]
  have hc : Continuous bendX := contDiff_bendX.continuous
  have e0 : bendX (1 / 2) = 5 / 8 := by rw [bendX_of_sq_le (by norm_num)]; norm_num
  have e1 : bendX 1 = 1 := by norm_num [bendX_of_le_sq, turnedX_of_half_le]
  have hsmall : ∀ s : ℝ, |s| ≤ 1 / 2 → bendX s = 1 / 2 + s ^ 2 / 2 := fun s hs =>
    bendX_of_sq_le (by nlinarith [sq_abs s, abs_nonneg s])
  show coordSet _ _ = coordSet _ _
  ext q
  simp only [Bigon.mem_coordSet_arcs, Fin.exists_fin_one]
  constructor
  · rintro ⟨t, ht, rfl⟩
    exact hmove _ bendX hc bendX_neg e0 e1 (fun s hs => (hsmall s hs).symm)
      (fun s h1 h2 => (hrange s h1 h2).2) t ht
  · rintro ⟨t, ht, rfl⟩
    exact hmove bendX _ (by fun_prop) (fun s => by simp) (by norm_num) (by norm_num) hsmall
      (fun s h1 h2 => (hrange s h1 h2).1) t ht

/-! ### Values -/

variable {κ : Type*} [DecidableEq κ] {M : κ → Type*} [∀ k, TopologicalSpace (M k)]
  [∀ k, ChartedSpace (EuclideanHalfSpace 2) (M k)] [∀ k, IsManifold (𝓡∂ 2) ∞ (M k)]
  [∀ k, T2Space (M k)] {o : ∀ k, ManifoldOrientation (𝓡∂ 2) (M k)} {D : SlotPair o}
  {R : Type*} [CommRing R] {u : Rˣ} {P : Bool → Part} {T : ∀ k, StatedTangle (M k)} {s : Bool}
  {x y bl bt : ℝ} {ε ε' a₀ b₀ : ℤˣ}

namespace SlotPair

/-- Moving one curve with one bend leaves the value. -/
lemma IsFilled.exists_move_uCurve {ν μ : Fin 1 → ℤˣ} (hT : D.IsFilled P T)
    (hs : P s = Part.of (fun i : Fin 0 => i.elim0) (fun _ : Fin 1 => uCurve ξ η ζ) ν μ)
    (h : IsUShape a σ e ξ η ζ) (h' : IsUShape a σ e ξ' η' ζ') (ha : a ∈ Ioo (0 : ℝ) 1)
    (he : e = 0 ∨ e = 1)
    (hord : (ζ (-1) < ζ 1 ∧ ζ' (-1) < ζ' 1) ∨ (ζ 1 < ζ (-1) ∧ ζ' 1 < ζ' (-1)))
    (hmid : e = 0 → (ζ (-1) ∈ Ioo (1 / 4 : ℝ) (3 / 4) ∧ ζ 1 ∈ Ioo (1 / 4 : ℝ) (3 / 4)) ∧
      (ζ' (-1) ∈ Ioo (1 / 4 : ℝ) (3 / 4) ∧ ζ' 1 ∈ Ioo (1 / 4 : ℝ) (3 / 4)))
    (hexit : e = 1 → ∀ b, (uCurve ξ' η' ζ').coord =ᶠ[𝓝[Icc 0 1] endTime b]
      (uCurve ξ η ζ).coord) :
    (∃ T', D.IsFilled (Function.update P s
        (Part.of (fun i : Fin 0 => i.elim0) (fun _ : Fin 1 => uCurve ξ' η' ζ') ν μ)) T') ∧
      (D.value u P : ⨂[R] k, StatedSkeinAlgebra (o k) u) = D.value u (Function.update P s
        (Part.of (fun i : Fin 0 => i.elim0) (fun _ : Fin 1 => uCurve ξ' η' ζ') ν μ)) := by
  refine hT.exists_move hs ⟨isSlotPart_uCurve h ha he ?_ fun e0 => (hmid e0).1,
    isSlotPart_uCurve h' ha he ?_ fun e0 => (hmid e0).2, fun i b => ?_, fun i b hx => ?_⟩
    fun p hp => ?_
  · rcases hord with ⟨o1, -⟩ | ⟨o1, -⟩
    exacts [o1.ne, o1.ne']
  · rcases hord with ⟨-, o1⟩ | ⟨-, o1⟩
    exacts [o1.ne, o1.ne']
  · cases b <;> norm_num [uCurve, endTime, h.ends.1, h.ends.2, h'.ends.1, h'.ends.2]
  · refine hexit ?_ b
    cases b <;> norm_num [uCurve, endTime, h.ends.1, h.ends.2] at hx <;> exact hx
  · have key := isSlotPart_uCurve (h.mix h' hp) ha he (by
      rcases hord with ⟨o1, o2⟩ | ⟨o1, o2⟩
      exacts [(Bigon.convex_lt hp o1 o2).ne, (Bigon.convex_lt hp o1 o2).ne']) fun e0 => by
        obtain ⟨⟨m1, m2⟩, m3, m4⟩ := hmid e0
        exact ⟨convex_Ioo _ _ m1 m3 (sub_nonneg.2 hp.2.le) hp.1.le (by ring),
          convex_Ioo _ _ m2 m4 (sub_nonneg.2 hp.2.le) hp.1.le (by ring)⟩
    convert key using 1
    funext i
    rfl

/-- The cap of a finger is a scalar times nothing. -/
theorem value_capPart (hx : x ∈ Ioo (1 / 4 : ℝ) (3 / 4)) (hy : y ∈ Ioo (1 / 4 : ℝ) (3 / 4))
    (hne : x ≠ y) (hT : D.IsFilled P T) (hs : P s = capPart x y ε ε') :
    (∃ T', D.IsFilled (Function.update P s emptyPart) T') ∧
      (D.value u P : ⨂[R] k, StatedSkeinAlgebra (o k) u) =
        (if y < x then capValue u ε ε' else -(u : R) ^ 6 * capValue u ε ε') •
          D.value u (Function.update P s emptyPart) := by
  have hcap := isUShape_fingerCap hx hy
  have hmid : ∀ f : ℝ → ℝ, f (-1) = x → f 1 = y →
      f (-1) ∈ Ioo (1 / 4 : ℝ) (3 / 4) ∧ f 1 ∈ Ioo (1 / 4 : ℝ) (3 / 4) :=
    fun f e e' => ⟨e ▸ hx, e' ▸ hy⟩
  have ez : rightHeight x y (strandCapY (-1)) = x ∧ rightHeight x y (strandCapY 1) = y := by
    rw [strandCapY_ends.1, strandCapY_ends.2, Bigon.rightHeight_bot, Bigon.rightHeight_top]
    exact ⟨rfl, rfl⟩
  have hend : Bigon.roundCapY (-1) = -(1 / 4) ∧ Bigon.roundCapY 1 = 1 / 4 := by
    norm_num [Bigon.roundCapY, Real.sin_neg]
  have conclude : ∀ {c : StripCurve} {a b : ℤˣ} {r : R},
      (∀ {T : StatedTangle (M (D.place s))} {P : Bool → Part},
        (D.outlet P s).IsFilled (fun i : Fin 0 => i.elim0) (fun _ : Fin 1 => c) (fun _ => a)
          (fun _ => b) T → ∃ T₀, (D.outlet P s).IsFilled (fun i : Fin 0 => i.elim0)
            (fun i : Fin 0 => i.elim0) (fun i => i.elim0) (fun i => i.elim0) T₀ ∧
          StatedSkeinAlgebra.mk (o (D.place s)) u T =
            r • StatedSkeinAlgebra.mk (o (D.place s)) u T₀) →
      (∃ T', D.IsFilled (Function.update P s (Part.of (fun i : Fin 0 => i.elim0)
        (fun _ : Fin 1 => c) (fun _ => a) fun _ => b)) T') →
      (∃ T', D.IsFilled (Function.update P s emptyPart) T') ∧
        (D.value u (Function.update P s (Part.of (fun i : Fin 0 => i.elim0)
          (fun _ : Fin 1 => c) (fun _ => a) fun _ => b)) : ⨂[R] k, StatedSkeinAlgebra (o k) u) =
          r • D.value u (Function.update P s emptyPart) := fun {c a b r} hv ⟨T', hT'⟩ => by
    obtain ⟨T₀, h₀, he⟩ := hv (hT'.outlet (s := s) (update_self ..))
    have hu := hT'.update h₀
    have hval := value_smul (u := u) hT' h₀ he
    rw [update_idem] at hu hval
    exact ⟨⟨_, hu⟩, hval⟩
  rcases lt_or_gt_of_ne hne with hlt | hlt
  · obtain ⟨hf, he⟩ := hT.exists_move_uCurve (u := u) hs hcap isUShape_reversedLoneCap
      ⟨by norm_num, by norm_num⟩ (.inl rfl) (.inl ⟨ez.1.trans_lt (hlt.trans_eq ez.2.symm),
        by rw [hend.1, hend.2]; norm_num⟩)
      (fun _ => ⟨hmid (fun v => rightHeight x y (strandCapY v)) ez.1 ez.2,
        by rw [hend.1, hend.2]; norm_num⟩) fun h0 => absurd h0 (by norm_num)
    simp only [if_neg (not_lt.2 hlt.le)] at hf he ⊢
    rw [he]
    exact conclude (fun {T P} h => h.exists_mk_reversedLoneCap _ _) hf
  · obtain ⟨hf, he⟩ := hT.exists_move_uCurve (u := u) hs hcap Bigon.isCap_round.shape
      ⟨by norm_num, by norm_num⟩ (.inl rfl) (.inr ⟨ez.2.trans_lt (hlt.trans_eq ez.1.symm),
        Bigon.isCap_round.falls⟩)
      (fun _ => ⟨hmid (fun v => rightHeight x y (strandCapY v)) ez.1 ez.2,
        (Bigon.isCap_round.near _ (by norm_num)).2,
        (Bigon.isCap_round.near _ (by norm_num)).2⟩) fun h0 => absurd h0 (by norm_num)
    simp only [if_pos hlt] at hf he ⊢
    rw [he]
    exact conclude (fun {T P} h => h.exists_mk_loneCap _ _) hf

/-- The arms are strands next to the edge in the order of their heights. -/
theorem value_armPart (hl : bl ∈ Ioo (1 / 4 : ℝ) (3 / 4)) (ht : bt ∈ Ioo (1 / 4 : ℝ) (3 / 4))
    (hne : bl ≠ bt) (hT : D.IsFilled P T) (hs : P s = armPart bl bt ε ε') :
    (∃ T', D.IsFilled (Function.update P s
        (if bt < bl then edgePart bl bt ε ε' else risingPart bl bt ε ε')) T') ∧
      (D.value u P : ⨂[R] k, StatedSkeinAlgebra (o k) u) = D.value u (Function.update P s
        (if bt < bl then edgePart bl bt ε ε' else risingPart bl bt ε ε')) := by
  have hl' : bl ∈ Ioo (0 : ℝ) 1 := Ioo_subset_Ioo (by norm_num) (by norm_num) hl
  have ht' : bt ∈ Ioo (0 : ℝ) 1 := Ioo_subset_Ioo (by norm_num) (by norm_num) ht
  have hA := Bigon.isGraphPair_chords hl' ht' hl ht hne
  have h0 : Bigon.lateRamp 0 = 0 := Bigon.isProfile_lateRamp.zero
  have hsep : ∀ t ∈ Icc (0 : ℝ) (3 / 4), (-(1 / 4) : ℝ) < 1 / 4 := fun _ _ => by norm_num
  have move : ∀ {a a' : ℝ} (ha : a ∈ Ioo (1 / 4 : ℝ) (3 / 4)) (ha' : a' ∈ Ioo (1 / 4 : ℝ) (3 / 4))
      (hord : (bl < bt ∧ a < a') ∨ (bt < bl ∧ a' < a)) (ν : Fin 2 → ℤˣ),
      P s = Part.of (fun i : Fin 0 => i.elim0) (fingerArms bl bt) ν ![1, 1] →
      (∃ T', D.IsFilled (Function.update P s (Part.of (fun i : Fin 0 => i.elim0) (fun i =>
        graphCurve (![fun _ => -(1 / 4), fun _ => 1 / 4] i)
          (![Bigon.pairChordHeight a bl, Bigon.pairChordHeight a' bt] i)) ν ![1, 1])) T') ∧
      (D.value u P : ⨂[R] k, StatedSkeinAlgebra (o k) u) =
        D.value u (Function.update P s (Part.of (fun i : Fin 0 => i.elim0) (fun i =>
          graphCurve (![fun _ => -(1 / 4), fun _ => 1 / 4] i)
            (![Bigon.pairChordHeight a bl, Bigon.pairChordHeight a' bt] i)) ν ![1, 1])) := by
    intro a a' ha ha' hord ν hP
    rw [fingerArms_eq] at hP
    have hB := Bigon.isGraphPair_chords hl' ht' ha ha'
      (by rcases hord with ⟨-, h⟩ | ⟨-, h⟩; exacts [h.ne, h.ne'])
    refine hT.exists_move hP (isMove_graph hne hA hB (fun i t h => ?_) fun i t h => ?_)
      fun p hp => ?_
    · fin_cases i <;> simp [pairChordHeight_of_ge h]
    · fin_cases i <;> simp [pairChordHeight_of_ge h]
    have hm := hA.mix hB hp (fun t h => .inl ⟨hsep t h, hsep t h⟩) (by
      rcases hord with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact .inl ⟨by simpa [Bigon.pairChordHeight, h0] using h1,
          by simpa [Bigon.pairChordHeight, h0] using h2⟩
      · exact .inr ⟨by simpa [Bigon.pairChordHeight, h0] using h1,
          by simpa [Bigon.pairChordHeight, h0] using h2⟩)
    convert IsSlotPart.of_isPairPart (hm.isPairPart hne) using 1
    funext i
    simp only [StripCurve.mix, graphCurve, StripCurve.mk.injEq]
    exact ⟨funext fun t => by simp only [id_eq]; ring, trivial, trivial⟩
  rw [armPart] at hs
  split_ifs at hs ⊢ with hlt
  · exact move (by norm_num) (by norm_num) (.inr ⟨hlt, by norm_num⟩) _ hs
  · exact move (by norm_num) (by norm_num)
      (.inl ⟨lt_of_le_of_ne (not_lt.1 hlt) hne, by norm_num⟩) _ hs

/-- A turnback may be moved to the bend. -/
theorem value_turnPart (hl : bl ∈ Ioo (1 / 4 : ℝ) (3 / 4)) (ht : bt ∈ Ioo (1 / 4 : ℝ) (3 / 4))
    (hne : bl ≠ bt) (hT : D.IsFilled P T) (hs : P s = turnPart bl bt) :
    (∃ T', D.IsFilled (Function.update P s (bendPart bl bt)) T') ∧
      (D.value u P : ⨂[R] k, StatedSkeinAlgebra (o k) u) =
        D.value u (Function.update P s (bendPart bl bt)) := by
  have hl' : bl ∈ Ioo (0 : ℝ) 1 := Ioo_subset_Ioo (by norm_num) (by norm_num) hl
  have ht' : bt ∈ Ioo (0 : ℝ) 1 := Ioo_subset_Ioo (by norm_num) (by norm_num) ht
  have hT₀ := Bigon.isTurn_smoothing (bl := bl) (bt := bt) hl' ht'
  have ez : rightHeight bl bt (strandCapY (-1)) = bl ∧ rightHeight bl bt (strandCapY 1) = bt := by
    rw [strandCapY_ends.1, strandCapY_ends.2, Bigon.rightHeight_bot, Bigon.rightHeight_top]
    exact ⟨rfl, rfl⟩
  rw [bendPart_eq]
  refine hT.exists_move_uCurve hs hT₀.shape (isUShape_bend hl ht) (by norm_num) (.inr rfl) ?_
    (fun h => absurd h one_ne_zero) fun _ b => ?_
  · rw [hT₀.finish.1, hT₀.finish.2, ez.1, ez.2]
    rcases lt_or_gt_of_ne hne with h | h
    exacts [.inl ⟨h, h⟩, .inr ⟨h, h⟩]
  have hc : Continuous fun t : ℝ => |2 * t - 1| := by fun_prop
  filter_upwards [mem_nhdsWithin_of_mem_nhds ((hc.isOpen_preimage _ isOpen_Ioi).mem_nhds
      (show endTime b ∈ (fun t : ℝ => |2 * t - 1|) ⁻¹' Ioi (15 / 16) by
        cases b <;> norm_num [endTime]))] with t hτ
  set s := 2 * t - 1 with hs'
  have h15 : (15 / 16 : ℝ) < |s| := hτ
  have hsq : 7 / 8 ≤ s ^ 2 := by nlinarith [sq_abs s]
  have hX := turnedX_of_half_le (s := s) (by linarith)
  have hY : Bigon.turnedY s = strandCapY s := by
    rcases abs_cases s with ⟨e, _⟩ | ⟨e, _⟩ <;> rw [e] at h15
    · rw [Bigon.turnedY, Bigon.crossY_of_two_le (by linarith), strandCapY,
        turnWidth_of_ge (by linarith)]
    · rw [Bigon.turnedY, Bigon.crossY_of_le_neg_two (by linarith), strandCapY,
        turnWidth_of_le (by linarith)]
  have hZ : Bigon.pairHeight bl bt (turnedX s) (strandCapY s) =
      rightHeight bl bt (strandCapY s) := by
    rw [Bigon.pairHeight, lateRamp_of_ge (by rw [hX]; linarith)]
    ring
  simp only [StripCurve.coord, uCurve, ← hs', bendX_of_le_sq hsq, hY, hZ]

/-- Summed over the signs at the cut, the arms of a finger in one slot and its cap in the other are
the bend that the finger replaces. -/
theorem sum_finger (hl : bl ∈ Ioo (1 / 4 : ℝ) (3 / 4)) (ht : bt ∈ Ioo (1 / 4 : ℝ) (3 / 4))
    (hne : bl ≠ bt) (hT : D.IsFilled (sides s (armPart bl bt a₀ b₀) (capPart bt bl a₀ b₀)) T) :
    (∃ T', D.IsFilled (sides s (bendPart bl bt) emptyPart) T') ∧
      ∑ a : ℤˣ, ∑ b : ℤˣ, D.value u (sides s (armPart bl bt a b) (capPart bt bl a b)) =
        (D.value u (sides s (bendPart bl bt) emptyPart) :
          ⨂[R] k, StatedSkeinAlgebra (o k) u) := by
  have hl' : bl ∈ Ioo (0 : ℝ) 1 := Ioo_subset_Ioo (by norm_num) (by norm_num) hl
  have ht' : bt ∈ Ioo (0 : ℝ) 1 := Ioo_subset_Ioo (by norm_num) (by norm_num) ht
  have key : ∀ a b : ℤˣ, (∃ T', D.IsFilled (sides s
      (if bt < bl then edgePart bl bt a b else risingPart bl bt a b) emptyPart) T') ∧
      D.value u (sides s (armPart bl bt a b) (capPart bt bl a b)) =
        (if bl < bt then capValue u a b else -(u : R) ^ 6 * capValue u a b) •
          (D.value u (sides s (if bt < bl then edgePart bl bt a b else risingPart bl bt a b)
            emptyPart) : ⨂[R] k, StatedSkeinAlgebra (o k) u) := fun a b => by
    obtain ⟨T₁, hT₁, -⟩ := (hT.outlet (s := s) (sides_self ..)).exists_restate
      (isStripTangle_fingerArms hl' ht' hne)
      (if bt < bl then ![a, b] else ![b, a]) ![1, 1]
    have h₁ := hT.update hT₁
    rw [update_sides] at h₁
    obtain ⟨T₂, hT₂, -⟩ := (h₁.outlet (s := !s) (sides_not ..)).exists_restate
      (isStripTangle_fingerCap ht' hl' hne.symm)
      (fun _ => if bl < bt then a else b) fun _ => if bl < bt then b else a
    have h₂ := h₁.update hT₂
    rw [update_sides_not] at h₂
    change D.IsFilled (sides s (armPart bl bt a b) (capPart bt bl a b)) _ at h₂
    obtain ⟨⟨T₃, h₃⟩, e₃⟩ := value_armPart (u := u) hl ht hne h₂ (sides_self ..)
    rw [update_sides] at h₃ e₃
    obtain ⟨⟨T₄, h₄⟩, e₄⟩ := value_capPart (u := u) ht hl hne.symm h₃ (s := !s) (sides_not ..)
    rw [update_sides_not] at h₄ e₄
    exact ⟨⟨T₄, h₄⟩, e₃.trans e₄⟩
  obtain ⟨T', hT'⟩ := (key a₀ b₀).1
  simp only [(key _ _).2]
  rcases lt_or_gt_of_ne hne with hlt | hlt
  · simp only [if_neg (not_lt.2 hlt.le), if_pos hlt] at hT' ⊢
    have hsum := sum_risingPart (u := u) hl' ht' hne hT' (sides_self ..)
    simp only [update_sides] at hsum
    obtain ⟨-, ⟨T'', hT''⟩, -⟩ := value_risingPart (u := u) hl' ht' hne hT' (sides_self ..)
    rw [update_sides] at hT''
    obtain ⟨hf, he⟩ := value_turnPart (u := u) hl ht hne hT'' (sides_self ..)
    rw [update_sides] at hf he
    exact ⟨hf, hsum.trans he⟩
  · simp only [if_neg (not_lt.2 hlt.le), if_pos hlt] at hT' ⊢
    obtain ⟨⟨T'', hT''⟩, hsum⟩ := sum_edgePart (u := u) hl' ht' hne hT' (sides_self ..)
    simp only [update_sides] at hsum hT''
    obtain ⟨hf, he⟩ := value_turnPart (u := u) hl ht hne hT'' (sides_self ..)
    rw [update_sides] at hf he
    refine ⟨hf, ?_⟩
    simp only [mul_smul, ← Finset.smul_sum]
    rw [hsum, smul_smul, ← he, neg_mul_neg, ← mul_pow, Units.mul_inv, one_pow, one_smul]

end SlotPair

end Canon.Skein.Splitting

end
