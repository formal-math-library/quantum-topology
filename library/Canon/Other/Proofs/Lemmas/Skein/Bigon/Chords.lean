import Canon.Other.Proofs.Lemmas.Skein.Bigon.StripTangle
import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-!
# Horizontal arcs of the bigon as chords in strip coordinates

A chord keeps its position along the strip; its height runs from one end value to the other by a
given profile. Chords may be moved freely as long as the orders of the heights on both edges are
kept and the positions either stay distinct or the two orders agree.
-/

noncomputable section

open Set Bundle
open scoped Manifold ContDiff Topology

namespace Canon.Skein

/-- Stated tangles without loops whose arcs agree on `[0,1]` up to numbering are isotopic. -/
lemma StatedTangle.isIsotopic_of_arcs {F : Type*} [TopologicalSpace F]
    [ChartedSpace (EuclideanHalfSpace 2) F] [IsManifold (𝓡∂ 2) ∞ F] {α β : StatedTangle F}
    (hα : α.numLoops = 0) (hβ : β.numLoops = 0) (e : Fin α.numArcs ≃ Fin β.numArcs)
    (ha : ∀ i, ∀ t ∈ Icc (0 : ℝ) 1, β.arc (e i) t = α.arc i t)
    (hs : ∀ i b, β.state (e i, b) = α.state (i, b)) : α.IsIsotopic β :=
  .rel _ _ ⟨e, fun _ => false, ⟨finCongr (hα.trans hβ.symm), fun _ => false,
    fun i p => α.loop i p.2, fun i p => α.arc i p.2,
    fun i => (α.isTangleBand.loops.smooth i).comp contDiff_snd.contMDiff,
    fun i => (α.isTangleBand.smooth i).comp contDiff_snd.contMDiff.contMDiffOn fun p hp => hp.2,
    fun _ => α.isTangleBand, fun _ _ => rfl, fun _ _ _ => rfl,
    fun i => (Fin.cast hα i).elim0, fun i t ht => (ha i t ht).symm⟩,
    fun i b => by simpa using hs i b⟩

namespace Bigon

open StripCurve

/-- Admissible height profiles: from `0` at time `0` to `1` at time `1`, and between them. -/
structure IsProfile (ρ : ℝ → ℝ) : Prop where
  smooth : ContDiff ℝ ∞ ρ
  zero : ρ 0 = 0
  one : ρ 1 = 1
  mem : ∀ t ∈ Icc (0 : ℝ) 1, ρ t ∈ Icc (0 : ℝ) 1

lemma isProfile_id : IsProfile id := ⟨contDiff_id, rfl, rfl, fun _ h => h⟩

/-- The profile that keeps the height of the left end for the first three quarters. -/
def lateRamp (t : ℝ) : ℝ := Real.smoothTransition (8 * t - 6)

lemma isProfile_lateRamp : IsProfile lateRamp :=
  ⟨Real.smoothTransition.contDiff.comp ((contDiff_const.mul contDiff_id).sub contDiff_const),
    Real.smoothTransition.zero_of_nonpos (by norm_num),
    Real.smoothTransition.one_of_one_le (by norm_num),
    fun _ _ => ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩⟩

lemma lateRamp_of_le {t : ℝ} (h : t ≤ 3 / 4) : lateRamp t = 0 :=
  Real.smoothTransition.zero_of_nonpos (by linarith)

lemma IsProfile.mix {ρ ρ' : ℝ → ℝ} (h : IsProfile ρ) (h' : IsProfile ρ') {p : ℝ}
    (hp : p ∈ Ioo (0 : ℝ) 1) : IsProfile fun t => (1 - p) * ρ t + p * ρ' t :=
  ⟨(contDiff_const.mul h.smooth).add (contDiff_const.mul h'.smooth), by simp [h.zero, h'.zero],
    by simp [h.one, h'.one], fun t ht => by
      have := h.mem t ht
      have := h'.mem t ht
      obtain ⟨hp0, hp1⟩ := hp
      constructor <;> simp_all only [mem_Icc] <;> nlinarith⟩

/-- The chord at position `y` with heights `a` on the left and `b` on the right. -/
def chordCurve (ρ : ℝ → ℝ) (y a b : ℝ) : StripCurve := ⟨id, fun _ => y, fun t => a + ρ t * (b - a)⟩

lemma mix_chordCurve (p : ℝ) (ρ : ℝ → ℝ) (y a b y' a' b' : ℝ) :
    StripCurve.mix p (chordCurve ρ y a b) (chordCurve ρ y' a' b') =
      chordCurve ρ ((1 - p) * y + p * y') ((1 - p) * a + p * a') ((1 - p) * b + p * b') := by
  simp only [StripCurve.mix, chordCurve, id_eq, StripCurve.mk.injEq, true_and]
  exact ⟨funext fun _ => by simp only [id_eq]; ring, funext fun _ => by ring⟩

lemma mix_chordCurve_profile (p : ℝ) (ρ ρ' : ℝ → ℝ) (y a b : ℝ) :
    StripCurve.mix p (chordCurve ρ y a b) (chordCurve ρ' y a b) =
      chordCurve (fun t => (1 - p) * ρ t + p * ρ' t) y a b := by
  simp only [StripCurve.mix, chordCurve, StripCurve.mk.injEq]
  exact ⟨funext fun _ => by ring, funext fun _ => by ring, funext fun _ => by ring⟩

/-- Heights and positions of chords: distinct heights in `(0,1)` on each edge, and for two chords
either different positions or the same order on both edges. -/
structure IsChordData {n : ℕ} (y a b : Fin n → ℝ) : Prop where
  left_mem : ∀ i, a i ∈ Ioo (0 : ℝ) 1
  right_mem : ∀ i, b i ∈ Ioo (0 : ℝ) 1
  left_inj : Function.Injective a
  right_inj : Function.Injective b
  separated : ∀ i j, i ≠ j → y i ≠ y j ∨ (a i < a j ∧ b i < b j) ∨ (a j < a i ∧ b j < b i)

lemma convex_mem_Ioo {a b ρ : ℝ} (ha : a ∈ Ioo (0 : ℝ) 1) (hb : b ∈ Ioo (0 : ℝ) 1)
    (hρ : ρ ∈ Icc (0 : ℝ) 1) : a + ρ * (b - a) ∈ Ioo (0 : ℝ) 1 := by
  obtain ⟨h0, h1⟩ := hρ
  obtain ⟨a0, a1⟩ := ha
  obtain ⟨b0, b1⟩ := hb
  constructor <;> rcases eq_or_lt_of_le h1 with rfl | h1 <;>
    nlinarith [mul_nonneg h0 b0.le, mul_nonneg h0 (sub_nonneg.2 b1.le)]

variable {n : ℕ} {y a b : Fin n → ℝ} {ρ : ℝ → ℝ}

lemma isArc_chordCurve (hρ : IsProfile ρ) {y a b : ℝ} (ha : a ∈ Ioo (0 : ℝ) 1)
    (hb : b ∈ Ioo (0 : ℝ) 1) : (chordCurve ρ y a b).IsArc where
  smooth := ⟨contDiff_id, contDiff_const, contDiff_const.add (hρ.smooth.mul contDiff_const)⟩
  ends b := by cases b <;> simp [chordCurve, endTime]
  interior _ ht := ht
  height t ht := convex_mem_Ioo ha hb (hρ.mem t ht)
  transverse b := by simp [chordCurve]
  regular _ _ := .inl (by simp [chordCurve])
  injective _ _ _ _ h := congrArg Prod.fst h
  ends_ne h := by simp [chordCurve, endTime] at h

lemma areDisjoint_chordCurve (hρ : IsProfile ρ) (h : IsChordData y a b) {i j : Fin n}
    (hij : i ≠ j) :
    AreDisjoint (chordCurve ρ (y i) (a i) (b i)) (chordCurve ρ (y j) (a j) (b j)) where
  coord_ne s hs t _ e := by
    simp only [coord, chordCurve, id_eq, Prod.mk.injEq] at e
    obtain ⟨rfl, e2, e3⟩ := e
    have h1 := hρ.mem s hs
    rcases h.separated i j hij with h' | h' | h'
    · exact h' e2
    all_goals
      rcases eq_or_lt_of_le h1.2 with e' | e'
      · rw [e'] at e3; linarith
      · nlinarith [mul_le_mul_of_nonneg_left h'.2.le h1.1,
          mul_lt_mul_of_pos_left h'.1 (sub_pos.2 e')]
  ends_ne c c' e := by
    cases c <;> cases c' <;> simp only [chordCurve, endTime, cond_false, cond_true, id_eq] at e ⊢
    · simpa [hρ.zero] using h.left_inj.ne hij
    · simp at e
    · simp at e
    · simpa [hρ.one] using h.right_inj.ne hij

lemma isStripTangle_chords (hρ : IsProfile ρ) (h : IsChordData y a b) :
    IsStripTangle (fun i : Fin 0 => i.elim0) fun i => chordCurve ρ (y i) (a i) (b i) where
  loops i := i.elim0
  arcs i := isArc_chordCurve hρ (h.left_mem i) (h.right_mem i)
  loops_ne i := i.elim0
  loop_arc_ne i := i.elim0
  arcs_disjoint _ _ hij := areDisjoint_chordCurve hρ h hij

/-- The stated tangle of chords. -/
def chordTangle (hρ : IsProfile ρ) (h : IsChordData y a b) {r : ℝ} (hr : 0 < r)
    (ν μ : Fin n → ℤˣ) : StatedTangle bigon.punctured :=
  (isStripTangle_chords hρ h).stated hr ν μ

lemma convex_lt {p x x' z z' : ℝ} (hp : p ∈ Ioo (0 : ℝ) 1) (h : x < z) (h' : x' < z') :
    (1 - p) * x + p * x' < (1 - p) * z + p * z' := by
  nlinarith [mul_lt_mul_of_pos_left h (sub_pos.2 hp.2), mul_lt_mul_of_pos_left h' hp.1]

lemma convex_injective {p : ℝ} {f g : Fin n → ℝ} (hp : p ∈ Ioo (0 : ℝ) 1)
    (hf : Function.Injective f) (h : ∀ i j, f i < f j → g i < g j) :
    Function.Injective fun i => (1 - p) * f i + p * g i := fun i j e => by
  by_contra hne
  rcases lt_or_gt_of_ne (hf.ne hne) with h' | h'
  · exact (convex_lt hp h' (h i j h')).ne e
  · exact (convex_lt hp h' (h j i h')).ne' e

lemma convex_mem {p x x' : ℝ} (hp : p ∈ Ioo (0 : ℝ) 1) (hx : x ∈ Ioo (0 : ℝ) 1)
    (hx' : x' ∈ Ioo (0 : ℝ) 1) : (1 - p) * x + p * x' ∈ Ioo (0 : ℝ) 1 := by
  have := convex_mem_Ioo hx hx' (Ioo_subset_Icc_self hp)
  convert this using 1
  ring

variable {y' a' b' : Fin n → ℝ}

/-- Chords with the same height orders are isotopic, provided that two chords whose height orders
differ between the edges keep the order of their positions. -/
lemma isIsotopic_chordTangle (hρ : IsProfile ρ) (h : IsChordData y a b)
    (h' : IsChordData y' a' b') {r r' : ℝ} (hr : 0 < r) (hr' : 0 < r') (ν μ : Fin n → ℤˣ)
    (ha : ∀ i j, a i < a j → a' i < a' j) (hb : ∀ i j, b i < b j → b' i < b' j)
    (hy : ∀ i j, a i < a j → b j < b i →
      (y i < y j ∧ y' i < y' j) ∨ (y j < y i ∧ y' j < y' i)) :
    (chordTangle hρ h hr ν μ).IsIsotopic (chordTangle hρ h' hr' ν μ) := by
  refine (isStripTangle_chords hρ h).isIsotopic (isStripTangle_chords hρ h') hr hr' ν μ
    fun p hp => ?_
  simp only [mix_chordCurve]
  convert isStripTangle_chords hρ (y := fun i => (1 - p) * y i + p * y' i)
    (a := fun i => (1 - p) * a i + p * a' i) (b := fun i => (1 - p) * b i + p * b' i) ?_ using 1
  refine ⟨fun i => convex_mem hp (h.left_mem i) (h'.left_mem i),
    fun i => convex_mem hp (h.right_mem i) (h'.right_mem i),
    convex_injective hp h.left_inj ha, convex_injective hp h.right_inj hb, fun i j hij => ?_⟩
  have cross : ∀ i j, a i < a j → b j < b i → (1 - p) * y i + p * y' i ≠ (1 - p) * y j + p * y' j :=
    fun i j h1 h2 => by
      rcases hy i j h1 h2 with ⟨e, e'⟩ | ⟨e, e'⟩
      exacts [(convex_lt hp e e').ne, (convex_lt hp e e').ne']
  rcases lt_or_gt_of_ne (h.left_inj.ne hij) with h1 | h1 <;>
    rcases lt_or_gt_of_ne (h.right_inj.ne hij) with h2 | h2
  · exact .inr (.inl ⟨convex_lt hp h1 (ha i j h1), convex_lt hp h2 (hb i j h2)⟩)
  · exact .inl (cross i j h1 h2)
  · exact .inl (cross j i h1 h2).symm
  · exact .inr (.inr ⟨convex_lt hp h1 (ha j i h1), convex_lt hp h2 (hb j i h2)⟩)

/-- The height profile of chords does not matter. -/
lemma isIsotopic_chordTangle_profile {ρ' : ℝ → ℝ} (hρ : IsProfile ρ) (hρ' : IsProfile ρ')
    (h : IsChordData y a b) {r : ℝ} (hr : 0 < r) (ν μ : Fin n → ℤˣ) :
    (chordTangle hρ h hr ν μ).IsIsotopic (chordTangle hρ' h hr ν μ) := by
  refine (isStripTangle_chords hρ h).isIsotopic (isStripTangle_chords hρ' h) hr hr ν μ
    fun p hp => ?_
  simp only [mix_chordCurve_profile]
  convert isStripTangle_chords (hρ.mix hρ' hp) h using 1

/-! ### The horizontal arcs -/

/-- The strip coordinate of the chord at height `y` of the disc. -/
def stripPos (y : ℝ) : ℝ := y / √(1 - y ^ 2)

lemma stripPos_lt {y z : ℝ} (hy : y ^ 2 < 1) (hz : z ^ 2 < 1) (h : y < z) :
    stripPos y < stripPos z := by
  have e : ∀ w : ℝ, w ^ 2 < 1 → stripPos w * stripScale (stripPos w) = w := fun w hw => by
    have hs : 0 < √(1 - w ^ 2) := Real.sqrt_pos.2 (by linarith)
    have h2 : 1 + stripPos w ^ 2 = (1 / √(1 - w ^ 2)) ^ 2 := by
      rw [stripPos, div_pow, div_pow, Real.sq_sqrt (by linarith)]
      field_simp [show (1 : ℝ) - w ^ 2 ≠ 0 by linarith]
      ring
    rw [stripScale, h2, Real.sqrt_sq (by positivity), one_div, inv_inv, stripPos,
      div_mul_cancel₀ _ hs.ne']
  by_contra hn
  push Not at hn
  rcases lt_or_eq_of_le hn with hn | hn
  · have hm : StrictMono fun w : ℝ => w * stripScale w :=
      strictMono_of_deriv_pos fun w => by
        rw [(((hasDerivAt_id' w).fun_mul (hasDerivAt_stripScale w)).congr_deriv
          (g' := stripScale w ^ 3)
          (by linear_combination (-(stripScale w)) * stripScale_sq w)).deriv]
        exact pow_pos (stripScale_pos w) 3
    have := hm hn
    simp only [e y hy, e z hz] at this
    linarith
  · have := e y hy
    rw [← hn, e z hz] at this
    linarith

lemma chord_eq_stripPoint {y : ℝ} (hy : y ^ 2 < 1) {t : ℝ} :
    chord y hy t = stripPoint t (stripPos y) := by
  have hs : 0 < √(1 - y ^ 2) := Real.sqrt_pos.2 (by linarith)
  have h1 : stripScale (stripPos y) = √(1 - y ^ 2) := by
    rw [stripScale, stripPos, div_pow, Real.sq_sqrt (by linarith),
      show 1 + y ^ 2 / (1 - y ^ 2) = (√(1 - y ^ 2) ^ 2)⁻¹ by
        rw [Real.sq_sqrt (by linarith)]
        field_simp [show (1 : ℝ) - y ^ 2 ≠ 0 by linarith]
        ring,
      ← inv_pow, Real.sqrt_sq (by positivity), inv_inv]
  apply Subtype.ext
  show chordPoint y t = SmoothDisc.clamp (stripPlane t (stripPos y))
  rw [chordPoint, stripPlane, h1, halfWidth]
  congr 2
  rw [stripPos, div_mul_cancel₀ _ hs.ne']

lemma arcBand_eq (n : ℕ) (σ : Equiv.Perm (Fin n)) (i : Fin n) (t : ℝ) :
    arcBand n σ i t = (chordCurve id (stripPos (arcPos n i)) (endHeight n (σ i) false)
      (endHeight n i true)).band 1 t := by
  show _ = stripFrame t (stripPos (arcPos n i))
    (endHeight n (σ i) false + t * (endHeight n i true - endHeight n (σ i) false)) 1
  simp only [arcBand, framedChord, stripFrame]
  rw [chord_eq_stripPoint]

lemma arcPos_strictMono (n : ℕ) : StrictMono (arcPos n) := fun i j h => by
  have : (i : ℝ) < j := Nat.cast_lt.2 h
  simp only [arcPos]
  gcongr

lemma endHeight_strictMono (n : ℕ) (c : Bool) : StrictMono fun k => endHeight n k c := by
  intro i j h
  exact (div_lt_div_iff_of_pos_right (by positivity)).2 (Nat.cast_lt.2 (by
    have : (i : ℕ) < j := h
    omega))

lemma isChordData_horizontal (n : ℕ) (σ : Equiv.Perm (Fin n)) :
    IsChordData (fun i => stripPos (arcPos n i)) (fun i => endHeight n (σ i) false)
      fun i => endHeight n i true where
  left_mem _ := endHeight_mem _ _ _
  right_mem _ := endHeight_mem _ _ _
  left_inj _ _ h := σ.injective ((endHeight_strictMono n false).injective h)
  right_inj := (endHeight_strictMono n true).injective
  separated i j hij := .inl fun h => by
    rcases lt_or_gt_of_ne hij with h' | h'
    · exact (stripPos_lt (sq_arcPos_lt n i) (sq_arcPos_lt n j) (arcPos_strictMono n h')).ne h
    · exact (stripPos_lt (sq_arcPos_lt n j) (sq_arcPos_lt n i) (arcPos_strictMono n h')).ne' h

lemma horizontalArcs_isIsotopic (σ : Equiv.Perm (Fin n)) (η μ : Fin n → ℤˣ) :
    (horizontalArcs σ η μ).IsIsotopic
      (chordTangle isProfile_id (isChordData_horizontal n σ) one_pos η μ) :=
  StatedTangle.isIsotopic_of_arcs rfl rfl (Equiv.refl _) (fun i t _ => (arcBand_eq n σ i t).symm)
    fun _ b => by cases b <;> rfl

/-- Parallel arcs are isotopic to their uppermost arc stacked on the others. -/
lemma isIsotopic_stack_parallelTangle (η μ : Fin n → ℤˣ) (ε δ : ℤˣ) :
    ((parallelTangle (fun _ : Fin 1 => ε) fun _ => δ).stack (parallelTangle η μ)).IsIsotopic
      (parallelTangle (Fin.snoc η ε) (Fin.snoc μ δ)) := by
  let y : Fin (n + 1) → ℝ :=
    Fin.snoc (fun i => stripPos (arcPos n i)) (stripPos (arcPos 1 0))
  let h : Bool → Fin (n + 1) → ℝ := fun c =>
    Fin.snoc (fun i => endHeight n i c / 2) (endHeight 1 0 c / 2 + 1 / 2)
  have hm : ∀ c, StrictMono (h c) := fun c i j hij => by
    induction j using Fin.lastCases with
    | last =>
      induction i using Fin.lastCases with
      | last => exact absurd hij (lt_irrefl _)
      | cast i =>
        simp only [h, Fin.snoc_castSucc, Fin.snoc_last]
        linarith [(endHeight_mem n i c).2, (endHeight_mem 1 0 c).1]
    | cast j =>
      induction i using Fin.lastCases with
      | last => exact absurd hij (not_lt.2 (Fin.le_last _))
      | cast i =>
        simp only [h, Fin.snoc_castSucc]
        exact div_lt_div_of_pos_right (endHeight_strictMono n c hij) two_pos
  have hmem : ∀ c i, h c i ∈ Ioo (0 : ℝ) 1 := fun c i => by
    induction i using Fin.lastCases with
    | last =>
      simp only [h, Fin.snoc_last]
      constructor <;> linarith [(endHeight_mem 1 0 c).1, (endHeight_mem 1 0 c).2]
    | cast i =>
      simp only [h, Fin.snoc_castSucc]
      constructor <;> linarith [(endHeight_mem n i c).1, (endHeight_mem n i c).2]
  have hd : IsChordData y (h false) (h true) :=
    ⟨hmem _, hmem _, (hm _).injective, (hm _).injective, fun i j hij => .inr <| by
      rcases lt_or_gt_of_ne hij with h' | h'
      exacts [.inl ⟨hm _ h', hm _ h'⟩, .inr ⟨hm _ h', hm _ h'⟩]⟩
  have key : ∀ {z : ℝ} {a b t : ℝ} (c : ℝ),
      heightMap (1 / 2) c ((chordCurve id z a b).band 1 t) =
        (chordCurve id z (a / 2 + c) (b / 2 + c)).band (1 / 2) t := fun c => by
    simp only [heightMap, StripCurve.band, chordCurve, stripFrame, id_eq, FramedPoint.vector]
    congr 1
    · exact Prod.ext rfl (show 1 / 2 * _ + c = _ by ring)
    · exact Prod.ext rfl (show 1 / 2 * (1 : ℝ) = 1 / 2 by ring)
  have hU : finAddFlip (Fin.castAdd n (0 : Fin 1)) = Fin.last n := by simp; rfl
  have hL : ∀ i : Fin n, finAddFlip (Fin.natAdd 1 i) = i.castSucc := fun i => by simp; rfl
  refine .trans _ (chordTangle isProfile_id hd one_half_pos (Fin.snoc η ε) (Fin.snoc μ δ)) _
    (StatedTangle.isIsotopic_of_arcs rfl rfl (finAddFlip (m := 1) (n := n)) (fun i t _ => ?_)
      fun i c => ?_) ?_
  · change Fin (1 + n) at i
    induction i using Fin.addCases with
    | left i =>
      obtain rfl := Fin.eq_zero i
      refine (congrArg (fun k => (chordCurve id (y k) (h false k) (h true k)).band (1 / 2) t)
        hU).trans ?_
      refine Eq.trans ?_ (congrFun (Fin.append_left
        (fun (i : Fin 1) t => heightMap (1 / 2) (1 / 2) (arcBand 1 (Equiv.refl _) i t))
        (fun i t => heightMap (1 / 2) 0 (arcBand n (Equiv.refl _) i t)) 0) t).symm
      rw [arcBand_eq, key]
      simp only [y, h, Fin.snoc_last, Equiv.refl_apply]
    | right i =>
      refine (congrArg (fun k => (chordCurve id (y k) (h false k) (h true k)).band (1 / 2) t)
        (hL i)).trans ?_
      refine Eq.trans ?_ (congrFun (Fin.append_right
        (fun (i : Fin 1) t => heightMap (1 / 2) (1 / 2) (arcBand 1 (Equiv.refl _) i t))
        (fun i t => heightMap (1 / 2) 0 (arcBand n (Equiv.refl _) i t)) i) t).symm
      rw [arcBand_eq, key]
      simp only [y, h, Fin.snoc_castSucc, Equiv.refl_apply, add_zero]
  · change Fin (1 + n) at i
    induction i using Fin.addCases with
    | left i =>
      obtain rfl := Fin.eq_zero i
      refine (congrArg (fun k => cond c (Fin.snoc μ δ k) (Fin.snoc η ε k)) hU).trans ?_
      cases c <;> simp [parallelTangle, horizontalArcs]
    | right i =>
      refine (congrArg (fun k => cond c (Fin.snoc μ δ k) (Fin.snoc η ε k)) (hL i)).trans ?_
      cases c <;> simp [parallelTangle, horizontalArcs]
  · have m : ∀ c, StrictMono fun i => endHeight (n + 1) i c := endHeight_strictMono (n + 1)
    refine .trans _ _ _ (isIsotopic_chordTangle isProfile_id hd
      (isChordData_horizontal (n + 1) (Equiv.refl _)) one_half_pos one_pos _ _
      (fun i j hij => m _ ((hm _).lt_iff_lt.1 hij)) (fun i j hij => m _ ((hm _).lt_iff_lt.1 hij))
      fun i j h1 h2 => absurd ((hm _).lt_iff_lt.1 h1) (lt_asymm ((hm _).lt_iff_lt.1 h2)))
      (.symm _ _ (horizontalArcs_isIsotopic _ _ _))

end Bigon

end Canon.Skein

end
