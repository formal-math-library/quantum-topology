/-
Tests for Kirby tangles.
-/
import Canon.Lemmas.StatementNotions.BlackboardMember
import Canon.Lemmas.StatementNotions.EvenEnds
import Canon.Lemmas.StatementNotions.PiercedDisks
import Canon.Lemmas.StatementNotions.SpanningDisks
import Canon.Lemmas.Tangle.BoardInvariance
import Canon.Lemmas.Tangle.FramedLinking
import Canon.Lemmas.Tangle.FramedRound
import Canon.StatementNotions.KirbyTangle
import Canon.Tangle.Elementary.Sanity
import Canon.Tangle.Framed.Sanity
import Canon.Lemmas.Analysis.MulAbs

/-!
# Tests for Kirby tangles

The standard examples are vertical strands through the disk of one dotted unknot and an undotted
circle that pierces the disk of a dotted unknot once, as in a cancelling pair of handles.  Disks
that touch the tangle along a curve or in their boundary are excluded, and so are disks that meet,
have a cusp or a bend, or are not inside the open box.
-/

noncomputable section

open Metric Set TangleB
open scoped ContDiff

namespace StatementNotions.KirbyTangleSanity

variable {a c m : ℕ}

/-! ### Examples -/

/-- Vertical strands through the disk of one dotted unknot. -/
def strandsThroughDisk (v : List Bool) : KirbyTangle v.length 0 1 :=
  .ofDisks (FramedTangleB.strands v)
    (fun _ w => (max 1 (v.length : ℝ) / 2 + (max 1 (v.length : ℝ) / 2 - 1 / 4) * w.re, w.im / 2,
      1 / 2 + w.im / 4)) ⟨fun _ _ _ => rfl, fun j => j.elim0⟩ (areSpanningDisks_strands v true)

theorem mem_ring {p v : ℝ × ℝ × ℝ} (h : (p, v) ∈ FramedTangleB.ring.orientedCarrier) :
    p.2.1 = 0 ∧ (p.1 - 1) ^ 2 + (p.2.2 - 1) ^ 2 = 1 / 4 ∧ (p.2.2 = 1 → v.2.2 ≠ 0) := by
  obtain ⟨t, k, hk, e⟩ : ∃ t k : ℝ, 0 < k ∧
      (p, v) = (Curve.circle 1 1 (1 / 2) t, k • deriv (Curve.circle 1 1 (1 / 2)) t) := by
    obtain ⟨i, -⟩ | ⟨_, h⟩ := h
    exacts [i.elim0, h]
  obtain ⟨rfl, rfl⟩ := Prod.ext_iff.1 e
  have h := Real.sin_sq_add_cos_sq (2 * Real.pi * t)
  refine ⟨rfl, by simp only [Curve.circle]; nlinarith, fun h' => ?_⟩
  have hs : Real.sin (2 * Real.pi * t) = 0 := by
    rw [Curve.circle_snd_snd] at h'
    linarith
  have hc : Real.cos (2 * Real.pi * t) ≠ 0 := by
    intro hc
    simp [hs, hc] at h
  rw [Curve.deriv_circle]
  exact mul_ne_zero hk.ne' (mul_ne_zero (by positivity) hc)

theorem areSpanningDisks_ring : AreSpanningDisks FramedTangleB.ring.toTangleB
    fun (_ : Fin 1) (w : ℂ) => (3 / 2 + w.re / 4, w.im / 4, 1) := by
  convert areSpanningDisks_flat (3 / 2, 0, 1) (((1 / 4 : ℝ) • Complex.reCLM).prod
    (((1 / 4 : ℝ) • Complex.imCLM).prod 0)) ?_ ?_ ?_ using 3 with _ w
  · simp [div_eq_inv_mul]
  · intro w w' h
    exact Complex.ext (by simpa using congrArg Prod.fst h) (by simpa using congrArg (·.2.1) h)
  · intro w hw
    have h := mem_closedBall_zero_iff.1 hw
    have h1 := abs_le.1 ((Complex.abs_re_le_norm w).trans h)
    have h2 := abs_le.1 ((Complex.abs_im_le_norm w).trans h)
    change (3 / 2 + 1 / 4 * w.re, 0 + 1 / 4 * w.im, (1 : ℝ) + 0) ∈ openBox 2 (1 + 1)
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> dsimp only <;> linarith
  · intro w hw v hv
    obtain ⟨h1, h2, h3⟩ := mem_ring hv
    have h := abs_le.1 ((Complex.abs_re_le_norm w).trans (mem_closedBall_zero_iff.1 hw))
    replace h1 : 0 + 1 / 4 * w.im = 0 := h1
    replace h2 : (3 / 2 + 1 / 4 * w.re - 1) ^ 2 + ((1 : ℝ) + 0 - 1) ^ 2 = 1 / 4 := h2
    have h0 : w = 0 := Complex.ext (by simp only [Complex.zero_re]; nlinarith) (by simpa using h1)
    refine ⟨by simp [h0], ?_⟩
    rintro ⟨u, rfl⟩
    exact h3 (add_zero _) rfl

/-- **A cancelling pair**: a round circle pierces the disk of one dotted unknot. -/
def cancellingPair : KirbyTangle 0 1 1 where
  toFramedTangleB := FramedTangleB.ring
  source := ∅
  target := ∅
  disk _ w := (3 / 2 + w.re / 4, w.im / 4, 1)
  card_source_add_card_target := rfl
  arc_end_mem := fun i => i.elim0
  isBlackboard := FramedTangleB.ring_isBlackboard
  areSpanningDisks := areSpanningDisks_ring

/-- The undotted circle of a cancelling pair pierces the disk once. -/
theorem pierced_cancellingPair :
    cancellingPair.carrier ∩ cancellingPair.disk 0 '' closedBall 0 1 = {(3 / 2, 0, 1)} := by
  ext p
  constructor
  · rintro ⟨hp, w, hw, rfl⟩
    rw [← image_fst_orientedCarrier] at hp
    obtain ⟨⟨_, v⟩, hv, rfl⟩ := hp
    obtain ⟨h1, h2, -⟩ := mem_ring hv
    have h := abs_le.1 ((Complex.abs_re_le_norm w).trans (mem_closedBall_zero_iff.1 hw))
    replace h1 : w.im / 4 = 0 := h1
    replace h2 : (3 / 2 + w.re / 4 - 1) ^ 2 + ((1 : ℝ) - 1) ^ 2 = 1 / 4 := h2
    have h0 : w.re = 0 := by nlinarith
    simp [cancellingPair, h0, h1]
  · rintro rfl
    refine ⟨Or.inr (mem_iUnion.2 ⟨0, 0, ?_⟩), 0, by simp, by simp [cancellingPair]⟩
    change Curve.circle 1 1 (1 / 2) 0 = _
    norm_num [Curve.circle]

/-- An undotted circle can pierce the disk of a dotted unknot in a single point. -/
theorem exists_pierced : ∃ K : KirbyTangle 0 1 1,
    K.carrier ∩ K.disk 0 '' closedBall 0 1 = {(3 / 2, 0, 1)} :=
  ⟨cancellingPair, pierced_cancellingPair⟩

/-- **A disk need not be analytic**: this one is flat in one half and curved in the other. -/
theorem exists_disk_half_flat : ∃ K : KirbyTangle 0 0 1, K.disk = fun _ w =>
    (1 / 2 + w.re / 4, w.im / 4, 1 / 2 + expNegInvGlue w.re / 4) := by
  have hc : ContDiff ℝ ∞ fun w : ℂ =>
      ((1 / 2 + w.re / 4, w.im / 4, 1 / 2 + expNegInvGlue w.re / 4) : ℝ × ℝ × ℝ) :=
    (contDiff_const.add (Complex.reCLM.contDiff.div_const 4)).prodMk
      ((Complex.imCLM.contDiff.div_const 4).prodMk (contDiff_const.add
        ((expNegInvGlue.contDiff.comp Complex.reCLM.contDiff).div_const 4)))
  refine ⟨⟨FramedTangleB.strands [], ∅, ∅, _, rfl, fun i => i.elim0,
    ⟨fun _ _ _ => rfl, fun j => j.elim0⟩, fun _ => hc, fun i j w _ w' _ e =>
      ⟨Subsingleton.elim i j, ?_⟩, fun _ w hw => ⟨fun u u' e => ?_, ?_⟩, fun _ w _ v hv => ?_⟩, rfl⟩
  · simp only [Prod.mk.injEq] at e
    exact Complex.ext (by linarith [e.1]) (by linarith [e.2.1])
  · have h := (hc.differentiable (by simp) w).hasFDerivAt
    have h1 := h.fst.unique ((Complex.reCLM.hasFDerivAt.mul_const (4⁻¹ : ℝ)).const_add (1 / 2))
    have h2 := h.snd.fst.unique (Complex.imCLM.hasFDerivAt.mul_const (4⁻¹ : ℝ))
    have e1 : 4⁻¹ * u.re = 4⁻¹ * u'.re := by
      simpa using (congrArg (· u) h1).symm.trans ((congrArg Prod.fst e).trans (congrArg (· u') h1))
    have e2 : 4⁻¹ * u.im = 4⁻¹ * u'.im := by
      simpa using (congrArg (· u) h2).symm.trans ((congrArg (·.2.1) e).trans (congrArg (· u') h2))
    exact Complex.ext (by linarith) (by linarith)
  · have h := mem_closedBall_zero_iff.1 hw
    have h1 := abs_le.1 ((Complex.abs_re_le_norm w).trans h)
    have h2 := abs_le.1 ((Complex.abs_im_le_norm w).trans h)
    have h3 := expNegInvGlue.nonneg w.re
    have h4 : expNegInvGlue w.re ≤ 1 := by
      unfold expNegInvGlue
      split_ifs with h
      · exact zero_le_one
      · exact Real.exp_le_one_iff.2 (by simpa using (not_le.1 h).le)
    have e : (strands []).width = 1 := by simp [strands]
    change _ ∈ openBox (strands []).width 1
    rw [e]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> dsimp only <;> linarith
  · obtain ⟨i, -⟩ | ⟨i, -⟩ := hv <;> exact i.elim0

/-! ### Properties -/

/-- The disks of a Kirby tangle are disjoint. -/
theorem disjoint_disk (K : KirbyTangle a c m) {i j : Fin m} (h : i ≠ j) :
    Disjoint (K.disk i '' closedBall 0 1) (K.disk j '' closedBall 0 1) := by
  rw [disjoint_left]
  rintro _ ⟨w, hw, rfl⟩ ⟨w', hw', e⟩
  exact h (K.areSpanningDisks.2.1 i j w hw w' hw' e.symm).1

/-- Different dotted unknots bound different disks. -/
theorem disk_injective (K : KirbyTangle a c m) : Function.Injective K.disk := fun i j h =>
  (K.areSpanningDisks.2.1 i j 0 (by simp) 0 (by simp) (congrFun h 0)).1

/-- The dotted unknots do not meet the undotted tangle. -/
theorem disjoint_carrier (K : KirbyTangle a c m) (i : Fin m) :
    Disjoint K.carrier (K.disk i '' sphere 0 1) := by
  rw [disjoint_left, ← image_fst_orientedCarrier]
  rintro _ ⟨⟨_, v⟩, hv, rfl⟩ ⟨w, hw, rfl⟩
  exact (K.areSpanningDisks.2.2.2 i w (sphere_subset_closedBall hw) v hv).1.ne
    (mem_sphere_zero_iff_norm.1 hw)

/-- **The undotted tangle pierces the disks in finitely many points.** -/
theorem finite_pierced (K : KirbyTangle a c m) (i : Fin m) :
    (K.carrier ∩ K.disk i '' closedBall 0 1).Finite :=
  K.areSpanningDisks.finite_pierced i

/-- **The diagram determines the framing**: Kirby tangles with the same undotted curves have the
same self-linking numbers. -/
theorem selfLinking_eq {K K' : KirbyTangle a c m} (h : K.toTangleB = K'.toTangleB) (j : Fin c) :
    K.selfLinking j = K'.selfLinking j := by
  have e : K.toFramedTangleB.pushOffLinking j = K'.toFramedTangleB.pushOffLinking j := by
    funext ε
    simp only [FramedTangleB.pushOffLinking, K.isBlackboard.2, K'.isBlackboard.2, h]
  rw [FramedTangleB.selfLinking, e, FramedTangleB.selfLinking]

/-- **Every integer is the framing of an undotted circle**, given by the curls of its diagram. -/
theorem exists_selfLinking_eq (n : ℤ) : ∃ K : KirbyTangle 0 1 0, K.selfLinking 0 = n := by
  have hT : (FramedTangleB.twistedRing n).HasEnds [] [] := by
    have h := (FramedTangleB.twistedRing n).length_topWord_add_length_botWord
    exact ⟨List.length_eq_zero_iff.1 (by lia), List.length_eq_zero_iff.1 (by lia)⟩
  have h := FramedHom.isClassOf_mk _ hT
  obtain ⟨a, c, K, hK, -⟩ := exists_isMember_kirbyTangle (v := ([] : List Bool))
    (w := ([] : List Bool)) (FramedHom.mk _ hT)
  obtain ⟨rfl, rfl⟩ := h.components hK
  obtain ⟨τ, hτ⟩ := (h.freeEndIsotopic hK).exists_perm_selfLinking_eq
  exact ⟨K, by rw [← FramedTangleB.selfLinking_twistedRing n, ← hτ 0, Subsingleton.elim (τ 0) 0]⟩

/-- **The projection of the undotted tangle** that forgets the second coordinate is regular. -/
theorem regular_projection (K : KirbyTangle a c m) :
    (∀ i, ∀ t ∈ Icc (0 : ℝ) 1, (deriv (K.arc i) t).1 ≠ 0 ∨ (deriv (K.arc i) t).2.2 ≠ 0) ∧
      ∀ j t, (deriv (K.circle j) t).1 ≠ 0 ∨ (deriv (K.circle j) t).2.2 ≠ 0 :=
  (isProjImmersed_iff _).1 (isProjImmersed_of_isBlackboard K.isBlackboard)

/-! ### Ends -/

/-- The source consists of the points of the tangle on the bottom. -/
theorem mem_source_iff (K : KirbyTangle a c m) (x : ℝ) : x ∈ K.source ↔ (x, 0, 0) ∈ K.carrier :=
  K.mem_source_iff x

/-- The target consists of the points of the tangle on the top. -/
theorem mem_target_iff (K : KirbyTangle a c m) (x : ℝ) :
    x ∈ K.target ↔ (x, 0, K.height) ∈ K.carrier :=
  K.mem_target_iff x

/-- **A Kirby tangle from `k` to `l` points** has `(k + l) / 2` arcs, so that `k + l` is even. -/
theorem even_card_add_card (K : KirbyTangle a c m) :
    Even (K.source.card + K.target.card) ∧ (K.source.card + K.target.card) / 2 = a := by
  rw [K.card_source_add_card_target]
  exact ⟨even_two_mul a, Nat.mul_div_cancel_left a two_pos⟩

/-- **Kirby tangles in the unit box**: a diffeomorphism of space that carries box to box takes
every Kirby tangle from `k` points to `l` points to one from `E_k` to `E_l` in the box of width and
height `1`, where `E_k` consists of `k` evenly spaced points.  It rescales the heights, keeps the
depths, and stretches each horizontal line. -/
theorem exists_evenEnds (K : KirbyTangle a c m) :
    ∃ (K' : KirbyTangle a c m) (Φ : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ),
      K'.width = 1 ∧ K'.height = 1 ∧ K'.source = evenPoints K.source.card ∧
      K'.target = evenPoints K.target.card ∧
      ContDiff ℝ ∞ Φ ∧ Function.Bijective Φ ∧ (∀ p, Function.Injective (fderiv ℝ Φ p)) ∧
      (∃ f : ℝ → ℝ → ℝ, (∀ z, StrictMono (f z)) ∧
        ∀ p, Φ p = (f p.2.2 p.1, p.2.1, p.2.2 / K.height)) ∧
      Φ '' openBox K.width K.height = openBox 1 1 ∧
      (∀ i t, K'.arc i t = Φ (K.arc i t)) ∧ (∀ j t, K'.circle j t = Φ (K.circle j t)) ∧
      ∀ i w, K'.disk i w = Φ (K.disk i w) :=
  K.exists_evenEnds

/-- The **identity of `E_k`**: vertical strands between `k` evenly spaced points of the bottom and
of the top. -/
theorem exists_identity (k : ℕ) : ∃ K : KirbyTangle k 0 0, K.width = 1 ∧ K.height = 1 ∧
    K.source = evenPoints k ∧ K.target = evenPoints k ∧
    ∀ i t, K.arc i t = (((i : ℕ) + 1 : ℝ) / (k + 1), 0, 1 - t) := by
  have hk : (0 : ℝ) < k + 1 := by positivity
  have hinj : Function.Injective fun i : Fin k => ((i : ℕ) + 1 : ℝ) / (k + 1) := fun i j e => by
    simpa [div_left_inj' hk.ne', Fin.ext_iff] using e
  obtain ⟨F, hw, hh, ha, hF⟩ := FramedTangleB.exists_isBlackboard_verticalStrands 1 1 one_pos
    one_pos (fun i : Fin k => ((i : ℕ) + 1 : ℝ) / (k + 1)) hinj fun i =>
      ⟨by positivity, (div_lt_one hk).2 (by exact_mod_cast Nat.succ_lt_succ i.2)⟩
  simp only [one_mul] at ha
  have hE : ∀ i : Fin k, ((i : ℕ) + 1 : ℝ) / (k + 1) ∈ evenPoints k := fun i =>
    Finset.mem_image_of_mem _ (Finset.mem_univ i)
  refine ⟨⟨F, evenPoints k, evenPoints k, fun i => i.elim0, ?_, fun i t ht => ?_, hF,
    fun i => i.elim0, fun i => i.elim0, fun i => i.elim0, fun i => i.elim0⟩, hw, hh, rfl, rfl, ha⟩
  · rw [evenPoints, Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_fin,
      two_mul]
  · obtain rfl | rfl := ht
    · exact Or.inr ⟨_, hE i, by rw [ha, hh, sub_zero]⟩
    · exact Or.inl ⟨_, hE i, by rw [ha, sub_self]⟩

/-- A **maximum**: both ends of the arc lie on the bottom. -/
theorem exists_cap : ∃ K : KirbyTangle 1 0 0, K.width = 2 ∧ K.source = {1 / 2, 3 / 2} ∧
    K.target = ∅ ∧ K.arc 0 0 = (1 / 2, 0, 0) ∧ K.arc 0 1 = (3 / 2, 0, 0) := by
  refine ⟨⟨FramedTangleB.cap true, {1 / 2, 3 / 2}, ∅, fun i => i.elim0, ?_, fun i t ht => ?_,
    ⟨fun _ _ _ => rfl, fun _ _ => rfl⟩, fun i => i.elim0, fun i => i.elim0, fun i => i.elim0,
    fun i => i.elim0⟩, rfl, rfl, rfl, ElementarySanity.cap_arc_zero, ElementarySanity.cap_arc_one⟩
  · rw [Finset.card_pair (by norm_num)]
    rfl
  · rw [Subsingleton.elim i 0]
    obtain rfl | rfl := ht
    exacts [Or.inl ⟨1 / 2, by simp, ElementarySanity.cap_arc_zero⟩,
      Or.inl ⟨3 / 2, by simp, ElementarySanity.cap_arc_one⟩]

/-! ### Disks that are not allowed -/

/-- A disk that contains a circle of the tangle is not transversal to it. -/
theorem not_areSpanningDisks_plane : ¬ AreSpanningDisks FramedTangleB.ring.toTangleB
    fun (_ : Fin 1) (w : ℂ) => (1 + 3 / 4 * w.re, 0, 1 + 3 / 4 * w.im) := by
  intro h
  refine ((Ico_infinite one_pos).image fun t ht t' ht' e =>
    Curve.circle_injOn 1 1 (r := 1 / 2) (by norm_num) ht ht' e) ((h.finite_pierced 0).subset ?_)
  rintro _ ⟨t, -, rfl⟩
  refine ⟨Or.inr (mem_iUnion.2 ⟨0, t, rfl⟩), ⟨2 / 3 * Real.cos (2 * Real.pi * t),
    2 / 3 * Real.sin (2 * Real.pi * t)⟩, ?_, ?_⟩
  · rw [mem_closedBall_zero_iff, ← sq_le_one_iff₀ (norm_nonneg _), Complex.sq_norm,
      Complex.normSq_mk]
    nlinarith [Real.sin_sq_add_cos_sq (2 * Real.pi * t)]
  · simp only [Curve.circle, Prod.mk.injEq, true_and]
    constructor <;> ring

/-- The tangle may not touch the boundary of a disk. -/
theorem not_areSpanningDisks_boundary : ¬ AreSpanningDisks FramedTangleB.ring.toTangleB
    fun (_ : Fin 1) (w : ℂ) => (5 / 4 + w.re / 4, w.im / 4, 1) := by
  intro h
  refine (h.2.2.2 0 1 (by simp) (deriv (Curve.circle 1 1 (1 / 2)) 0)
    (Or.inr ⟨0, 0, 1, one_pos, ?_⟩)).1.ne norm_one
  rw [one_smul]
  refine Prod.ext ?_ rfl
  change _ = Curve.circle 1 1 (1 / 2) 0
  norm_num [Curve.circle]

/-- A disk is immersed, so it has no cusp. -/
theorem not_areSpanningDisks_cusp : ¬ AreSpanningDisks FramedTangleB.ring.toTangleB
    fun (_ : Fin 1) (w : ℂ) => (3 / 2 + w.re ^ 3 / 4, w.im / 4, 1) := by
  intro h
  have h1 : HasFDerivAt (fun w : ℂ => w.re ^ 3) (0 : ℂ →L[ℝ] ℝ) 0 := by
    simpa using (Complex.reCLM.hasFDerivAt (x := 0)).pow 3
  have h2 : HasFDerivAt (fun w : ℂ => w.im) Complex.imCLM 0 := Complex.imCLM.hasFDerivAt
  have hd := ((h1.mul_const (4⁻¹ : ℝ)).const_add (3 / 2)).prodMk
    ((h2.mul_const (4⁻¹ : ℝ)).prodMk (hasFDerivAt_const (1 : ℝ) (0 : ℂ)))
  have h := (h.2.2.1 0 0 (by simp)).1
  simp only [div_eq_mul_inv] at h hd
  rw [hd.fderiv] at h
  exact one_ne_zero (h (a₁ := 1) (a₂ := 0) (by simp))

/-- A disk does not lie outside the box of the tangle. -/
theorem not_areSpanningDisks_outside : ¬ AreSpanningDisks FramedTangleB.ring.toTangleB
    fun (_ : Fin 1) (w : ℂ) => (5 + w.re / 4, w.im / 4, 1) := by
  intro h
  obtain ⟨-, h, -⟩ : ((5 + (0 : ℂ).re / 4, (0 : ℂ).im / 4, 1) : ℝ × ℝ × ℝ) ∈ openBox 2 (1 + 1) :=
    (h.2.2.1 0 0 (by simp)).2
  norm_num at h

/-- Two dotted unknots do not bound the same disk. -/
theorem not_areSpanningDisks_two (T : TangleB a c) (f : ℂ → ℝ × ℝ × ℝ) :
    ¬ AreSpanningDisks T fun _ : Fin 2 => f := fun h =>
  absurd (h.2.1 0 1 0 (by simp) 0 (by simp) rfl).1 (by decide)

/-- **A disk does not cross itself**: on this one the points `1 / 2` and `-1 / 2` of the unit disk
have the same image. -/
theorem disk_ne_crossed (K : KirbyTangle a c 1) : K.disk ≠ fun _ w =>
    (1 / 2 + w.re ^ 2 / 4, w.im / 4, 1 / 2 + (w.re ^ 3 - w.re / 4) / 4) := by
  intro h
  have hw {x : ℝ} (hx : |x| ≤ 1) : (x : ℂ) ∈ closedBall (0 : ℂ) 1 := by simpa using hx
  have e := (K.areSpanningDisks.2.1 0 0 _ (hw (x := 1 / 2) (by norm_num [abs_of_pos]))
    _ (hw (x := -1 / 2) (by norm_num [abs_div])) (by rw [h]; norm_num)).2
  have := congrArg Complex.re e
  norm_num at this

/-- **A dotted unknot beside a round circle** spans neither a disk in the plane of the circle that
contains the circle nor a disk with a point of the circle on its boundary. -/
theorem disk_ne (K : KirbyTangle 0 1 1) (h : K.toTangleB = FramedTangleB.ring.toTangleB) :
    (K.disk ≠ fun _ w => (1 + 3 / 4 * w.re, 0, 1 + 3 / 4 * w.im)) ∧
      K.disk ≠ fun _ w => (5 / 4 + w.re / 4, w.im / 4, 1) := by
  have hK := K.areSpanningDisks
  rw [h] at hK
  exact ⟨fun e => not_areSpanningDisks_plane (e ▸ hK),
    fun e => not_areSpanningDisks_boundary (e ▸ hK)⟩

/-- A dotted unknot beside a round circle spans neither a disk with a cusp nor a disk outside the
box. -/
theorem disk_ne_cusp (K : KirbyTangle 0 1 1) (h : K.toTangleB = FramedTangleB.ring.toTangleB) :
    (K.disk ≠ fun _ w => (3 / 2 + w.re ^ 3 / 4, w.im / 4, 1)) ∧
      K.disk ≠ fun _ w => (5 + w.re / 4, w.im / 4, 1) := by
  have hK := K.areSpanningDisks
  rw [h] at hK
  exact ⟨fun e => not_areSpanningDisks_cusp (e ▸ hK),
    fun e => not_areSpanningDisks_outside (e ▸ hK)⟩

/-- A disk is immersed up to its boundary: it has no cusp at a boundary point either. -/
theorem disk_ne_boundary_cusp (K : KirbyTangle a c 1) :
    K.disk ≠ fun _ w => (1 / 4 + (1 - w.re) ^ 3 / 16, w.im / 4, 1 / 2) := by
  intro e
  have h1 : HasFDerivAt (fun w : ℂ => (1 - w.re) ^ 3) (0 : ℂ →L[ℝ] ℝ) 1 := by
    simpa using ((Complex.reCLM.hasFDerivAt (x := 1)).const_sub 1).pow 3
  have h2 : HasFDerivAt (fun w : ℂ => w.im) Complex.imCLM 1 := Complex.imCLM.hasFDerivAt
  have hd := ((h1.mul_const (16⁻¹ : ℝ)).const_add (1 / 4)).prodMk
    ((h2.mul_const (4⁻¹ : ℝ)).prodMk (hasFDerivAt_const (1 / 2 : ℝ) (1 : ℂ)))
  have h := (K.areSpanningDisks.2.2.1 0 1 (by simp)).1
  simp only [e, div_eq_mul_inv] at h hd
  rw [hd.fderiv] at h
  exact one_ne_zero (h (a₁ := 1) (a₂ := 0) (by simp))

/-- A disk does not touch the wall of the box. -/
theorem disk_ne_wall (K : KirbyTangle 0 1 1) (h : K.toTangleB = FramedTangleB.ring.toTangleB) :
    K.disk ≠ fun _ w => (1 / 8 + w.re / 8, w.im / 8, 1) := by
  intro e
  have hK := (K.areSpanningDisks.2.2.1 0 (-1) (by simp)).2
  rw [h, e] at hK
  obtain ⟨hK, -⟩ : ((1 / 8 + (-1 : ℂ).re / 8, (-1 : ℂ).im / 8, 1) : ℝ × ℝ × ℝ) ∈
    openBox 2 (1 + 1) := hK
  norm_num at hK

/-- A disk is smooth: it is not bent along a line, even with a continuous tangent plane. -/
theorem disk_ne_bent (K : KirbyTangle a c 1) :
    K.disk ≠ fun _ w => (1 + w.re / 8, w.im / 8, 1 + w.re * |w.re| / 8) := by
  intro e
  have h := K.areSpanningDisks.1 0
  rw [e] at h
  have h2 := ((h.snd.snd.comp Complex.ofRealCLM.contDiff).of_le (m := 2) (by norm_cast)).sub
    (contDiff_const (c := (1 : ℝ)))
  exact Real.not_contDiff_two_mul_abs (by
    simpa [Function.comp_def] using h2.mul (contDiff_const (c := (8 : ℝ))))

end StatementNotions.KirbyTangleSanity

end
