import Canon.Other.Proofs.Lemmas.Skein.RootOfUnity.TipShift
import Mathlib.Tactic.Module

/-!
# A strand may cross the core of a filled shell

If a functional on a skein module satisfies on a shell the relations of filling its inner side,
then two links that differ by the side on which one strand, framed along the core, passes the
core have the same value, as soon as `A ^ 4 - 1` is a unit.

Six crossings of a standard tip with loops, at the slopes `(1, 0)`, `(1, 1)` and `(0, 1)`, give
six linear equations between the values of the standard tips, which force the two tips by
`(1, 1 / 2)` and `(1, -1 / 2)` to agree.

## Main results

* `Canon.Skein.ShellTip.apply_mk_crossArc_eq`
-/

noncomputable section

open Real Set Filter
open scoped Manifold ContDiff Topology

namespace Canon.Skein.ShellTip

open LineKink (Space framed)

/-- A step of half a turn, with a whole or no turn along the core. -/
lemma isStep_of_eq {w : ℝ × ℝ} (k : ℤ) (hk : |k| ≤ 1) (n : ℤ) (h1 : w.1 = k)
    (h2 : w.2 = n + 1 / 2) (h3 : k ≠ 0 ∨ |w.2| ≤ 1 / 2) : IsStep w := by
  intro r hr ⟨m, hm⟩ ⟨j, hj⟩
  have hhalf : ∀ i : ℤ, (i : ℝ) ≠ n + 1 / 2 := fun i e => by
    have : ((2 * i : ℤ) : ℝ) = ((2 * n + 1 : ℤ) : ℝ) := by push_cast; linarith
    have := Int.cast_inj.1 this
    omega
  by_contra hr0
  rcases h3 with h3 | h3
  · have hk' : k = 1 ∨ k = -1 := by obtain ⟨a, b⟩ := abs_le.1 hk; omega
    obtain ⟨a, b⟩ := abs_le.1 hr
    rw [h1] at hm
    have hm1 : m = 1 ∨ m = -1 := by
      have hm0 : m ≠ 0 := fun e => hr0 (by rcases hk' with rfl | rfl <;> simpa [e] using hm)
      have hb : |(m : ℝ)| ≤ 1 := by
        rw [← hm, abs_mul]; rcases hk' with rfl | rfl <;> simpa using hr
      have : |m| ≤ 1 := by exact_mod_cast hb
      obtain ⟨c, e⟩ := abs_le.1 this
      omega
    rcases hk' with rfl | rfl <;> rcases hm1 with rfl | rfl <;> norm_num at hm <;>
      (first
        | (rw [show r = 1 by linarith, one_mul] at hj; exact hhalf j (hj.symm.trans h2))
        | (rw [show r = -1 by linarith] at hj
           exact hhalf (-j) (by push_cast; linarith)))
  · have hb : |(j : ℝ)| < 1 := by
      rw [← hj, abs_mul]
      calc |r| * |w.2| ≤ 1 * (1 / 2) := mul_le_mul hr h3 (abs_nonneg _) zero_le_one
        _ < 1 := by norm_num
    have hj0 : j = 0 := Int.abs_lt_one_iff.1 (by exact_mod_cast hb)
    rw [hj0, Int.cast_zero] at hj
    exact hhalf 0 (by
      rw [← h2, (mul_eq_zero.1 hj).resolve_left hr0]; simp)

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [T2Space M] [ChartedSpace H M] [IsManifold I ∞ M]
  {o : ManifoldOrientation I M} {R : Type*} [CommRing R] {A : Rˣ} {W : Type*} [AddCommGroup W]
  [Module R W] {ι : Torus × openUnitInterval → M} {G : SkeinModule o R A →ₗ[R] W}
  {C : Set (TangentBundle I M)} {p : ℝ × ℝ}

omit [FiniteDimensional ℝ E] [T2Space M] [IsManifold I ∞ M] in
/-- The same loop the other way. -/
lemma range_shellLine_neg (u : ℤ × ℤ) (c : ℝ × ℝ) :
    range (fun t => shellFramed I ι (shellLine (-u) c t)) =
      range (fun t => shellFramed I ι (shellLine u c t)) := by
  have e : ∀ t, shellLine (-u) c t = shellLine u c (-t) := fun t => by simp [shellLine]
  ext z
  constructor
  · rintro ⟨t, rfl⟩
    exact ⟨-t, by simp only [e]⟩
  · rintro ⟨t, rfl⟩
    exact ⟨-t, by simp only [e, neg_neg]⟩

variable (hs : ContMDiff (((𝓡 1).prod (𝓡 1)).prod 𝓘(ℝ)) I ∞ ι) (hi : Function.Injective ι)
  (ho : IsOrientationPreserving (thickeningOrientation Torus.orientation) o ι)
include hs hi ho

omit [FiniteDimensional ℝ E] [T2Space M] hs ho in
/-- A tip stays below the middle height. -/
lemma disjoint_cap_one {v : ℝ × ℝ} {L : FramedLink I M}
    (hL : HoldsArc (cap ι 3) C 3 (fun t => shellFramed I ι (stdTip p v t)) L) :
    Disjoint L.image (cap ι 1) := by
  refine disjoint_left.2 ?_
  rintro x ⟨z, hz, rfl⟩ hx
  rcases hL.2.subset hz with hC | ⟨t, ht, rfl⟩
  · refine hL.1.notMem_of_mem_left (mem_image_of_mem _ hC) ?_
    obtain ⟨q, hq, e⟩ := hx
    refine ⟨q, ?_, e⟩
    simp only [mem_ofPred_eq, Torus.Window.height] at hq ⊢
    linarith
  · have habs : |legHeight t| ≤ 1 :=
      (abs_legHeight_lt_one (R := 3) (by norm_num) (by norm_num) (abs_lt.2 ht).le).le
    have := (mem_cap_iff hi (show |((stdTip p v t).1) 2| ≤ 1 from habs)).1 hx
    change -((1 : ℝ) - 1) / 4 < legHeight t at this
    linarith [legHeight_nonpos t]

/-- One standard tip may take the place of another that differs by whole turns. -/
lemma exists_holdsArc_stdTip {v w : ℝ × ℝ} (hv : IsStep v) (hw : IsStep w)
    (hvw : ∃ m n : ℤ, w = (v.1 + m, v.2 + n)) {L : FramedLink I M}
    (hL : HoldsArc (cap ι 3) C 3 (fun t => shellFramed I ι (stdTip p v t)) L) :
    ∃ L' : FramedLink I M,
      HoldsArc (cap ι 3) C 3 (fun t => shellFramed I ι (stdTip p w t)) L' := by
  have hd : ∀ x, Function.Injective (mfderiv (((𝓡 1).prod (𝓡 1)).prod 𝓘(ℝ)) I ι x) :=
    fun x => (ho x).bijective.injective
  refine ((isTip_stdTip hv).isArc hs hi hd (by norm_num) (by norm_num)).exists_holdsArc
    ((isTip_stdTip hw).isArc hs hi hd (by norm_num) (by norm_num)) hL fun t ht => ?_
  obtain ⟨m, n, rfl⟩ := hvw
  rw [← Prod.mk.eta (p := stdTip p (v.1 + m, v.2 + n) t), ← Prod.mk.eta (p := stdTip p v t),
    show (stdTip p (v.1 + m, v.2 + n) t).2 = coreDir from
      (isLegFraming_std _).tipFrame_eq (by linarith),
    show (stdTip p v t).2 = coreDir from (isLegFraming_std _).tipFrame_eq (by linarith)]
  refine shellFramed_congr hs (shellPoint_eq_iff.2 ?_)
  rcases le_abs.1 ht with h | h
  · refine ⟨⟨⟨m, ?_⟩, n, ?_⟩, rfl⟩ <;>
      simp [stdTip, straightTip, tipArc, progress_of_ge (show 2 ≤ t by linarith)] <;> ring
  · refine ⟨⟨⟨0, ?_⟩, 0, ?_⟩, rfl⟩ <;>
      simp [stdTip, straightTip, tipArc, progress_of_le (show t ≤ -2 by linarith)]

/-- A loop over the middle of a standard tip, resolved into standard tips. -/
lemma exists_loop_eq {u : ℤ × ℤ} {v wa wb : ℝ × ℝ} (h : IsCross u v) (hwa : wa = v + dir u)
    (hwb : wb = v - dir u) (hsa : IsStep wa) (hsb : IsStep wb) {L La Lb : FramedLink I M}
    (hL : HoldsArc (cap ι 3) C 3 (fun t => shellFramed I ι (stdTip p v t)) L)
    (ha : HoldsArc (cap ι 3) C 3 (fun t => shellFramed I ι (stdTip p wa t)) La)
    (hb : HoldsArc (cap ι 3) C 3 (fun t => shellFramed I ι (stdTip p wb t)) Lb) :
    ∃ Lf : FramedLink I M, Lf.support = L.support ∪
        range (fun t => shellFramed I ι (shellLine u (p + (1 / 2 : ℝ) • v) t)) ∧
      SkeinModule.mk o R A Lf =
        ((A : R) * (((-A ^ 3) ^ turnCount v wa : Rˣ) : R)) • SkeinModule.mk o R A La +
          ((↑A⁻¹ : R) * (((-A ^ 3) ^ turnCount v wb : Rˣ) : R)) • SkeinModule.mk o R A Lb := by
  obtain ⟨Lf, Lx, hf, hx, hiso⟩ :=
    exists_crossing_link hs hi (fun x => (ho x).bijective.injective) h hL
  obtain ⟨Sa, hSa⟩ := exists_holdsArc_smoothTip hs hi ho h (.inl rfl) hL
  obtain ⟨Sb, hSb⟩ := exists_holdsArc_smoothTip hs hi ho h (.inr rfl) hL
  refine ⟨Lf, hf, ?_⟩
  rw [SkeinModule.mk_eq_mk_of_isIsotopic hiso, mk_crossing hs hi ho h hL hx hSa hSb,
    mk_smoothTip hs hi ho h (.inl rfl) (w := wa) (by simp [hwa, turnedStep]) hsa hSa ha,
    mk_smoothTip hs hi ho h (.inr rfl) (w := wb) (by simp [hwb, turnedStep, sub_eq_add_neg]) hsb
      hSb hb, smul_smul, smul_smul]

/-- The tips by `(1, 1 / 2)` and `(1, -1 / 2)` have one value. -/
theorem apply_mk_stdTip_eq (hA : IsUnit ((A : R) ^ 4 - 1)) (hG : ShellRelations ι G)
    {Lp Lm : FramedLink I M}
    (hp : HoldsArc (cap ι 3) C 3 (fun t => shellFramed I ι (stdTip p (1, 1 / 2) t)) Lp)
    (hm : HoldsArc (cap ι 3) C 3 (fun t => shellFramed I ι (stdTip p (1, -(1 / 2)) t)) Lm) :
    G (SkeinModule.mk o R A Lp) = G (SkeinModule.mk o R A Lm) := by
  have step : ∀ (k n : ℤ) (b : ℝ), |k| ≤ 1 → b = n + 1 / 2 → (k ≠ 0 ∨ |b| ≤ 1 / 2) →
      IsStep ((k : ℝ), b) := fun k n b hk hb h => isStep_of_eq k hk n rfl hb h
  have s1 : IsStep ((1 : ℝ), (1 / 2 : ℝ)) := by
    simpa using step 1 0 (1 / 2) (by norm_num) (by norm_num) (.inl (by norm_num))
  have s2 : IsStep ((1 : ℝ), (-(1 / 2) : ℝ)) := by
    simpa using step 1 (-1) (-(1 / 2)) (by norm_num) (by norm_num) (.inl (by norm_num))
  have s3 : IsStep ((-1 : ℝ), (1 / 2 : ℝ)) := by
    simpa using step (-1) 0 (1 / 2) (by norm_num) (by norm_num) (.inl (by norm_num))
  have s4 : IsStep ((-1 : ℝ), (-(1 / 2) : ℝ)) := by
    simpa using step (-1) (-1) (-(1 / 2)) (by norm_num) (by norm_num) (.inl (by norm_num))
  have s5 : IsStep ((1 : ℝ), (3 / 2 : ℝ)) := by
    simpa using step 1 1 (3 / 2) (by norm_num) (by norm_num) (.inl (by norm_num))
  have s6 : IsStep ((-1 : ℝ), (-(3 / 2) : ℝ)) := by
    simpa using step (-1) (-2) (-(3 / 2)) (by norm_num) (by norm_num) (.inl (by norm_num))
  have s7 : IsStep ((0 : ℝ), (1 / 2 : ℝ)) := by
    simpa using step 0 0 (1 / 2) (by norm_num) (by norm_num) (.inr (by norm_num))
  have s8 : IsStep ((0 : ℝ), (-(1 / 2) : ℝ)) := by
    simpa using step 0 (-1) (-(1 / 2)) (by norm_num) (by norm_num) (.inr (by norm_num))
  obtain ⟨Qp, hQp⟩ := exists_holdsArc_stdTip hs hi ho s1 s3 ⟨-2, 0, by norm_num⟩ hp
  obtain ⟨Qm, hQm⟩ := exists_holdsArc_stdTip hs hi ho s1 s4 ⟨-2, -1, by norm_num⟩ hp
  obtain ⟨P3, hP3⟩ := exists_holdsArc_stdTip hs hi ho s1 s5 ⟨0, 1, by norm_num⟩ hp
  obtain ⟨Q3, hQ3⟩ := exists_holdsArc_stdTip hs hi ho s1 s6 ⟨-2, -2, by norm_num⟩ hp
  obtain ⟨Np, hNp⟩ := exists_holdsArc_stdTip hs hi ho s1 s7 ⟨-1, 0, by norm_num⟩ hp
  obtain ⟨Nm, hNm⟩ := exists_holdsArc_stdTip hs hi ho s1 s8 ⟨-1, -1, by norm_num⟩ hp
  -- the six crossings
  have x1 : IsCross (1, 0) ((0 : ℝ), (1 / 2 : ℝ)) :=
    ⟨isCoprime_one_left, by norm_num, by norm_num, by norm_num, by norm_num,
      ⟨0, by norm_num⟩, s7⟩
  have x2 : IsCross (1, 1) ((0 : ℝ), (1 / 2 : ℝ)) :=
    ⟨isCoprime_one_left, by norm_num, by norm_num, by norm_num, by norm_num,
      ⟨0, by norm_num⟩, s7⟩
  have x3 : IsCross (-1, 0) ((0 : ℝ), (-(1 / 2) : ℝ)) :=
    ⟨⟨-1, 0, by norm_num⟩, by norm_num, by norm_num, by norm_num, by norm_num,
      ⟨-1, by norm_num⟩, s8⟩
  have x4 : IsCross (-1, -1) ((0 : ℝ), (-(1 / 2) : ℝ)) :=
    ⟨⟨-1, 0, by norm_num⟩, by norm_num, by norm_num, by norm_num, by norm_num,
      ⟨-1, by norm_num⟩, s8⟩
  have x5 : IsCross (0, -1) ((1 : ℝ), (1 / 2 : ℝ)) :=
    ⟨⟨0, -1, by norm_num⟩, by norm_num, by norm_num, by norm_num, by norm_num,
      ⟨0, by norm_num⟩, s1⟩
  have x6 : IsCross (0, 1) ((-1 : ℝ), (-(1 / 2) : ℝ)) :=
    ⟨isCoprime_one_right, by norm_num, by norm_num, by norm_num, by norm_num,
      ⟨-1, by norm_num⟩, s4⟩
  obtain ⟨F1, f1, e1⟩ := exists_loop_eq (A := A) hs hi ho x1 (wa := (1, 1 / 2))
    (wb := (-1, 1 / 2)) (by norm_num [dir]) (by norm_num [dir]) s1 s3 hNp hp hQp
  obtain ⟨F2, f2, e2⟩ := exists_loop_eq (A := A) hs hi ho x2 (wa := (1, 3 / 2))
    (wb := (-1, -(1 / 2))) (by norm_num [dir]) (by norm_num [dir]) s5 s4 hNp hP3 hQm
  obtain ⟨F3, f3, e3⟩ := exists_loop_eq (A := A) hs hi ho x3 (wa := (-1, -(1 / 2)))
    (wb := (1, -(1 / 2))) (by norm_num [dir]) (by norm_num [dir]) s4 s2 hNm hQm hm
  obtain ⟨F4, f4, e4⟩ := exists_loop_eq (A := A) hs hi ho x4 (wa := (-1, -(3 / 2)))
    (wb := (1, 1 / 2)) (by norm_num [dir]) (by norm_num [dir]) s6 s1 hNm hQ3 hp
  obtain ⟨F5, f5, e5⟩ := exists_loop_eq (A := A) hs hi ho x5 (wa := (1, -(1 / 2)))
    (wb := (1, 3 / 2)) (by norm_num [dir]) (by norm_num [dir]) s2 s5 hp hm hP3
  obtain ⟨F6, f6, e6⟩ := exists_loop_eq (A := A) hs hi ho x6 (wa := (-1, 1 / 2))
    (wb := (-1, -(3 / 2))) (by norm_num [dir]) (by norm_num [dir]) s3 s6 hQm hQp hQ3
  -- the relations of the filling
  rw [show ((-1 : ℤ), (0 : ℤ)) = -(1, 0) by simp, range_shellLine_neg] at f3
  rw [show ((-1 : ℤ), (-1 : ℤ)) = -(1, 1) by simp, range_shellLine_neg] at f4
  rw [show ((0 : ℤ), (-1 : ℤ)) = -(0, 1) by simp, range_shellLine_neg] at f5
  have r12 := hG.framed _ Np F2 F1 (disjoint_cap_one hi hNp) f2 f1
  have r34 := hG.framed _ Nm F4 F3 (disjoint_cap_one hi hNm) f4 f3
  have r5 := hG.disc _ Lp F5 (disjoint_cap_one hi hp) f5
  have r6 := hG.disc _ Qm F6 (disjoint_cap_one hi hQm) f6
  have t0 : turnCount ((0 : ℝ), (1 / 2 : ℝ)) ((1 : ℝ), (1 / 2 : ℝ)) = 0 := by norm_num [turnCount]
  have t1 : turnCount ((0 : ℝ), (1 / 2 : ℝ)) ((-1 : ℝ), (1 / 2 : ℝ)) = 0 := by norm_num [turnCount]
  have t2 : turnCount ((0 : ℝ), (1 / 2 : ℝ)) ((1 : ℝ), (3 / 2 : ℝ)) = 0 := by norm_num [turnCount]
  have t3 : turnCount ((0 : ℝ), (1 / 2 : ℝ)) ((-1 : ℝ), (-(1 / 2) : ℝ)) = 1 := by
    norm_num [turnCount]
  have t4 : turnCount ((0 : ℝ), (-(1 / 2) : ℝ)) ((-1 : ℝ), (-(1 / 2) : ℝ)) = 0 := by
    norm_num [turnCount]
  have t5 : turnCount ((0 : ℝ), (-(1 / 2) : ℝ)) ((1 : ℝ), (-(1 / 2) : ℝ)) = 0 := by
    norm_num [turnCount]
  have t6 : turnCount ((0 : ℝ), (-(1 / 2) : ℝ)) ((-1 : ℝ), (-(3 / 2) : ℝ)) = 0 := by
    norm_num [turnCount]
  have t7 : turnCount ((0 : ℝ), (-(1 / 2) : ℝ)) ((1 : ℝ), (1 / 2 : ℝ)) = 1 := by
    norm_num [turnCount]
  have t8 : turnCount ((1 : ℝ), (1 / 2 : ℝ)) ((1 : ℝ), (-(1 / 2) : ℝ)) = -1 := by
    norm_num [turnCount]
  have t9 : turnCount ((1 : ℝ), (1 / 2 : ℝ)) ((1 : ℝ), (3 / 2 : ℝ)) = 0 := by norm_num [turnCount]
  have t10 : turnCount ((-1 : ℝ), (-(1 / 2) : ℝ)) ((-1 : ℝ), (1 / 2 : ℝ)) = -1 := by
    norm_num [turnCount]
  have t11 : turnCount ((-1 : ℝ), (-(1 / 2) : ℝ)) ((-1 : ℝ), (-(3 / 2) : ℝ)) = 0 := by
    norm_num [turnCount]
  rw [t0, t1] at e1
  rw [t2, t3] at e2
  rw [t4, t5] at e3
  rw [t6, t7] at e4
  rw [t8, t9] at e5
  rw [t10, t11] at e6
  simp only [zpow_zero, zpow_one, zpow_neg_one, Units.val_one, mul_one] at e1 e2 e3 e4 e5 e6
  have hc : ((-A ^ 3 : Rˣ) : R) = -(A : R) ^ 3 := by simp
  have hc' : (((-A ^ 3)⁻¹ : Rˣ) : R) = -(↑A⁻¹ : R) ^ 3 := by simp
  rw [hc] at e2 e4
  rw [hc'] at e5 e6
  rw [e1, e2] at r12
  rw [e3, e4] at r34
  rw [e5] at r5
  rw [e6] at r6
  simp only [map_add, map_smul, smul_add, smul_smul] at r12 r34 r5 r6
  -- the scalars
  set a := (A : R) with ha
  set a' := (↑A⁻¹ : R) with ha'
  have h1 : a * a' = 1 := Units.mul_inv A
  have i1 : a' * -a ^ 3 = -a ^ 2 := by linear_combination -(a ^ 2) * h1
  have i2 : -a ^ 3 * a = -a ^ 4 := by ring
  have i3 : -a ^ 3 * a' = -a ^ 2 := by linear_combination -(a ^ 2) * h1
  rw [i1, i2, i3] at r12 r34
  have r5' := congrArg (fun z => a ^ 2 • z) r5
  have r6' := congrArg (fun z => a ^ 2 • z) r6
  simp only [smul_add, smul_smul] at r5' r6'
  have i4 : a ^ 2 * (a * -a' ^ 3) = -1 := by
    linear_combination -(1 + a * a' + (a * a') ^ 2) * h1
  have i5 : a ^ 2 * a' = a := by linear_combination a * h1
  have i6 : a ^ 2 * (-a ^ 2 - a' ^ 2) = -a ^ 4 - 1 := by
    linear_combination -(1 + a * a') * h1
  rw [i4, i5, i6] at r5' r6'
  have key : (a ^ 4 - 1) • (G (SkeinModule.mk o R A Lp) - G (SkeinModule.mk o R A Lm)) = 0 := by
    linear_combination (norm := module) -(r5' - r12) + a ^ 2 • (r6' - r34)
  rwa [hA.smul_eq_zero, sub_eq_zero] at key

omit hs hi ho in
/-- **The tip lemma.** -/
theorem apply_mk_crossArc_eq (hι : Topology.IsOpenEmbedding ι)
    (hs : ContMDiff (((𝓡 1).prod (𝓡 1)).prod 𝓘(ℝ)) I ∞ ι)
    (ho : IsOrientationPreserving (thickeningOrientation Torus.orientation) o ι)
    (hA : IsUnit ((A : R) ^ 4 - 1)) (hG : ShellRelations ι G) {Lp Lm : FramedLink I M}
    (hp : HoldsArc (cap ι 4) C 4 (fun t => shellFramed I ι (crossArc p (1 / 2) t)) Lp)
    (hm : HoldsArc (cap ι 4) C 4 (fun t => shellFramed I ι (crossArc p (-(1 / 2)) t)) Lm) :
    G (SkeinModule.mk o R A Lp) = G (SkeinModule.mk o R A Lm) := by
  obtain ⟨L₁, hL₁, e₁⟩ := exists_shifted (𝕜 := R) (A := A) hs hι.injective ho (.inl rfl) hp
  obtain ⟨L₂, hL₂, e₂⟩ := exists_shifted (𝕜 := R) (A := A) hs hι.injective ho (.inr rfl) hm
  rw [e₁, e₂]
  exact apply_mk_stdTip_eq hs hι.injective ho hA hG hL₁ hL₂

end Canon.Skein.ShellTip
