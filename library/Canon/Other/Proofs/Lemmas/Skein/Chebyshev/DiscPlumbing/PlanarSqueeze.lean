import Canon.Other.Proofs.Lemmas.Skein.Chebyshev.DiscPlumbing.Clamp
import Canon.Other.Proofs.Lemmas.Skein.Chebyshev.DiscPlumbing.LobeChart
import Canon.Other.Proofs.Lemmas.Skein.Chebyshev.DiscPlumbing.Spine
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Geometry.Manifold.SmoothApprox
import Mathlib.Topology.MetricSpace.Thickening
import Mathlib.LinearAlgebra.Determinant

/-!
# Squeezing the twice-punctured disc onto its spine

For every neighbourhood of the spine there is a smooth family of injective maps of the
twice-punctured disc with positive Jacobian that starts at the identity, fixes the spine and ends
inside the neighbourhood: the outside is pulled in by clamping both coordinates, then the inside
of each lobe is pushed away from its puncture.
-/

noncomputable section

open Real Set Filter Function
open scoped ContDiff Topology

namespace Canon.Skein.DiscPlumbing

open TwicePuncturedDisc
open Plumbing (radiusSq)

/-- A map `(x, y) ↦ (x, f x y)` of the plane has injective differential where the partial
derivative in `y` does not vanish. -/
lemma injective_fderiv_fibrewise {f : ℝ × ℝ → ℝ} {p : ℝ × ℝ} (hf : DifferentiableAt ℝ f p)
    (hd : deriv (fun y => f (p.1, y)) p.2 ≠ 0) :
    Injective (fderiv ℝ (fun q : ℝ × ℝ => (q.1, f q)) p) := by
  rw [(hasFDerivAt_fst.prodMk hf.hasFDerivAt).fderiv, injective_iff_map_eq_zero]
  intro v hv
  have h1 : v.1 = 0 := congrArg Prod.fst hv
  have h2 : fderiv ℝ f p v = 0 := congrArg Prod.snd hv
  have hline : HasDerivAt (fun y => f (p.1, y)) (fderiv ℝ f p (0, 1)) p.2 :=
    hf.hasFDerivAt.comp_hasDerivAt p.2 ((hasDerivAt_const p.2 p.1).prodMk (hasDerivAt_id p.2))
  rw [hline.deriv] at hd
  have hv' : v = v.2 • ((0 : ℝ), (1 : ℝ)) := by ext <;> simp [h1]
  rw [hv', map_smul, smul_eq_mul, mul_eq_zero] at h2
  exact Prod.ext h1 (h2.resolve_right hd)

/-- The points on or inside the spine, for the height `H`. -/
def filled (H : ℝ → ℝ) : Set (ℝ × ℝ) := {p | |p.1| ≤ spineWidth ∧ |p.2| ≤ H p.1}

/-- The pull at time `θ`, with half-height `G`, half-width `g` and margin `l`. -/
def pull (G : ℝ → ℝ) (g l θ : ℝ) (p : ℝ × ℝ) : ℝ × ℝ :=
  (clamp g l θ p.1, clamp (G p.1) l θ p.2)

/-- The half-width of the spine is less than the radius of the disc. -/
lemma spineWidth_sq_lt : spineWidth ^ 2 < 40 / 9 := squeezeX_sq_lt _

/-- Every neighbourhood of the filled spine contains all pulled points. -/
theorem exists_pull {U : Set (ℝ × ℝ)} (hU : IsOpen U) {H : ℝ → ℝ} (hHc : Continuous H)
    (hH0 : ∀ x, 0 ≤ H x ∧ H x ≤ 1 / 2) (hHw : ∀ x, spineWidth ≤ |x| → H x = 0)
    (hFU : filled H ⊆ U) :
    ∃ (G : ℝ → ℝ) (g l : ℝ), ContDiff ℝ ∞ G ∧ 0 < l ∧ spineWidth ≤ g ∧ (∀ x, H x ≤ G x) ∧
      ∀ p, pull G g l 1 p ∈ U := by
  have hF : IsCompact (filled H) := by
    refine ((isCompact_Icc (a := (-spineWidth, -(1 / 2 : ℝ)))
      (b := (spineWidth, (1 / 2 : ℝ))))).of_isClosed_subset
      ((isClosed_le continuous_fst.abs continuous_const).inter
        (isClosed_le continuous_snd.abs (hHc.comp continuous_fst))) fun p hp => ?_
    obtain ⟨h1, h2⟩ := hp
    have h2' := abs_le.1 (h2.trans (hH0 _).2)
    have h1' := abs_le.1 h1
    exact ⟨⟨h1'.1, h2'.1⟩, h1'.2, h2'.2⟩
  obtain ⟨η, hη, hηU⟩ := hF.exists_thickening_subset_open hU hFU
  obtain ⟨G, hG, hGH, -⟩ := (hHc.add continuous_const).exists_contDiff_approx (ε := fun _ => η / 4)
    (f := fun x => H x + η / 2) ⊤ continuous_const fun _ => by positivity
  have hG' : ∀ x, H x + η / 4 < G x ∧ G x < H x + 3 * η / 4 := fun x => by
    have := hGH x
    rw [Real.dist_eq, abs_lt] at this
    constructor <;> linarith [this.1, this.2]
  have hB := bendDown_spec.1
  set l := η / (8 * bendBound) with hl
  have hl0 : 0 < l := by positivity
  have hlB : l * bendBound = η / 8 := by rw [hl]; field_simp
  have hw0 : 0 < spineWidth := two_lt_spineWidth.trans' (by norm_num)
  refine ⟨G, spineWidth + η / 2, l, hG, hl0, by linarith, fun x => by linarith [(hG' x).1],
    fun p => hηU ?_⟩
  have hg0 : 0 ≤ G p.1 := by linarith [(hG' p.1).1, (hH0 p.1).1]
  have hy := abs_clamp_one_lt hg0 hl0 p.2
  have hx := abs_clamp_one_lt (show 0 ≤ spineWidth + η / 2 by linarith) hl0 p.1
  have hy' : |(pull G (spineWidth + η / 2) l 1 p).2| < H p.1 + η := by
    show |clamp (G p.1) l 1 p.2| < _
    linarith [(hG' p.1).2]
  rw [Metric.mem_thickening_iff]
  rcases le_or_gt |p.1| spineWidth with hw | hw
  · have hq1 : (pull G (spineWidth + η / 2) l 1 p).1 = p.1 :=
      clamp_eq_self hl0 1 (by linarith)
    set y := (pull G (spineWidth + η / 2) l 1 p).2
    refine ⟨(p.1, max (-H p.1) (min y (H p.1))), ⟨hw, ?_⟩, ?_⟩
    · exact abs_le.2 ⟨le_max_left _ _, max_le (by linarith [(hH0 p.1).1]) (min_le_right _ _)⟩
    · rw [Prod.dist_eq, hq1, dist_self, max_lt_iff, Real.dist_eq]
      refine ⟨hη, ?_⟩
      rw [abs_lt] at hy' ⊢
      rcases max_cases (-H p.1) (min y (H p.1)) with ⟨e, h⟩ | ⟨e, h⟩ <;>
        rcases min_cases y (H p.1) with ⟨e', h'⟩ | ⟨e', h'⟩ <;>
        simp only [e'] at * <;> constructor <;> linarith [(hH0 p.1).1]
  · rw [hHw _ hw.le, zero_add] at hy'
    have hmono := strictMono_clamp (show 0 ≤ spineWidth + η / 2 by linarith) hl0
      (right_mem_Icc.2 (zero_le_one (α := ℝ)))
    have hfix := fun {x : ℝ} (h : |x| ≤ spineWidth) =>
      clamp_eq_self (g := spineWidth + η / 2) hl0 1 (show |x| ≤ spineWidth + η / 2 by linarith)
    rw [abs_lt] at hx hy'
    rcases lt_abs.1 hw with h | h
    · have h1 := hmono h
      rw [hfix (abs_of_pos hw0).le] at h1
      refine ⟨(spineWidth, 0), ⟨(abs_of_pos hw0).le, by simpa using (hH0 _).1⟩, ?_⟩
      rw [Prod.dist_eq, max_lt_iff, Real.dist_eq, Real.dist_eq, abs_lt, sub_zero, abs_lt]
      show (_ < clamp _ l 1 p.1 - _ ∧ clamp _ l 1 p.1 - _ < _) ∧ _
      exact ⟨⟨by linarith, by linarith⟩, hy'⟩
    · have h1 := hmono (show p.1 < -spineWidth by linarith)
      rw [hfix (x := -spineWidth) (by rw [abs_neg, abs_of_pos hw0])] at h1
      refine ⟨(-spineWidth, 0), ⟨by rw [abs_neg, abs_of_pos hw0], by simpa using (hH0 _).1⟩, ?_⟩
      rw [Prod.dist_eq, max_lt_iff, Real.dist_eq, Real.dist_eq, abs_lt, sub_zero, abs_lt]
      show (_ < clamp _ l 1 p.1 - _ ∧ clamp _ l 1 p.1 - _ < _) ∧ _
      exact ⟨⟨by linarith, by linarith⟩, hy'⟩

/-- **The planar squeeze.** Every open set about the spine receives the twice-punctured disc by a
smooth family of injective maps with injective differentials that starts at the identity and fixes
the spine. -/
theorem exists_planar_squeeze {W : Set (ℝ × ℝ)} (hW : IsOpen W) (hsW : spine ⊆ W) :
    ∃ S : ℝ → ℝ × ℝ → ℝ × ℝ,
      (∀ s, ∀ p ∈ twicePuncturedDisc, S s p ∈ twicePuncturedDisc) ∧
      (∀ s, ∀ p ∈ twicePuncturedDisc,
        ContDiffAt ℝ ∞ (fun q : ℝ × (ℝ × ℝ) => S q.1 q.2) (s, p)) ∧
      (∀ p, S 0 p = p) ∧ (∀ s, InjOn (S s) (twicePuncturedDisc : Set (ℝ × ℝ))) ∧
      (∀ s, ∀ p ∈ twicePuncturedDisc, 0 < (fderiv ℝ (S s) p).det) ∧
      (∀ p ∈ twicePuncturedDisc, S 1 p ∈ W) ∧ ∀ s, ∀ p ∈ spine, S s p = p := by
  obtain ⟨H, hHc, hHneg, hH0, hHwin, hHw, hHpos, hspine⟩ := exists_height
  have ha := holeScale_div_four_lt
  have ha0 : 0 < holeScale / 4 := by linarith [holeScale_pos]
  have h2w := two_lt_spineWidth
  -- the open lobes and the points of the filled spine outside the neighbourhood
  set O : Set (ℝ × ℝ) :=
    {p | holeScale / 4 < |p.1| ∧ |p.1| < spineWidth ∧ |p.2| < H p.1} with hOdef
  have hO : IsOpen O := (isOpen_lt continuous_const continuous_fst.abs).inter
    ((isOpen_lt continuous_fst.abs continuous_const).inter
      (isOpen_lt continuous_snd.abs (hHc.comp continuous_fst)))
  have hFWO : filled H ⊆ W ∪ O := fun p ⟨h1, h2⟩ => by
    rcases le_or_gt |p.1| (holeScale / 4) with h | h
    · exact .inl (hsW ((hspine p).2 (.inl ⟨h, (hHwin _ h) ▸ h2⟩)))
    rcases h2.lt_or_eq with h3 | h3
    · refine .inr ⟨h, h1.lt_of_ne fun e => ?_, h3⟩
      rw [hHw _ e.ge] at h3
      exact absurd h3 (not_lt.2 (abs_nonneg _))
    · exact .inl (hsW ((hspine p).2 (.inr ⟨h.le, h1, h3⟩)))
  obtain ⟨G, g, l, hG, hl, hg, hGH, hGU⟩ := exists_pull (hW.union hO) hHc hH0 hHw hFWO
  have hFcompact : IsCompact (filled H \ W) := by
    refine ((isCompact_Icc (a := (-spineWidth, -(1 / 2 : ℝ)))
      (b := (spineWidth, (1 / 2 : ℝ))))).of_isClosed_subset
      (((isClosed_le continuous_fst.abs continuous_const).inter
        (isClosed_le continuous_snd.abs (hHc.comp continuous_fst))).sdiff hW) fun p hp => ?_
    have h2' := abs_le.1 (hp.1.2.trans (hH0 _).2)
    have h1' := abs_le.1 hp.1.1
    exact ⟨⟨h1'.1, h2'.1⟩, h1'.2, h2'.2⟩
  set K : Set (ℝ × ℝ) :=
    insert (2, 0) ((fun p : ℝ × ℝ => (|p.1|, |p.2|)) '' (filled H \ W)) with hKdef
  have hK : IsCompact K := (hFcompact.image (continuous_fst.abs.prodMk continuous_snd.abs)).insert _
  have hKO : ∀ p ∈ K, holeScale / 4 < p.1 ∧ p.1 < spineWidth ∧ 0 ≤ p.2 ∧ p.2 < H p.1 := by
    rintro p (rfl | ⟨q, ⟨hq, hqW⟩, rfl⟩)
    · exact ⟨by linarith, h2w, le_rfl, hHpos 2 (by rw [abs_two]; exact h2w)⟩
    · obtain ⟨h1, h2, h3⟩ := (hFWO hq).resolve_left hqW
      refine ⟨h1, h2, abs_nonneg _, ?_⟩
      rcases abs_choice q.1 with e | e <;> simp only [e, hHneg] <;> exact h3
  -- the chart of the right lobe
  obtain ⟨x₀, hx₀, hx₀min⟩ := hK.exists_isMinOn (insert_nonempty _ _) continuous_fst.continuousOn
  obtain ⟨x₁, hx₁, hx₁max⟩ := hK.exists_isMaxOn (insert_nonempty _ _) continuous_fst.continuousOn
  set lft := (holeScale / 4 + x₀.1) / 2 with hlfte
  set rgt := (spineWidth + x₁.1) / 2 with hrgte
  have hlft : x₀.1 ≤ 2 := hx₀min (mem_insert _ _)
  have hrgt : (2 : ℝ) ≤ x₁.1 := hx₁max (mem_insert _ _)
  have hl0 := hKO x₀ hx₀
  have hr1 := hKO x₁ hx₁
  obtain ⟨y₀, hy₀, hy₀min⟩ := (isCompact_Icc (a := lft) (b := rgt)).exists_isMinOn
    (nonempty_Icc.2 (show (holeScale / 4 + x₀.1) / 2 ≤ (spineWidth + x₁.1) / 2 by
      linarith [hl0.1, hr1.2.1])) hHc.continuousOn
  obtain ⟨k₀, hk₀, hk₀min⟩ := hK.exists_isMinOn (insert_nonempty _ _)
    ((hHc.comp continuous_fst).sub continuous_snd).continuousOn
  set ε := min (H y₀) (H k₀.1 - k₀.2)
  have hε : 0 < ε := lt_min (hHpos y₀ (abs_lt.2 ⟨by linarith [hy₀.1, hl0.1], by
    linarith [hy₀.2, hr1.2.1]⟩)) (by linarith [(hKO k₀ hk₀).2.2.2])
  obtain ⟨T, hT, hTH, -⟩ := (hHc.sub continuous_const).exists_contDiff_approx
    (ε := fun _ => ε / 2) (f := fun x => H x - ε / 2) ⊤ continuous_const fun _ => by positivity
  have hT' : ∀ x, H x - ε < T x ∧ T x < H x := fun x => by
    have := hTH x
    rw [Real.dist_eq, abs_lt] at this
    constructor <;> linarith [this.1, this.2]
  let L : LobeChart :=
    ⟨lft, rgt, T, by linarith [hl0.1], by linarith [hr1.2.1], hT, fun x hx => by
      have := hy₀min (Ioo_subset_Icc_self hx)
      linarith [(hT' x).1, min_le_left (H y₀) (H k₀.1 - k₀.2),
        show H y₀ ≤ H x from hy₀min (Ioo_subset_Icc_self hx)]⟩
  have hKL : K ⊆ L.region := fun p hp => by
    obtain ⟨h1, h2, h3, h4⟩ := hKO p hp
    refine ⟨⟨?_, ?_⟩, ?_⟩
    · show lft < p.1
      linarith [show x₀.1 ≤ p.1 from hx₀min hp, hl0.1]
    · show p.1 < rgt
      linarith [show p.1 ≤ x₁.1 from hx₁max hp, hr1.2.1]
    · show |p.2| < T p.1
      rw [abs_of_nonneg h3]
      linarith [(hT' p.1).1, min_le_right (H y₀) (H k₀.1 - k₀.2),
        show H k₀.1 - k₀.2 ≤ H p.1 - p.2 from hk₀min hp]
  have hLO : ∀ p ∈ L.region, holeScale / 4 < p.1 ∧ p.1 < spineWidth ∧ |p.2| < H p.1 :=
    fun p ⟨⟨h1, h2⟩, h3⟩ => by
      change lft < p.1 at h1
      change p.1 < rgt at h2
      exact ⟨by linarith [hl0.1], by linarith [hr1.2.1], h3.trans (hT' _).2⟩
  have hcont : ContinuousOn (fun p => radiusSq (L.coord p)) K := fun p hp =>
    (Plumbing.contDiff_radiusSq.continuous.continuousAt.comp
      (L.contDiffAt_coord (hKL hp)).continuousAt).continuousWithinAt
  obtain ⟨R, hR⟩ := hK.exists_bound_of_continuousOn hcont
  obtain ⟨P, hP⟩ := Plumbing.exists_push (R + 1)
  -- the family
  have hτ : ∀ s, smoothTransition s ∈ Icc (0 : ℝ) 1 := fun s =>
    ⟨smoothTransition.nonneg s, smoothTransition.le_one s⟩
  have hG0 : ∀ x, 0 ≤ G x := fun x => (hH0 x).1.trans (hGH x)
  have hg0 : 0 ≤ g := by linarith
  let f : ℝ → ℝ × ℝ → ℝ × ℝ := fun s => pull G g l (smoothTransition s)
  let S : ℝ → ℝ × ℝ → ℝ × ℝ := fun s p => -L.push P s (-L.push P s (f s p))
  have hfixF : ∀ s p, |p.1| ≤ spineWidth → |p.2| ≤ H p.1 → f s p = p := fun s p h1 h2 =>
    Prod.ext (clamp_eq_self hl _ (h1.trans hg)) (clamp_eq_self hl _ (h2.trans (hGH _)))
  have hfinj : ∀ s, Injective (f s) := fun s p q h => by
    have h1 : p.1 = q.1 := (strictMono_clamp hg0 hl (hτ s)).injective (congrArg Prod.fst h)
    have h2 : clamp (G p.1) l (smoothTransition s) p.2 = clamp (G q.1) l (smoothTransition s) q.2 :=
      congrArg Prod.snd h
    rw [← h1] at h2
    exact Prod.ext h1 ((strictMono_clamp (hG0 _) hl (hτ s)).injective h2)
  have hfD : ∀ s, ∀ p ∈ twicePuncturedDisc, f s p ∈ twicePuncturedDisc := fun s p hp => by
    obtain ⟨hlt, hr, hl'⟩ := mem_twicePuncturedDisc.1 hp
    refine mem_twicePuncturedDisc.2 ⟨?_, fun h => ?_, fun h => ?_⟩
    · exact lt_of_le_of_lt (add_le_add (sq_le_sq.2 (abs_clamp_le hg0 hl (hτ s) p.1))
        (sq_le_sq.2 (abs_clamp_le (hG0 _) hl (hτ s) p.2))) hlt
    · exact hr (hfinj s (h.trans (hfixF s (2, 0) (by rw [abs_two]; exact h2w.le)
        (by simpa using (hH0 2).1)).symm))
    · exact hl' (hfinj s (h.trans (hfixF s (-2, 0) (by rw [abs_neg, abs_two]; exact h2w.le)
        (by simpa using (hH0 (-2)).1)).symm))
  have hpushD : ∀ s, ∀ p ∈ twicePuncturedDisc, L.push P s p ∈ twicePuncturedDisc := fun s p hp => by
    obtain ⟨hlt, hr, hl'⟩ := mem_twicePuncturedDisc.1 hp
    by_cases h : p ∈ L.region
    · obtain ⟨h1, h2, h3⟩ := hLO _ ((L.push_mem_region P s).2 h)
      refine mem_twicePuncturedDisc.2 ⟨?_, L.push_ne_centre P s hr, fun e => ?_⟩
      · have h3' : (L.push P s p).2 ^ 2 ≤ (1 / 2) ^ 2 := by
          rw [← sq_abs]
          exact pow_le_pow_left₀ (abs_nonneg _) (h3.le.trans (hH0 _).2) 2
        nlinarith [spineWidth_sq_lt]
      · rw [e] at h1
        simp only at h1
        linarith
    · rwa [L.push_of_notMem P h]
  have hnegD : ∀ p : ℝ × ℝ, p ∈ twicePuncturedDisc → -p ∈ twicePuncturedDisc := fun p hp => by
    obtain ⟨hlt, hr, hl'⟩ := mem_twicePuncturedDisc.1 hp
    refine mem_twicePuncturedDisc.2 ⟨by simpa using hlt, fun e => hl' ?_, fun e => hr ?_⟩ <;>
      exact neg_eq_iff_eq_neg.1 e |>.trans (by simp)
  have hne : ∀ {p : ℝ × ℝ}, p ∈ twicePuncturedDisc → p ≠ (2, 0) := fun hp =>
    (mem_twicePuncturedDisc.1 hp).2.1
  have hSD : ∀ s, ∀ p ∈ twicePuncturedDisc, S s p ∈ twicePuncturedDisc := fun s p hp =>
    hnegD _ (hpushD s _ (hnegD _ (hpushD s _ (hfD s p hp))))
  have hpsm : ∀ s, ∀ p ∈ twicePuncturedDisc,
      ContDiffAt ℝ ∞ (fun q : ℝ × (ℝ × ℝ) => L.push P q.1 q.2) (s, p) := fun s p hp =>
    L.contDiffAt_push P s (hne hp)
  have hfsm : ContDiff ℝ ∞ fun q : ℝ × (ℝ × ℝ) => f q.1 q.2 := by
    have hθ : ContDiff ℝ ∞ fun q : ℝ × (ℝ × ℝ) => smoothTransition q.1 :=
      smoothTransition.contDiff.comp contDiff_fst
    have h1 := (contDiff_clamp l).comp
      ((contDiff_const (c := g)).prodMk (hθ.prodMk (contDiff_fst.comp contDiff_snd)))
    have h2 := (contDiff_clamp l).comp
      ((hG.comp (contDiff_fst.comp contDiff_snd)).prodMk
          (hθ.prodMk (contDiff_snd.comp contDiff_snd)))
    exact h1.prodMk h2
  have hSsm : ∀ s, ∀ p ∈ twicePuncturedDisc,
      ContDiffAt ℝ ∞ (fun q : ℝ × (ℝ × ℝ) => S q.1 q.2) (s, p) := fun s p hp => by
    have h1 : ContDiffAt ℝ ∞ (fun q : ℝ × (ℝ × ℝ) => (q.1, f q.1 q.2)) (s, p) :=
      contDiffAt_fst.prodMk hfsm.contDiffAt
    have h2 : ContDiffAt ℝ ∞ (fun q : ℝ × (ℝ × ℝ) => (q.1, -L.push P q.1 (f q.1 q.2))) (s, p) :=
      contDiffAt_fst.prodMk
        (ContDiffAt.comp (s, p) (g := fun q : ℝ × (ℝ × ℝ) => L.push P q.1 q.2)
          (f := fun q : ℝ × (ℝ × ℝ) => (q.1, f q.1 q.2)) (hpsm s _ (hfD s p hp)) h1).neg
    exact (ContDiffAt.comp (s, p) (g := fun q : ℝ × (ℝ × ℝ) => L.push P q.1 q.2)
      (f := fun q : ℝ × (ℝ × ℝ) => (q.1, -L.push P q.1 (f q.1 q.2)))
      (hpsm s _ (hnegD _ (hpushD s _ (hfD s p hp)))) h2).neg
  have hS0 : ∀ p, S 0 p = p := fun p => by
    have : f 0 p = p := by simp [f, pull, clamp_zero]
    simp [S, this, L.push_zero P]
  have hSd : ∀ s, ∀ p ∈ twicePuncturedDisc, Injective (fderiv ℝ (S s) p) := fun s p hp => by
    have hfd : DifferentiableAt ℝ (f s) p :=
      (hfsm.comp (contDiff_const.prodMk contDiff_id)).differentiable (by simp) p
    have hpd : ∀ q ∈ twicePuncturedDisc, DifferentiableAt ℝ (fun q => -L.push P s q) q :=
      fun q hq => (((hpsm s q hq).comp q (contDiffAt_const.prodMk contDiffAt_id)).differentiableAt
        (by simp)).neg
    have hpi : ∀ q ∈ twicePuncturedDisc, Injective (fderiv ℝ (fun q => -L.push P s q) q) :=
      fun q hq => by
        rw [fderiv_fun_neg]
        exact fun a b h => L.injective_fderiv_push P s (hne hq) (neg_injective h)
    have hfi : Injective (fderiv ℝ (f s) p) := by
      have hd2 : DifferentiableAt ℝ (fun q : ℝ × ℝ => clamp (G q.1) l (smoothTransition s) q.2) p :=
        hfd.snd
      have hv := injective_fderiv_fibrewise hd2 (deriv_clamp_pos (hG0 p.1) hl (hτ s) p.2).ne'
      let c : ℝ → ℝ := clamp g l (smoothTransition s)
      have hc : Differentiable ℝ c :=
        ((contDiff_clamp l).comp ((contDiff_const (c := g)).prodMk
          ((contDiff_const (c := smoothTransition s)).prodMk contDiff_id))).differentiable (by simp)
      set q : ℝ × ℝ := (p.1, clamp (G p.1) l (smoothTransition s) p.2)
      have ho : HasFDerivAt (fun q : ℝ × ℝ => (c q.1, q.2))
          (((deriv c q.1) • ContinuousLinearMap.fst ℝ ℝ ℝ).prod (ContinuousLinearMap.snd ℝ ℝ ℝ))
          q :=
        ((hc q.1).hasDerivAt.comp_hasFDerivAt q hasFDerivAt_fst).prodMk hasFDerivAt_snd
      have hcomp := ho.comp p
        ((differentiableAt_fst.prodMk hd2).hasFDerivAt :
          HasFDerivAt (fun q : ℝ × ℝ => (q.1, clamp (G q.1) l (smoothTransition s) q.2)) _ p)
      rw [show f s = (fun q : ℝ × ℝ => (c q.1, q.2)) ∘
        fun q : ℝ × ℝ => (q.1, clamp (G q.1) l (smoothTransition s) q.2) from rfl, hcomp.fderiv,
        ContinuousLinearMap.coe_comp]
      refine Injective.comp (fun a b hab => ?_) hv
      exact Prod.ext (mul_left_cancel₀ (deriv_clamp_pos hg0 hl (hτ s) p.1).ne'
        (congrArg Prod.fst hab)) (congrArg Prod.snd hab :)
    rw [show S s = (fun q => -L.push P s q) ∘ ((fun q => -L.push P s q) ∘ f s) from rfl,
      fderiv_comp p (hpd (-L.push P s (f s p)) (hnegD _ (hpushD s _ (hfD s p hp))))
        ((hpd _ (hfD s p hp)).comp p hfd),
      fderiv_comp p (hpd _ (hfD s p hp)) hfd]
    simp only [ContinuousLinearMap.coe_comp]
    exact (hpi _ (hnegD _ (hpushD s _ (hfD s p hp)))).comp ((hpi _ (hfD s p hp)).comp hfi)
  refine ⟨S, hSD, hSsm, hS0, fun s p hp q hq h => ?_, fun s p hp => ?_, fun p hp => ?_,
    fun s p hp => ?_⟩
  · exact hfinj s (L.injOn_push P s (hne (hfD s p hp)) (hne (hfD s q hq)) (neg_injective
      (L.injOn_push P s (hne (hnegD _ (hpushD s _ (hfD s p hp))))
        (hne (hnegD _ (hpushD s _ (hfD s q hq)))) (neg_injective h))))
  · -- the Jacobian is continuous in time, never zero, and one at the start
    have hsl : ∀ t, fderiv ℝ (S t) p =
        (fderiv ℝ (fun q : ℝ × (ℝ × ℝ) => S q.1 q.2) (t, p)).comp
          (ContinuousLinearMap.inr ℝ ℝ (ℝ × ℝ)) := fun t =>
      (((hSsm t p hp).differentiableAt (by simp)).hasFDerivAt.comp p
        ((hasFDerivAt_const t p).prodMk (hasFDerivAt_id p))).fderiv
    have hc : Continuous fun t => (fderiv ℝ (S t) p).det := by
      refine ContinuousLinearMap.continuous_det.comp ?_
      simp only [hsl]
      refine (continuous_iff_continuousAt.2 fun t => ?_).clm_comp continuous_const
      exact ((hSsm t p hp).fderiv_right (m := 0) (by simp)).continuousAt.comp
        (f := fun t => (t, p)) (continuousAt_id.prodMk continuousAt_const)
    have h0 : (fderiv ℝ (S 0) p).det = 1 := by
      rw [show S 0 = id from funext hS0, fderiv_id]
      exact LinearMap.det_id
    by_contra hle
    obtain ⟨t, -, ht⟩ := intermediate_value_uIcc (a := (0 : ℝ)) (b := s) hc.continuousOn
      (show (0 : ℝ) ∈ uIcc ((fderiv ℝ (S 0) p).det) _ from
        Icc_subset_uIcc' ⟨not_lt.1 hle, by rw [h0]; exact zero_le_one⟩)
    have hzero : LinearMap.det (fderiv ℝ (S t) p).toLinearMap = 0 := ht
    have := LinearMap.bot_lt_ker_of_det_eq_zero hzero
    rw [LinearMap.ker_eq_bot.2 (hSd t p hp)] at this
    exact lt_irrefl _ this
  · have hU : f 1 p ∈ W ∪ O := by
      have := hGU p
      simpa [f, smoothTransition.one] using this
    set q₁ := L.push P 1 (f 1 p) with hq₁
    have hrad : ∀ q, q ≠ (2, 0) → q ∈ L.region → R + 1 ≤ radiusSq (L.coord (L.push P 1 q)) :=
      fun q hq hqL => by
        rw [L.push_of_mem P hqL, L.coord_chart, P.radiusSq_toFun 1 (L.coord_ne_zero hqL hq)]
        exact hP.trans (P.radius_le_add_added_one (Plumbing.radiusSq_nonneg _))
    have hstay : ∀ q, q ∈ W ∪ O → L.push P 1 q ∈ W ∪ O := fun q hq => by
      by_cases h : q ∈ L.region
      · obtain ⟨h1, h2, h3⟩ := hLO _ ((L.push_mem_region P 1).2 h)
        have hpos : 0 < (L.push P 1 q).1 := by linarith
        exact .inr ⟨by rwa [abs_of_pos hpos], by rwa [abs_of_pos hpos], h3⟩
      · rwa [L.push_of_notMem P h]
    have hstay' : S 1 p ∈ W ∪ O := by
      show -L.push P 1 (-q₁) ∈ W ∪ O
      by_cases h : -q₁ ∈ L.region
      · obtain ⟨h1, h2, h3⟩ := hLO _ ((L.push_mem_region P 1).2 h)
        refine .inr ⟨?_, ?_, ?_⟩
        all_goals simp only [Prod.fst_neg, Prod.snd_neg, abs_neg, hHneg]
        · rwa [abs_of_pos (ha0.trans h1)]
        · rwa [abs_of_pos (ha0.trans h1)]
        · exact h3
      · rw [L.push_of_notMem P h, neg_neg]
        exact hstay _ hU
    refine hstay'.elim id fun hOm => by_contra fun hnW => ?_
    obtain ⟨h1, h2, h3⟩ := hOm
    have hKmem : (|(S 1 p).1|, |(S 1 p).2|) ∈ K :=
      .inr ⟨S 1 p, ⟨⟨h2.le, h3.le⟩, hnW⟩, rfl⟩
    have hreg := hKL hKmem
    have hbound := (le_abs_self _).trans (hR _ hKmem)
    have hsym : ∀ q : ℝ × ℝ, q.1 = |(S 1 p).1| → |q.2| = |(S 1 p).2| →
        q ∈ L.region ∧ radiusSq (L.coord q) ≤ R := fun q hx hy => by
      have hq : q ∈ L.region := ⟨hx.symm ▸ hreg.1, by rw [hx, hy]; simpa using hreg.2⟩
      refine ⟨hq, le_of_eq_of_le ?_ hbound⟩
      rcases abs_choice q.2 with e | e <;>
        simp [LobeChart.coord, Plumbing.radiusSq, ← hx, ← hy, e, neg_div, tan_neg]
    rcases lt_abs.1 h1 with hp1 | hp1
    · -- on the right: the second push did nothing
      have hpos : 0 < (S 1 p).1 := ha0.trans hp1
      obtain ⟨hr, hle⟩ := hsym (S 1 p) (abs_of_pos hpos).symm rfl
      have hn : -q₁ ∉ L.region := fun h => by
        have := hLO _ ((L.push_mem_region P 1).2 h)
        change 0 < (-L.push P 1 (-q₁)).1 at hpos
        rw [Prod.fst_neg] at hpos
        linarith [this.1]
      have he : S 1 p = q₁ := by
        show -L.push P 1 (-q₁) = q₁
        rw [L.push_of_notMem P hn, neg_neg]
      rw [he] at hr hle
      linarith [hrad _ (hne (hfD 1 p hp)) ((L.push_mem_region P 1).1 hr)]
    · obtain ⟨hr, hle⟩ := hsym (-S 1 p) (by simp [abs_of_neg (show (S 1 p).1 < 0 by linarith)])
        (by simp)
      have he : -S 1 p = L.push P 1 (-q₁) := neg_neg _
      rw [he] at hr hle
      linarith [hrad _ (hne (hnegD _ (hpushD 1 _ (hfD 1 p hp)))) ((L.push_mem_region P 1).1 hr)]
  · obtain ⟨h1, h2⟩ : |p.1| ≤ spineWidth ∧ |p.2| ≤ H p.1 := by
      rcases (hspine p).1 hp with ⟨h, h'⟩ | ⟨h, h', h''⟩
      · exact ⟨by linarith, (hHwin _ h).symm ▸ h'⟩
      · exact ⟨h', h''.le⟩
    have hout : ∀ q : ℝ × ℝ, |q.1| = |p.1| → |q.2| = |p.2| → q ∉ L.region := fun q hx hy hq => by
      obtain ⟨e1, e2, e3⟩ := hLO q hq
      have e1' : holeScale / 4 < |p.1| := hx ▸ e1.trans_le (le_abs_self _)
      rcases (hspine p).1 hp with ⟨h, -⟩ | ⟨-, -, h⟩
      · linarith
      · have : H q.1 = H p.1 := by
          rcases abs_eq_abs.1 hx with e | e <;> simp [e, hHneg]
        linarith
    show -L.push P s (-L.push P s (f s p)) = p
    rw [hfixF s p h1 h2, L.push_of_notMem P (hout p rfl rfl),
      L.push_of_notMem P (hout (-p) (by simp) (by simp)), neg_neg]

end Canon.Skein.DiscPlumbing

end
