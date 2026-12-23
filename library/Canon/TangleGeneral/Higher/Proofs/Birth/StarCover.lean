import Canon.Lemmas.CobordismLow.Sites.StarLevels
import Canon.TangleGeneral.Higher.Proofs.Birth.FoldSet
import Mathlib.Analysis.Convex.PathConnected

/-!
# A birth makes a star in every member

Let every member of a family of tangles have an aligned birth chart.  A level inside an interval of
the last time is a regular value on the fold, and the points of the fold at it stay near those of
the member when the parameter and the level move, so having exactly one, rising, does not change
while the level stays in the interval.  In a member with a birth this holds at every level, as
the profile rises away from the birth.  So, the parameters and the interval being connected, each
member is then a star, and it is one as soon as this holds at the centres of the intervals.

## Main definitions

* `TangleGeneral.Higher.RisesAt σ s v`: one rising point of the fold at a level.
* `TangleGeneral.Higher.IsStarAt σ s`: the member at a parameter is a star.
* `TangleGeneral.Higher.memberFoldGrid σ s`: the two last intervals at a parameter.

## Main results

* `TangleGeneral.Higher.HasMemberCharts.exists_isFoldCurve`: the curve of a member.
* `TangleGeneral.Higher.HasMemberCharts.eventually_risesAt_iff`: levels inside an interval.
* `TangleGeneral.Higher.HasMemberCharts.isStarAt_of_birth`: a birth makes stars of all members.
* `TangleGeneral.Higher.HasMemberCharts.isStarAt_iff_centre`: stars from the centres.
* `TangleGeneral.Higher.HasMemberCharts.isStarFold_foldValue`: the members stars make a star fold.
-/

open Set Filter HigherBord
open CobordismLow.Sites (IsStarFold eventually_exists_zero exists_nhds_zero_subsingleton)
open CobordismGeneral (axisRestriction)
open CobordismGeneral.Generation (IsFoldCurve)
open scoped ContDiff Topology

noncomputable section

-- The forms are valued in a space of linear maps, as in Mathlib's default.
set_option maxSynthPendingDepth 3

namespace TangleGeneral.Higher

variable {k n l : ℕ} {p : Fin (n + 1)} {K : Fin (k + (n + 1)) → ℕ}
  (σ : PBordSimplex 0 (n + 1) (k + (n + 1)) K l)

/-- The intervals of the two last directions at one parameter. -/
abbrev memberFoldGrid (s : ExtSimplex l) :=
  (lastTwoIntervals σ.I).comap (ContinuousMap.const Unit s)

/-- The fold of a member takes a level at exactly one point, rising there. -/
def RisesAt (s : ExtSimplex l) (v : ℝ) : Prop :=
  (∃! X, X ∈ foldSet σ s ∧ foldValue σ (X, s) = v) ∧
    ∀ X ∈ foldSet σ s, foldValue σ (X, s) = v → 0 < deriv (fun Y ↦ foldValue σ (Y, s)) X

/-- **The member at a parameter is a star**: its fold takes every level inside an interval of the
last time exactly once, rising. -/
def IsStarAt (s : ExtSimplex l) : Prop :=
  ∀ j, ∀ v ∈ Ioo ((σ.I (Fin.last (k + n))).a j s) ((σ.I (Fin.last (k + n))).b j s),
    RisesAt σ s v

variable {σ} (hn : 1 ≤ n)

/-- Near a point of the fold of a member the value is the profile of each of its charts. -/
theorem foldValue_eventuallyEq {s : ExtSimplex l}
    {dom : Set ((Fin (n + 1) → ℝ) × (Fin 1 → ℝ))}
    {φ : (Fin (n + 1) → ℝ) × (Fin 1 → ℝ) → Fin (k + (n + 1)) → ℝ}
    {F : (Fin (n + 1) → ℝ) × (Fin 1 → ℝ) → ℝ} {sh : ℝ × (Fin 1 → ℝ) → Fin (n + 1) → ℝ}
    (h : IsBirthChart p (memberOverPoint σ.M s) dom φ F sh) {X : ℝ} (hX : X ∈ foldSet σ s)
    (hn : 1 ≤ n) :
    (fun Y ↦ foldValue σ (Y, s)) =ᶠ[𝓝 X]
      axisRestriction (fun y ↦ F (y, (ExtSimplex.vertex 0 : ExtSimplex 0).1)) p := by
  have hc : Continuous fun Y : ℝ ↦ ((Pi.single p Y : Fin (n + 1) → ℝ),
      (ExtSimplex.vertex 0 : ExtSimplex 0).1) :=
    (continuous_single (A := fun _ : Fin (n + 1) ↦ ℝ) p).prodMk continuous_const
  filter_upwards [hc.continuousAt.preimage_mem_nhds
    (h.isOpen.mem_nhds ((mem_foldSet_iff hn h).1 hX))] with Y hY
  exact foldValue_eq hn h ((mem_foldSet_iff hn h).2 hY)

include hn in
/-- **The fold at a level inside the box stays near**: for parameters and levels nearby its
points lie in each open set which has those of the member at the level. -/
theorem eventually_level_mem {q : ExtSimplex l × ℝ}
    (hv : q.2 ∈ Ioo ((σ.I (Fin.last (k + n))).a 0 q.1)
      ((σ.I (Fin.last (k + n))).b (Fin.last _) q.1))
    {U : Set (ℝ × ExtSimplex l × ℝ)} (hU : IsOpen U)
    (h : ∀ y ∈ {y : ℝ | ∃ e ∈ foldPoints σ (y, q.1), e (Fin.last (k + n)) = q.2}, (y, q) ∈ U) :
    ∀ᶠ r in 𝓝 q, ∀ X ∈ foldSet σ r.1, foldValue σ (X, r.1) = r.2 → (X, r) ∈ U := by
  set A := σ.I (axisDir k n)
  have hout : ∀ X ∈ Icc (A.b 0 q.1 - 1) (A.a (Fin.last _) q.1 + 1),
      ∀ᶠ z : (ExtSimplex l × ℝ) × ℝ in 𝓝 (q, X), (z.2, z.1) ∈ U ∨ ((z.2, z.1.1), z.1.2) ∉
        closure ((fun w ↦ (w, foldValue σ w)) '' {w | w.1 ∈ foldSet σ w.2}) := fun X _ ↦ by
    have hc : Continuous fun z : (ExtSimplex l × ℝ) × ℝ ↦ ((z.2, z.1.1), z.1.2) := by fun_prop
    by_cases hX : (X, q) ∈ U
    · exact ((continuous_snd.prodMk continuous_fst).continuousAt.eventually_mem
        (hU.mem_nhds (show (X, q) ∈ U from hX))).mono fun _ e ↦ Or.inl e
    · exact ((hc.continuousAt (x := (q, X))).eventually_mem
        (isClosed_closure.isOpen_compl.mem_nhds
          fun e ↦ hX (h X (mem_foldSet_of_mem_closure hn e hv)))).mono fun _ e ↦ Or.inr e
  filter_upwards [isCompact_Icc.eventually_forall_of_forall_eventually (P := fun r X ↦ (X, r) ∈ U ∨
      ((X, r.1), r.2) ∉ closure ((fun w ↦ (w, foldValue σ w)) '' {w | w.1 ∈ foldSet σ w.2})) hout,
    ((A.continuous_b 0).comp continuous_fst).continuousAt.eventually
      (eventually_gt_nhds (sub_one_lt _)),
    ((A.continuous_a (Fin.last _)).comp continuous_fst).continuousAt.eventually
      (eventually_lt_nhds (lt_add_one _))] with r hr hlo hhi X hX hXv
  obtain ⟨hb, -⟩ := notMem_interval_of_mem_foldSet hn (z := (X, r.1)) hX 0
  have hnot := fun c ↦ (notMem_interval_of_mem_foldSet hn (z := (X, r.1)) hX c).2
  refine (hr X ⟨?_, ?_⟩).resolve_right fun e ↦ e (subset_closure ⟨(X, r.1), hX, Prod.ext rfl hXv⟩)
  · exact hlo.le.trans (le_of_lt (not_le.1 fun e ↦ hnot 0 ⟨hb.1.le, e⟩))
  · exact (le_of_lt (not_le.1 fun e ↦ hnot _ ⟨e, hb.2.le⟩)).trans hhi.le

namespace HasMemberCharts

variable (hc : HasMemberCharts σ p)
include hn hc

/-- **Levels inside an interval of the last time**: having one rising point at the level does not
change when the parameter and the level move a little. -/
theorem eventually_risesAt_iff {s : ExtSimplex l} {v : ℝ}
    {j : Fin (K (Fin.last (k + n)) + 1)}
    (hv : v ∈ Ioo ((σ.I (Fin.last (k + n))).a j s) ((σ.I (Fin.last (k + n))).b j s)) :
    ∀ᶠ q in 𝓝 (s, v), RisesAt σ q.1 q.2 ↔ RisesAt σ s v := by
  set T := σ.I (Fin.last (k + n))
  have hbox : v ∈ Ioo (T.a 0 s) (T.b (Fin.last _) s) :=
    ⟨(T.a_mono _ _ (Fin.zero_le j) s).trans_lt hv.1,
      hv.2.trans_le (T.b_mono _ _ (Fin.le_last j) s)⟩
  -- near a point at the level: its slope keeps its sign, and it persists, alone
  have hloc : ∀ {X : ℝ}, X ∈ foldSet σ s → foldValue σ (X, s) = v →
      ∃ U : Set (ℝ × ExtSimplex l × ℝ), IsOpen U ∧ (X, s, v) ∈ U ∧
        (∀ z ∈ U, z.1 ∈ foldSet σ z.2.1) ∧
        (∀ z ∈ U, 0 < deriv (fun Y ↦ foldValue σ (Y, z.2.1)) z.1 ↔
          0 < deriv (fun Y ↦ foldValue σ (Y, s)) X) ∧
        (∀ O : Set (ℝ × ExtSimplex l × ℝ), O ∈ 𝓝 (X, s, v) →
          ∀ᶠ q in 𝓝 (s, v), ∃ Y, (Y, q) ∈ O ∩ U ∧ foldValue σ (Y, q.1) = q.2) ∧
        ∀ z ∈ U, ∀ z' ∈ U, z.2 = z'.2 → foldValue σ (z.1, z.2.1) = z.2.2 →
          foldValue σ (z'.1, z'.2.1) = z'.2.2 → z = z' := by
    intro X hX hXv
    obtain ⟨g, hg, -, hev, -⟩ := hc.exists_profile hn (z := (X, s)) hX
    have hpr : Continuous fun z : ℝ × ExtSimplex l × ℝ ↦ (z.1, z.2.1) := by fun_prop
    obtain ⟨O₁, hO₁, hO₁o, hXO₁⟩ := eventually_nhds_iff.1
      ((hpr.continuousAt (x := (X, s, v))).eventually hev)
    let G : ℝ × ExtSimplex l × ℝ → ℝ := fun z ↦ g (z.1, z.2.1.1) - z.2.2
    let G' : ℝ × ExtSimplex l × ℝ → ℝ := fun z ↦ fderiv ℝ g (z.1, z.2.1.1) (1, 0)
    have hinc : Continuous fun z : ℝ × ExtSimplex l × ℝ ↦ (z.1, z.2.1.1) :=
      continuous_fst.prodMk (continuous_subtype_val.comp (continuous_fst.comp continuous_snd))
    have hG : Continuous G :=
      (hg.continuous.comp hinc).sub (continuous_snd.comp continuous_snd)
    have hG' : Continuous G' :=
      ((hg.continuous_fderiv (by simp)).comp hinc).clm_apply continuous_const
    have hd₀ : ∀ z : ℝ × ExtSimplex l × ℝ,
        HasDerivAt (fun Y ↦ g (Y, z.2.1.1)) (G' z) z.1 := fun z ↦
      (hg.differentiable (by simp) (z.1, z.2.1.1)).hasFDerivAt.comp_hasDerivAt z.1
        ((hasDerivAt_id z.1).prodMk (hasDerivAt_const z.1 z.2.1.1))
    have hd : ∀ z, HasDerivAt (fun Y ↦ G (Y, z.2)) (G' z) z.1 :=
      fun z ↦ (hd₀ z).sub_const z.2.2
    have hder : ∀ z ∈ O₁, deriv (fun Y ↦ foldValue σ (Y, z.2.1)) z.1 = G' z := fun z hz ↦ by
      refine (EventuallyEq.deriv_eq ?_).trans (hd₀ z).deriv
      filter_upwards [(hO₁o.preimage (Continuous.prodMk_left z.2)).mem_nhds hz] with Y hY
      exact (hO₁ _ hY).2
    have hzero : ∀ z ∈ O₁, G z = 0 ↔ foldValue σ (z.1, z.2.1) = z.2.2 := fun z hz ↦ by
      rw [(hO₁ _ hz).2, sub_eq_zero]
    have hne : G' (X, s, v) ≠ 0 := by
      rw [← hder _ hXO₁]
      exact hc.deriv_foldValue_ne_zero hn (z := (X, s)) hX (c := j)
        (by rw [hXv]; exact Ioo_subset_Icc_self hv)
    obtain ⟨V, hV, huniq⟩ := exists_nhds_zero_subsingleton hG hG' hd hne
    have hsign : ∀ᶠ z in 𝓝 (X, s, v), 0 < G' z ↔ 0 < G' (X, s, v) := by
      rcases hne.lt_or_gt with hneg | hpos
      · filter_upwards [hG'.continuousAt.eventually (eventually_lt_nhds hneg)] with z hz
        simp [hneg.le.not_gt, hz.le.not_gt]
      · filter_upwards [hG'.continuousAt.eventually (eventually_gt_nhds hpos)] with z hz
        simp [hpos, hz]
    obtain ⟨U, hU, hUo, hXU⟩ := eventually_nhds_iff.1
      ((eventually_mem_set.2 hV).and ((hO₁o.eventually_mem hXO₁).and hsign))
    refine ⟨U, hUo, hXU, fun z hz ↦ (hO₁ _ (hU z hz).2.1).1, fun z hz ↦ ?_, fun O hO ↦ ?_,
      fun z hz z' hz' he e e' ↦ huniq z (hU z hz).1 z' (hU z' hz').1 he
        ((hzero z (hU z hz).2.1).2 e) ((hzero z' (hU z' hz').2.1).2 e')⟩
    · rw [hder z (hU z hz).2.1, hder _ hXO₁]
      exact (hU z hz).2.2
    · refine (eventually_exists_zero hG hG' hd ((hzero _ hXO₁).2 hXv) hne
        (inter_mem hO (hUo.mem_nhds hXU))).mono fun q ⟨Y, hY, hY0⟩ ↦ ⟨Y, hY, ?_⟩
      exact (hzero _ (hU _ hY.2).2.1).1 hY0
  have hval : ∀ Y ∈ {y : ℝ | ∃ e ∈ foldPoints σ (y, s), e (Fin.last (k + n)) = v},
      Y ∈ foldSet σ s ∧ foldValue σ (Y, s) = v := fun Y ⟨e, he, hev⟩ ↦
    ⟨⟨e, he⟩, (hc.foldValue_eq_last hn he).trans hev⟩
  by_cases hs : RisesAt σ s v
  · obtain ⟨⟨X, ⟨hX, hXv⟩, huniq⟩, hrise⟩ := hs
    obtain ⟨U, hU, hXU, hUJ, hUsign, hUex, hUone⟩ := hloc hX hXv
    filter_upwards [hUex _ univ_mem, eventually_level_mem hn (q := (s, v)) hbox hU fun Y hY ↦ by
      rw [huniq Y (hval Y hY)]; exact hXU] with q ⟨Y, hY, hYv⟩ hin
    refine iff_of_true ⟨⟨Y, ⟨hUJ _ hY.2, hYv⟩, fun Z hZ ↦ congrArg Prod.fst
      (hUone _ (hin Z hZ.1 hZ.2) _ hY.2 rfl hZ.2 hYv)⟩,
      fun Z hZ hZv ↦ (hUsign _ (hin Z hZ hZv)).2 (hrise X hX hXv)⟩
      ⟨⟨X, ⟨hX, hXv⟩, huniq⟩, hrise⟩
  · suffices ∀ᶠ q in 𝓝 (s, v), ¬ RisesAt σ q.1 q.2 from this.mono fun _ e ↦ iff_of_false e hs
    by_cases he : ∃ X ∈ foldSet σ s, foldValue σ (X, s) = v
    · obtain ⟨X, hX, hXv⟩ := he
      obtain ⟨U, -, -, hUJ, hUsign, hUex, -⟩ := hloc hX hXv
      by_cases hneg : 0 < deriv (fun Y ↦ foldValue σ (Y, s)) X
      · obtain ⟨X', hX', hv', hne⟩ | ⟨X', hX', hv', hbad⟩ :
            (∃ X' ∈ foldSet σ s, foldValue σ (X', s) = v ∧ X' ≠ X) ∨
              ∃ X' ∈ foldSet σ s, foldValue σ (X', s) = v ∧
                ¬ 0 < deriv (fun Y ↦ foldValue σ (Y, s)) X' := by
          by_contra! h
          exact hs ⟨⟨X, ⟨hX, hXv⟩, fun Y hY ↦ by_contra fun hne ↦
            hne (h.1 Y hY.1 hY.2)⟩, h.2⟩
        · obtain ⟨A, A', hA, hA', hXA, hXA', hdis⟩ := t2_separation hne
          obtain ⟨U', -, -, hU'J, -, hU'ex, -⟩ := hloc hX' hv'
          filter_upwards [hU'ex _ ((hA.preimage continuous_fst).mem_nhds hXA),
            hUex _ ((hA'.preimage continuous_fst).mem_nhds hXA')]
            with q ⟨Y', hY', hYv'⟩ ⟨Y, hY, hYv⟩ ⟨hone, _⟩
          exact hdis.ne_of_mem hY'.1 hY.1
            (hone.unique ⟨hU'J _ hY'.2, hYv'⟩ ⟨hUJ _ hY.2, hYv⟩)
        · obtain ⟨U', -, -, hU'J, hU'sign, hU'ex, -⟩ := hloc hX' hv'
          filter_upwards [hU'ex _ univ_mem] with q ⟨Y, hY, hYv⟩ ⟨_, hr⟩
          exact hbad ((hU'sign _ hY.2).1 (hr Y (hU'J _ hY.2) hYv))
      · filter_upwards [hUex _ univ_mem] with q ⟨Y, hY, hYv⟩ ⟨_, hr⟩
        exact hneg ((hUsign _ hY.2).1 (hr Y (hUJ _ hY.2) hYv))
    · push Not at he
      filter_upwards [eventually_level_mem hn (q := (s, v)) hbox isOpen_empty
        fun Y hY ↦ absurd (hval Y hY).2 (he Y (hval Y hY).1)]
        with q hq ⟨⟨Y, ⟨hY, hYv⟩, _⟩, _⟩
      exact hq Y hY hYv

/-- **The levels inside one interval of the last time are connected**: one rising point at one of
them, over any parameter, gives one at each. -/
theorem risesAt_of_risesAt {s₀ s : ExtSimplex l} {v₀ v : ℝ}
    (j : Fin (K (Fin.last (k + n)) + 1))
    (hv₀ : v₀ ∈ Ioo ((σ.I (Fin.last (k + n))).a j s₀) ((σ.I (Fin.last (k + n))).b j s₀))
    (hv : v ∈ Ioo ((σ.I (Fin.last (k + n))).a j s) ((σ.I (Fin.last (k + n))).b j s))
    (h : RisesAt σ s₀ v₀) : RisesAt σ s v := by
  set T := σ.I (Fin.last (k + n))
  have hpos : ∀ t, 0 < T.b j t - T.a j t := fun t ↦ sub_pos.2 (T.lt j t)
  let L : ExtSimplex l × Ioo (0 : ℝ) 1 → ExtSimplex l × ℝ := fun z ↦
    (z.1, T.a j z.1 + z.2 * (T.b j z.1 - T.a j z.1))
  have hL : Continuous L := continuous_fst.prodMk (((T.continuous_a j).comp continuous_fst).add
    ((continuous_subtype_val.comp continuous_snd).mul
      (((T.continuous_b j).comp continuous_fst).sub ((T.continuous_a j).comp continuous_fst))))
  have hLj : ∀ z, (L z).2 ∈ Ioo (T.a j (L z).1) (T.b j (L z).1) := fun z ↦ by
    constructor <;> simp only [L] <;> nlinarith [z.2.2.1, z.2.2.2, hpos z.1]
  have hθ : ∀ {t w}, w ∈ Ioo (T.a j t) (T.b j t) →
      (w - T.a j t) / (T.b j t - T.a j t) ∈ Ioo (0 : ℝ) 1 := fun {t w} hw ↦
    ⟨div_pos (sub_pos.2 hw.1) (hpos t), (div_lt_one (hpos t)).2 (sub_lt_sub_right hw.2 _)⟩
  have hLθ : ∀ {t w} (hw : w ∈ Ioo (T.a j t) (T.b j t)), L (t, ⟨_, hθ hw⟩) = (t, w) :=
    fun {t w} hw ↦ Prod.ext rfl (by simp only [L]; rw [div_mul_cancel₀ _ (hpos t).ne']; ring)
  have : PreconnectedSpace (ExtSimplex l) := Subtype.preconnectedSpace
    (((convex_hyperplane (𝕜 := ℝ) (f := fun x : Fin (l + 1) → ℝ ↦ ∑ i, x i)
      ⟨fun x y ↦ by simp [Finset.sum_add_distrib], fun c x ↦ by simp [Finset.mul_sum]⟩
        (1 : ℝ))).isPreconnected)
  have : PreconnectedSpace (Ioo (0 : ℝ) 1) := Subtype.preconnectedSpace isPreconnected_Ioo
  have hlc : IsLocallyConstant fun z ↦ RisesAt σ (L z).1 (L z).2 :=
    (IsLocallyConstant.iff_eventually_eq _).2 fun z ↦
      (hL.continuousAt.eventually (hc.eventually_risesAt_iff hn (hLj z))).mono fun _ e ↦ propext e
  have e := hlc.apply_eq_of_preconnectedSpace (s₀, ⟨_, hθ hv₀⟩) (s, ⟨_, hθ hv⟩)
  rw [hLθ hv₀, hLθ hv] at e
  exact e ▸ h

/-- The fold and its values near a point of it. -/
theorem eventually_mem_foldSet {z : ℝ × ExtSimplex l} (hz : z.1 ∈ foldSet σ z.2) :
    ∀ᶠ Y in 𝓝 z.1, Y ∈ foldSet σ z.2 :=
  ((hc.isOpen_foldSet hn).preimage (Continuous.prodMk_left z.2)).eventually_mem hz

/-- **The fold of a member is a fold curve over one parameter**, with one profile which is the
value on it with all derivatives along it. -/
theorem exists_isFoldCurve (s : ExtSimplex l) :
    ∃ μ : ℝ → ℝ, IsFoldCurve (memberFoldGrid σ s) (fun z ↦ μ z.1) {z | z.1 ∈ foldSet σ s} ∧
      ∀ X ∈ foldSet σ s, ∀ᶠ Y in 𝓝 X, foldValue σ (Y, s) = μ Y := by
  obtain ⟨dom, φ, F, sh, h⟩ := id hc s
  set μ := axisRestriction (fun y ↦ F (y, (ExtSimplex.vertex 0 : ExtSimplex 0).1)) p with hμdef
  have hμ : ∀ X ∈ foldSet σ s, foldValue σ (X, s) = μ X := fun X hX ↦ foldValue_eq hn h hX
  have hev : ∀ X ∈ foldSet σ s, ∀ᶠ Y in 𝓝 X, foldValue σ (Y, s) = μ Y := fun X hX ↦
    (hc.eventually_mem_foldSet hn (z := (X, s)) hX).mono fun Y hY ↦ hμ Y hY
  have hμc : ContDiff ℝ ∞ μ := by
    refine (h.contDiff_height.comp ((contDiff_single (𝕜 := ℝ)
      (F' := fun _ : Fin (n + 1) ↦ ℝ) ∞ p).prodMk contDiff_const) :)
  refine ⟨μ, ⟨Canon.Bordism.IsSmoothAlongFibres.of_contDiff hμc,
    fun _ X ↦ (h.isAxisFunction _).third X,
    ((hc.isOpen_foldSet hn).preimage (Continuous.prodMk_left s)).preimage continuous_fst,
    fun z hz r ↦ ?_, fun z hz hspan ↦ ?_, fun z hz j ↦
      (notMem_interval_of_mem_foldSet hn (z := (z.1, s)) hz j).2, fun z hz j hj hd ↦ ?_⟩, hev⟩
  · fin_cases r
    · exact (notMem_interval_of_mem_foldSet hn (z := (z.1, s)) hz 0).1
    · exact hμ z.1 hz ▸ foldValue_mem_Ioo (z := (z.1, s)) hz
  · have hmem : ((z.1, s), μ z.1) ∈
        closure ((fun w ↦ (w, foldValue σ w)) '' {w | w.1 ∈ foldSet σ w.2}) := by
      refine map_mem_closure (f := fun w : ℝ × Unit ↦ ((w.1, s), μ w.1))
        ((continuous_fst.prodMk continuous_const).prodMk (hμc.continuous.comp continuous_fst)) hz
        fun w hw ↦ ⟨(w.1, s), hw, by simp [hμ _ hw]⟩
    obtain ⟨y, hy, -⟩ := mem_foldSet_of_mem_closure hn hmem (hspan 1)
    exact ⟨y, hy⟩
  · refine hc.deriv_foldValue_ne_zero hn (z := (z.1, s)) hz (c := j) ?_ ?_
    · rw [hμ z.1 hz]
      exact hj
    · rwa [EventuallyEq.deriv_eq (hev z.1 hz)]

/-- **A birth makes a star of every member.** -/
theorem isStarAt_of_birth {s₀ : ExtSimplex l} {X₀ : ℝ} (hX₀ : X₀ ∈ foldSet σ s₀)
    (h₁ : deriv (fun Y ↦ foldValue σ (Y, s₀)) X₀ = 0)
    (h₂ : iteratedDeriv 2 (fun Y ↦ foldValue σ (Y, s₀)) X₀ = 0) (s : ExtSimplex l) :
    IsStarAt σ s := fun j v hv ↦ by
  set T := σ.I (Fin.last (k + n))
  obtain ⟨μ, hcurve, hev'⟩ := hc.exists_isFoldCurve hn s₀
  have hev : ∀ {X}, X ∈ foldSet σ s₀ → (fun Y ↦ foldValue σ (Y, s₀)) =ᶠ[𝓝 X] μ :=
    fun {X} hX ↦ hev' X hX
  have hval : ∀ {X}, X ∈ foldSet σ s₀ → foldValue σ (X, s₀) = μ X :=
    fun hX ↦ (hev hX).eq_of_nhds
  rw [(hev hX₀).deriv_eq] at h₁
  rw [(hev hX₀).iteratedDeriv_eq 2] at h₂
  have hv₀ : (T.a j s₀ + T.b j s₀) / 2 ∈ Ioo (T.a j s₀) (T.b j s₀) := by
    have := T.lt j s₀
    constructor <;> linarith
  obtain ⟨⟨X, ⟨hX, hXv⟩, huniq⟩, hpos⟩ :=
    hcurve.existsUnique_level_of_birth (s := ()) hX₀ h₁ h₂
      (v := (T.a j s₀ + T.b j s₀) / 2) ⟨(T.a_mono _ _ (Fin.zero_le j) s₀).trans_lt hv₀.1,
        hv₀.2.trans_le (T.b_mono _ _ (Fin.le_last j) s₀)⟩
  refine hc.risesAt_of_risesAt hn j hv₀ hv ⟨⟨X, ⟨hX, (hval hX).trans hXv⟩, fun Y hY ↦
    huniq Y ⟨hY.1, (hval hY.1).symm.trans hY.2⟩⟩, fun Y hY hYv ↦ ?_⟩
  rw [(hev hY).deriv_eq]
  refine hpos Y fun e ↦ ?_
  subst e
  refine hc.deriv_foldValue_ne_zero hn (z := (Y, s₀)) hY (c := j) ?_ ((hev hY).deriv_eq.trans h₁)
  rw [hYv]
  exact Ioo_subset_Icc_self hv₀

/-- **A star is one at the centres** of the intervals of the last time. -/
theorem isStarAt_iff_centre {s : ExtSimplex l} :
    IsStarAt σ s ↔ ∀ j, RisesAt σ s
      (((σ.I (Fin.last (k + n))).a j s + (σ.I (Fin.last (k + n))).b j s) / 2) := by
  have hmem : ∀ j, ((σ.I (Fin.last (k + n))).a j s + (σ.I (Fin.last (k + n))).b j s) / 2 ∈
      Ioo ((σ.I (Fin.last (k + n))).a j s) ((σ.I (Fin.last (k + n))).b j s) := fun j ↦ by
    have := (σ.I (Fin.last (k + n))).lt j s
    constructor <;> linarith
  exact ⟨fun h j ↦ h j _ (hmem j), fun h j v hv ↦ hc.risesAt_of_risesAt hn j (hmem j) hv (h j)⟩

/-- **Stars at every parameter make a star fold** in the intervals of the two last directions. -/
theorem isStarFold_foldValue (hstar : ∀ s, IsStarAt σ s) :
    IsStarFold (lastTwoIntervals σ.I) (foldValue σ) (foldSet σ) where
  isOpen := hc.isOpen_foldSet hn
  subset s X hX r := by
    fin_cases r
    · exact (notMem_interval_of_mem_foldSet hn (z := (X, s)) hX 0).1
    · exact foldValue_mem_Ioo (σ := σ) (z := (X, s)) hX
  closed s X hX := by
    by_contra hXn
    have e : (σ.I (Fin.last (k + n))).a 0 s < foldValue σ (X, s) := (hX.2 1).1
    rw [foldValue, dif_neg hXn] at e
    linarith
  avoid s X hX c := (notMem_interval_of_mem_foldSet hn (z := (X, s)) hX c).2
  exists_level s j v hv := (hstar s j v hv).1.exists.imp fun _ hX ↦ hX
  unique s j v hv _ hX _ hY ex ey := (hstar s j v hv).1.unique ⟨hX, ex⟩ ⟨hY, ey⟩
  rise s j v hv X hX ex := (hstar s j v hv).2 X hX ex

end HasMemberCharts

end TangleGeneral.Higher
