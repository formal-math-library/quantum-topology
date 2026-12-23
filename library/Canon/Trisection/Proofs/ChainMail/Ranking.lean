/-
Vectors along which the functions of the chain mail rise.
-/
import Canon.Trisection.Proofs.ChainMail.Defs

/-!
# Vectors along which the functions of the chain mail rise

Where coordinates are listed decreasingly by a ranking of their four greatest the height and the
mean of the three greatest less the fourth are linear.  A vector at a point is rising if along it
the climb increases and, on the zero set of the defect, so does each linear form of an active
term.  This is an open and convex condition, it makes the functions increase along every curve
with that velocity, and the vector from the barycentre of the carrier of a point is rising.

## Main definitions

* `HandleCalculus.ChainMail.IsRanking`: a list of the four greatest coordinates;
* `HandleCalculus.ChainMail.IsRising`: the rising vectors.

## Main results

* `HandleCalculus.ChainMail.IsRising.eventually`, `convex_setOf_isRising`;
* `HandleCalculus.ChainMail.IsRising.eventually_lt`, `eventually_gt`: the functions increase;
* `HandleCalculus.ChainMail.isRising_radial`: the radial vectors are rising.
-/

open Set Filter Function Topology
open Canon.CraneYetter (ranked height drop le_ranked_iff ranked_eq_of_ranking exists_ranking
  continuous_ranked continuous_height continuous_drop)

noncomputable section

namespace HandleCalculus.ChainMail

variable {ι : Type*} [Fintype ι]

/-- The list `p` is of the four greatest coordinates of `a`, decreasing. -/
def IsRanking (a : ι → ℝ) (p : Fin 4 → ι) : Prop :=
  Injective p ∧ (∀ i j, i ≤ j → a (p j) ≤ a (p i)) ∧ ∀ u, u ∉ range p → a u ≤ a (p 3)

/-- The height, as a form of the coordinates ranked by `p`. -/
def rankHeight (p : Fin 4 → ι) (w : ι → ℝ) : ℝ := w (p 0) + w (p 1) - 2 * w (p 2)

/-- The mean of the three greatest less the fourth, as a form of the coordinates ranked by `p`. -/
def rankMean (p : Fin 4 → ι) (w : ι → ℝ) : ℝ := (w (p 0) + w (p 1) + w (p 2)) / 3 - w (p 3)

/-- Every point has a ranking. -/
theorem exists_isRanking (hι : 4 ≤ Fintype.card ι) (a : ι → ℝ) : ∃ p, IsRanking a p := by
  obtain ⟨p, hp, hanti, htop, -⟩ := exists_ranking a hι
  exact ⟨p, hp, fun i j h => hanti h, fun u hu => htop u hu 3⟩

/-- The functions at a point are the forms of a ranking. -/
theorem IsRanking.eval {a : ι → ℝ} {p : Fin 4 → ι} (h : IsRanking a p) :
    ranked 0 a = a (p 0) ∧ height a = rankHeight p a ∧ topMean a = rankMean p a := by
  have hr := fun j => ranked_eq_of_ranking h.1 (fun i j hij => h.2.1 i j hij)
    (fun u hu i => (h.2.2 u hu).trans (h.2.1 i 3 (Fin.le_last i))) j
  have h0 : ranked 0 a = a (p 0) := hr 0
  have h1 : ranked 1 a = a (p 1) := hr 1
  have h2 : ranked 2 a = a (p 2) := hr 2
  have h3 : ranked 3 a = a (p 3) := hr 3
  refine ⟨h0, ?_, ?_⟩
  · rw [height, h0, h1, h2, rankHeight]
  · rw [topMean, height, drop, h0, h1, h2, h3, rankMean]
    ring

/-- The continuity of the defect. -/
theorem continuous_defect (l c : ℝ) : Continuous (defect l c : (ι → ℝ) → ℝ) := by
  unfold defect topMean
  exact (continuous_height.sub continuous_const).max
    (((continuous_height.div_const 3).add continuous_drop).sub continuous_const)

/-- The continuity of the climb. -/
theorem continuous_climb (ε : ℝ) : Continuous (climb ε : (ι → ℝ) → ℝ) := by
  unfold climb
  exact (continuous_finsetSum _ fun i _ => (continuous_apply i).pow 2).add
    (continuous_const.mul (continuous_ranked 0))

/-- The rankings of nearby points are rankings of the point. -/
theorem eventually_isRanking (a : ι → ℝ) :
    ∀ᶠ x in 𝓝 a, ∀ p, IsRanking x p → IsRanking a p := by
  classical
  refine eventually_all.2 fun p => ?_
  by_cases ha : IsRanking a p
  · exact Eventually.of_forall fun _ _ => ha
  by_cases hp : Injective p
  swap
  · exact Eventually.of_forall fun _ h => absurd h.1 hp
  have hlt : ∀ {u v : ι}, a u < a v → ∀ᶠ x : ι → ℝ in 𝓝 a, x u < x v := fun {u v} h =>
    (isOpen_lt (continuous_apply u) (continuous_apply v)).mem_nhds h
  simp only [IsRanking, hp, true_and, not_and_or, not_forall, exists_prop, not_le] at ha
  rcases ha with ⟨i, j, hij, h⟩ | ⟨u, hu, h⟩
  · exact (hlt h).mono fun x hx hr => absurd (hr.2.1 i j hij) (not_le.2 hx)
  · exact (hlt h).mono fun x hx hr => absurd (hr.2.2 u hu) (not_le.2 hx)

/-- The places of the greatest coordinate of nearby points are such places of the point. -/
theorem eventually_argmax (a : ι → ℝ) :
    ∀ᶠ x in 𝓝 a, ∀ v, x v = ranked 0 x → a v = ranked 0 a := by
  refine eventually_all.2 fun v => ?_
  by_cases ha : a v = ranked 0 a
  · exact Eventually.of_forall fun _ _ => ha
  have hc := ((continuous_apply v).sub (continuous_ranked 0)).tendsto a
  exact (hc.eventually (eventually_ne_nhds (sub_ne_zero.2 ha))).mono
    fun x hx h => absurd (sub_eq_zero.2 h) hx

/-- The greatest coordinate is at least every coordinate and is one of them. -/
theorem ranked_zero_spec [Nonempty ι] (a : ι → ℝ) :
    (∀ v, a v ≤ ranked 0 a) ∧ ∃ v, a v = ranked 0 a := by
  have hk : 0 + 1 ≤ Fintype.card ι := Fintype.card_pos
  refine ⟨fun v => (le_ranked_iff hk).2 ⟨{v}, rfl, by simp⟩, ?_⟩
  obtain ⟨p, -, -, -, hr⟩ := exists_ranking a (n := 1) hk
  exact ⟨p 0, (hr 0).symm⟩

/-- The vector `w` at `a` is rising: along it the climb increases at every place of the greatest
coordinate and, where the defect vanishes, its active terms increase for every ranking. -/
def IsRising (ε l c : ℝ) (a w : ι → ℝ) : Prop :=
  (∀ v, a v = ranked 0 a → 0 < 2 * ∑ i, a i * w i + ε * w v) ∧
    (defect l c a = 0 → ∀ p, IsRanking a p →
      (height a = l → 0 < rankHeight p w) ∧ (topMean a = c → 0 < rankMean p w))

variable {ε l c : ℝ} {a w : ι → ℝ}

/-- Rising is an open condition. -/
theorem IsRising.eventually (h : IsRising ε l c a w) :
    ∀ᶠ q in 𝓝 (a, w), IsRising ε l c q.1 q.2 := by
  classical
  have hfst : Tendsto (fun q : (ι → ℝ) × (ι → ℝ) => q.1) (𝓝 (a, w)) (𝓝 a) :=
    continuous_fst.tendsto _
  have hG : ∀ᶠ q in 𝓝 (a, w), ∀ v, q.1 v = ranked 0 q.1 →
      0 < 2 * ∑ i, q.1 i * q.2 i + ε * q.2 v := by
    refine eventually_all.2 fun v => ?_
    by_cases hv : a v = ranked 0 a
    · have hc : Continuous fun q : (ι → ℝ) × (ι → ℝ) =>
          2 * ∑ i, q.1 i * q.2 i + ε * q.2 v := by fun_prop
      exact ((hc.tendsto (a, w)).eventually (lt_mem_nhds (h.1 v hv))).mono fun q hq _ => hq
    · exact (hfst.eventually (eventually_argmax a)).mono fun q hq hqv => absurd (hq v hqv) hv
  have hD : ∀ᶠ q in 𝓝 (a, w), defect l c q.1 = 0 → ∀ p, IsRanking q.1 p →
      (height q.1 = l → 0 < rankHeight p q.2) ∧ (topMean q.1 = c → 0 < rankMean p q.2) := by
    by_cases h0 : defect l c a = 0
    · suffices H : ∀ p, ∀ᶠ q in 𝓝 (a, w), IsRanking q.1 p →
          (height q.1 = l → 0 < rankHeight p q.2) ∧ (topMean q.1 = c → 0 < rankMean p q.2) from
        (eventually_all.2 H).mono fun q hq _ => hq
      intro p
      by_cases hp : IsRanking a p
      · obtain ⟨hh, hm⟩ := h.2 h0 p hp
        refine Eventually.and ?_ ?_ |>.mono fun q (hq : (height q.1 = l → 0 < rankHeight p q.2) ∧
          (topMean q.1 = c → 0 < rankMean p q.2)) _ => hq
        · by_cases he : height a = l
          · have hc : Continuous fun q : (ι → ℝ) × (ι → ℝ) => rankHeight p q.2 := by
              unfold rankHeight; fun_prop
            exact ((hc.tendsto (a, w)).eventually (lt_mem_nhds (hh he))).mono fun q hq _ => hq
          · exact ((((continuous_height.tendsto a).comp hfst)).eventually
              (isOpen_compl_singleton.mem_nhds he)).mono fun q hq hql => absurd hql hq
        · by_cases he : topMean a = c
          · have hc : Continuous fun q : (ι → ℝ) × (ι → ℝ) => rankMean p q.2 := by
              unfold rankMean; fun_prop
            exact ((hc.tendsto (a, w)).eventually (lt_mem_nhds (hm he))).mono fun q hq _ => hq
          · have hc : Continuous (topMean : (ι → ℝ) → ℝ) := by
              unfold topMean; exact (continuous_height.div_const 3).add continuous_drop
            exact (((hc.tendsto a).comp hfst).eventually
              (isOpen_compl_singleton.mem_nhds he)).mono fun q hq hql => absurd hql hq
      · exact (hfst.eventually (eventually_isRanking a)).mono
          fun q hq hqp => absurd (hq p hqp) hp
    · exact (((continuous_defect l c).tendsto a).comp hfst |>.eventually
        (isOpen_compl_singleton.mem_nhds h0)).mono fun q hq h => absurd h hq
  filter_upwards [hG, hD] with q h1 h2 using ⟨h1, h2⟩

/-- Rising is a convex condition on the vector. -/
theorem convex_setOf_isRising : Convex ℝ {w : ι → ℝ | IsRising ε l c a w} := by
  intro x hx y hy s t hs ht hst
  have key : ∀ f g : ℝ, 0 < f → 0 < g → 0 < s * f + t * g := fun f g hf hg => by
    rcases hs.eq_or_lt with rfl | hs'
    · rw [zero_add] at hst; subst hst; simpa using hg
    · exact add_pos_of_pos_of_nonneg (mul_pos hs' hf) (mul_nonneg ht hg.le)
  refine ⟨fun v hv => ?_, fun h0 p hp => ⟨fun he => ?_, fun he => ?_⟩⟩
  · have := key _ _ (hx.1 v hv) (hy.1 v hv)
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, mul_add, Finset.sum_add_distrib]
    rw [Finset.mul_sum, Finset.mul_sum] at this
    simp only [Finset.mul_sum, mul_add, ← mul_assoc] at this ⊢
    ring_nf at this ⊢
    linarith
  · have := key _ _ ((hx.2 h0 p hp).1 he) ((hy.2 h0 p hp).1 he)
    simp only [rankHeight, Pi.add_apply, Pi.smul_apply, smul_eq_mul] at this ⊢
    linarith
  · have := key _ _ ((hx.2 h0 p hp).2 he) ((hy.2 h0 p hp).2 he)
    simp only [rankMean, Pi.add_apply, Pi.smul_apply, smul_eq_mul] at this ⊢
    linarith

/-- Along a curve that leaves the point with a rising velocity the climb increases and the defect
becomes positive from zero. -/
theorem IsRising.eventually_gt {α : Type*} {L : Filter α} {x : α → ι → ℝ} {t : α → ℝ}
    (hι : 4 ≤ Fintype.card ι) (hε0 : 0 ≤ ε) (h : IsRising ε l c a w) (ht : ∀ᶠ k in L, 0 < t k)
    (ht0 : Tendsto t L (𝓝 0)) (hd : Tendsto (fun k => (t k)⁻¹ • (x k - a)) L (𝓝 w)) :
    (∀ᶠ k in L, climb ε a < climb ε (x k)) ∧
      (defect l c a = 0 → ∀ᶠ k in L, 0 < defect l c (x k)) := by
  have : Nonempty ι := Fintype.card_pos_iff.1 (by omega)
  have hx : Tendsto x L (𝓝 a) := by
    have := (ht0.smul hd).congr' (ht.mono fun k hk => smul_inv_smul₀ hk.ne' (x k - a))
    simpa using this.add_const a
  constructor
  · obtain ⟨v, hv⟩ := (ranked_zero_spec a).2
    have hc : Tendsto (fun k => 2 * ∑ i, a i * ((t k)⁻¹ • (x k - a)) i +
        ε * ((t k)⁻¹ • (x k - a)) v) L (𝓝 (2 * ∑ i, a i * w i + ε * w v)) :=
      ((tendsto_finsetSum _ fun i _ => ((continuous_apply i).tendsto _ |>.comp hd).const_mul
        (a i)).const_mul 2).add (((continuous_apply v).tendsto _ |>.comp hd).const_mul ε)
    have hε : ∀ᶠ k in L, ε * (x k v - a v) ≤ ε * (ranked 0 (x k) - ranked 0 a) :=
      Eventually.of_forall fun k =>
        mul_le_mul_of_nonneg_left (by linarith [(ranked_zero_spec (x k)).1 v]) hε0
    filter_upwards [hc.eventually (lt_mem_nhds (h.1 v hv)), ht, hε] with k hk htk hεk
    have hmul := mul_pos htk hk
    simp only [Pi.smul_apply, Pi.sub_apply, smul_eq_mul] at hmul
    rw [mul_add, ← mul_assoc (t k) ε, mul_comm (t k) ε, mul_assoc ε, mul_inv_cancel_left₀ htk.ne',
      Finset.mul_sum, Finset.mul_sum] at hmul
    have hs : ∀ i, t k * (2 * (a i * ((t k)⁻¹ * (x k i - a i)))) ≤
        x k i ^ 2 - a i ^ 2 := fun i => by
      field_simp
      nlinarith [sq_nonneg (x k i - a i)]
    have := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) => hs i
    rw [Finset.sum_sub_distrib] at this
    simp only [climb]
    linarith
  · intro h0
    filter_upwards [hx.eventually (eventually_isRanking a), ht,
      (eventually_all.2 fun p : Fin 4 → ι => show ∀ᶠ k in L, IsRanking a p →
        (height a = l → 0 < rankHeight p ((t k)⁻¹ • (x k - a))) ∧
          (topMean a = c → 0 < rankMean p ((t k)⁻¹ • (x k - a))) from by
        by_cases hp : IsRanking a p
        · obtain ⟨hh, hm⟩ := h.2 h0 p hp
          refine (Eventually.and ?_ ?_).mono fun k hk _ => hk
          · by_cases he : height a = l
            · have hc : Continuous (rankHeight p : (ι → ℝ) → ℝ) := by unfold rankHeight; fun_prop
              exact (((hc.tendsto w).comp hd).eventually (lt_mem_nhds (hh he))).mono
                fun k hk _ => hk
            · exact Eventually.of_forall fun k hk => absurd hk he
          · by_cases he : topMean a = c
            · have hc : Continuous (rankMean p : (ι → ℝ) → ℝ) := by unfold rankMean; fun_prop
              exact (((hc.tendsto w).comp hd).eventually (lt_mem_nhds (hm he))).mono
                fun k hk _ => hk
            · exact Eventually.of_forall fun k hk => absurd hk he
        · exact Eventually.of_forall fun k hk => absurd hk hp)] with k hk htk hpk
    obtain ⟨p, hp⟩ := exists_isRanking hι (x k)
    obtain ⟨-, ex1, ex2⟩ := hp.eval
    obtain ⟨-, ea1, ea2⟩ := (hk p hp).eval
    obtain ⟨hh, hm⟩ := hpk p (hk p hp)
    rw [defect] at h0
    rcases max_choice (height a - l) (topMean a - c) with e | e <;> rw [e] at h0
    · have := mul_pos htk (hh (by linarith))
      simp only [rankHeight, Pi.smul_apply, Pi.sub_apply, smul_eq_mul] at this
      field_simp at this
      simp only [rankHeight] at ex1 ea1
      exact lt_max_iff.2 (.inl (by linarith))
    · have := mul_pos htk (hm (by linarith))
      simp only [rankMean, Pi.smul_apply, Pi.sub_apply, smul_eq_mul] at this
      field_simp at this
      simp only [rankMean] at ex2 ea2
      exact lt_max_iff.2 (.inr (by linarith))

/-- Along a curve that arrives at the point with a rising velocity the climb and the defect are
smaller before the point. -/
theorem IsRising.eventually_lt {α : Type*} {L : Filter α} {x : α → ι → ℝ} {t : α → ℝ}
    (hι : 4 ≤ Fintype.card ι) (h : IsRising ε l c a w) (ht : ∀ᶠ k in L, 0 < t k)
    (ht0 : Tendsto t L (𝓝 0)) (hd : Tendsto (fun k => (t k)⁻¹ • (a - x k)) L (𝓝 w)) :
    (∀ᶠ k in L, climb ε (x k) < climb ε a) ∧
      (defect l c a = 0 → ∀ᶠ k in L, defect l c (x k) < 0) := by
  have : Nonempty ι := Fintype.card_pos_iff.1 (by omega)
  set d : α → ι → ℝ := fun k => (t k)⁻¹ • (a - x k)
  have hxd : ∀ᶠ k in L, x k = a - t k • d k :=
    ht.mono fun k hk => by simp [d, smul_inv_smul₀ hk.ne']
  have hx : Tendsto x L (𝓝 a) := by
    have := (tendsto_const_nhds (x := a)).sub (ht0.smul hd)
    simp only [zero_smul, sub_zero] at this
    exact this.congr' (hxd.mono fun k hk => hk.symm)
  constructor
  · have hall : ∀ᶠ k in L, ∀ v, a v = ranked 0 a →
        0 < 2 * ∑ i, a i * d k i + ε * d k v - t k * ∑ i, d k i ^ 2 := by
      refine eventually_all.2 fun v => ?_
      by_cases hv : a v = ranked 0 a
      · have hc : Continuous fun q : ℝ × (ι → ℝ) =>
            2 * ∑ i, a i * q.2 i + ε * q.2 v - q.1 * ∑ i, q.2 i ^ 2 := by fun_prop
        have hl := (hc.tendsto (0, w)).comp (ht0.prodMk_nhds hd)
        simp only [zero_mul, sub_zero] at hl
        exact (hl.eventually (lt_mem_nhds (h.1 v hv))).mono fun k hk _ => hk
      · exact Eventually.of_forall fun k hk => absurd hk hv
    filter_upwards [hall, hx.eventually (eventually_argmax a), ht, hxd] with k hk hmax htk hxk
    obtain ⟨u, hu⟩ := (ranked_zero_spec (x k)).2
    have := mul_pos htk (hk u (hmax u hu))
    have hau : a u = ranked 0 a := hmax u hu
    have hS : ∑ i, x k i ^ 2 = ∑ i, a i ^ 2 - t k * (2 * ∑ i, a i * d k i) +
        t k * (t k * ∑ i, d k i ^ 2) := by
      rw [hxk]
      simp only [Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
      ring
    simp only [climb, ← hu, ← hau, hS]
    rw [hxk]
    simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    linarith
  · intro h0
    have hle : height a ≤ l ∧ topMean a ≤ c := by
      rw [defect] at h0
      exact ⟨by linarith [le_max_left (height a - l) (topMean a - c)],
        by linarith [le_max_right (height a - l) (topMean a - c)]⟩
    have hall : ∀ᶠ k in L, ∀ p, IsRanking a p →
        (height a = l → 0 < rankHeight p (d k)) ∧ (topMean a = c → 0 < rankMean p (d k)) := by
      refine eventually_all.2 fun p => ?_
      by_cases hp : IsRanking a p
      · obtain ⟨hh, hm⟩ := h.2 h0 p hp
        refine (Eventually.and ?_ ?_).mono fun k hk _ => hk
        · by_cases he : height a = l
          · have hc : Continuous (rankHeight p : (ι → ℝ) → ℝ) := by unfold rankHeight; fun_prop
            exact (((hc.tendsto w).comp hd).eventually (lt_mem_nhds (hh he))).mono fun k hk _ => hk
          · exact Eventually.of_forall fun k hk => absurd hk he
        · by_cases he : topMean a = c
          · have hc : Continuous (rankMean p : (ι → ℝ) → ℝ) := by unfold rankMean; fun_prop
            exact (((hc.tendsto w).comp hd).eventually (lt_mem_nhds (hm he))).mono fun k hk _ => hk
          · exact Eventually.of_forall fun k hk => absurd hk he
      · exact Eventually.of_forall fun k hk => absurd hk hp
    have hch : ∀ᶠ k in L, height a < l → height (x k) < l := by
      by_cases he : height a < l
      · exact (((continuous_height.tendsto a).comp hx).eventually (gt_mem_nhds he)).mono
          fun k hk _ => hk
      · exact Eventually.of_forall fun k hk => absurd hk he
    have hcm : ∀ᶠ k in L, topMean a < c → topMean (x k) < c := by
      by_cases he : topMean a < c
      · have hc : Continuous (topMean : (ι → ℝ) → ℝ) :=
          (continuous_height.div_const 3).add continuous_drop
        exact (((hc.tendsto a).comp hx).eventually (gt_mem_nhds he)).mono fun k hk _ => hk
      · exact Eventually.of_forall fun k hk => absurd hk he
    filter_upwards [hx.eventually (eventually_isRanking a), hall, hch, hcm, ht, hxd]
      with k hk hpk h1 h2 htk hxk
    obtain ⟨p, hp⟩ := exists_isRanking hι (x k)
    obtain ⟨-, ex1, ex2⟩ := hp.eval
    obtain ⟨-, ea1, ea2⟩ := (hk p hp).eval
    obtain ⟨hh, hm⟩ := hpk p (hk p hp)
    refine max_lt (sub_neg.2 ?_) (sub_neg.2 ?_)
    · rcases hle.1.lt_or_eq with he | he
      · exact h1 he
      · have := mul_pos htk (hh he)
        rw [ex1, ← he, ea1, hxk]
        simp only [rankHeight, Pi.sub_apply, Pi.smul_apply, smul_eq_mul] at this ⊢
        linarith
    · rcases hle.2.lt_or_eq with he | he
      · exact h2 he
      · have := mul_pos htk (hm he)
        rw [ex2, ← he, ea2, hxk]
        simp only [rankMean, Pi.sub_apply, Pi.smul_apply, smul_eq_mul] at this ⊢
        linarith

/-- The barycentre of the places of the positive coordinates. -/
def carrierCentre (a : ι → ℝ) (i : ι) : ℝ :=
  if 0 < a i then ((Finset.univ.filter fun j => 0 < a j).card : ℝ)⁻¹ else 0

/-- **The radial vectors are rising.** At a point of the standard simplex that is not the
barycentre of its carrier the vector from that barycentre is rising. -/
theorem isRising_radial (hι : 4 ≤ Fintype.card ι) (hε : 0 ≤ ε) (hl : 0 < l) (hc : 0 < c)
    (hc1 : 3 * c < 1) (ha : a ∈ stdSimplex ℝ ι) (hne : a ≠ carrierCentre a) :
    IsRising ε l c a (a - carrierCentre a) := by
  classical
  set s := Finset.univ.filter fun j => 0 < a j with hs
  have hout : ∀ i, i ∉ s → a i = 0 := fun i hi => le_antisymm (by simpa [hs] using hi) (ha.1 i)
  have hsum : ∑ i ∈ s, a i = 1 := by
    rw [Finset.sum_subset (Finset.subset_univ s) fun i _ hi => hout i hi, ha.2]
  have hk : 0 < s.card := Finset.card_pos.2 (by
    rw [Finset.nonempty_iff_ne_empty]; intro h; simp [h] at hsum)
  have hk' : (0 : ℝ) < (s.card : ℝ) := by exact_mod_cast hk
  have hb : ∀ i, carrierCentre a i = if i ∈ s then (s.card : ℝ)⁻¹ else 0 := fun i => by
    simp [carrierCentre, hs]
  refine ⟨fun v hv => ?_, fun h0 p hp => ?_⟩
  · have hsq : 0 < ∑ i, (a i - carrierCentre a i) ^ 2 := by
      obtain ⟨i, hi⟩ := Function.ne_iff.1 hne
      exact Finset.sum_pos' (fun i _ => sq_nonneg _)
        ⟨i, Finset.mem_univ i, pow_two_pos_of_ne_zero (sub_ne_zero.2 hi)⟩
    have hbsum : ∑ i, carrierCentre a i * (a i - carrierCentre a i) = 0 := by
      have : ∀ i, carrierCentre a i * (a i - carrierCentre a i) =
          if i ∈ s then (s.card : ℝ)⁻¹ * (a i - (s.card : ℝ)⁻¹) else 0 := fun i => by
        rw [hb]; split_ifs <;> simp
      rw [Finset.sum_congr rfl fun i _ => this i, Finset.sum_ite_mem, Finset.univ_inter,
        ← Finset.mul_sum, Finset.sum_sub_distrib, hsum, Finset.sum_const, nsmul_eq_mul,
        mul_inv_cancel₀ hk'.ne', sub_self, mul_zero]
    have hexp : ∀ i, a i * (a - carrierCentre a) i =
        (a i - carrierCentre a i) ^ 2 + carrierCentre a i * (a i - carrierCentre a i) := fun i => by
      rw [Pi.sub_apply]; ring
    rw [Finset.sum_congr rfl fun i _ => hexp i, Finset.sum_add_distrib, hbsum, add_zero]
    have hv0 : 0 ≤ a v - carrierCentre a v := by
      have hmax : ∀ i, a i ≤ a v := fun i => hv ▸ (le_ranked_iff (by omega)).2 ⟨{i}, rfl, by simp⟩
      rw [sub_nonneg, hb]
      split_ifs
      · rw [inv_le_iff_one_le_mul₀' hk', ← hsum]
        exact (Finset.sum_le_card_nsmul s a (a v) fun i _ => hmax i).trans (by simp)
      · exact ha.1 v
    have := mul_nonneg hε hv0
    simp only [Pi.sub_apply]
    linarith
  · obtain ⟨-, e1, e2⟩ := hp.eval
    obtain ⟨hinj, hanti, htop⟩ := hp
    -- the four greatest coordinates are positive
    have h4 : 0 < a (p 3) := by
      by_contra h3
      have h3' : a (p 3) = 0 := le_antisymm (not_lt.1 h3) (ha.1 _)
      have h3m : 0 ≤ a (p 2) := ha.1 _
      have htot : a (p 0) + a (p 1) + a (p 2) = 1 := by
        have : ∑ i ∈ Finset.univ.image p, a i = ∑ i, a i :=
          Finset.sum_subset (Finset.subset_univ _) fun u _ hu => le_antisymm
            (h3' ▸ htop u fun ⟨j, hj⟩ => hu (hj ▸ Finset.mem_image_of_mem _ (Finset.mem_univ j)))
            (ha.1 u)
        rw [Finset.sum_image fun _ _ _ _ h => hinj h, Fin.sum_univ_four, ha.2, h3'] at this
        linarith
      rw [defect] at h0
      have := (le_max_right (height a - l) (topMean a - c)).trans_eq h0
      rw [e2, rankMean, h3', htot] at this
      linarith
    have hpi : ∀ i, carrierCentre a (p i) = (s.card : ℝ)⁻¹ := fun i => by
      rw [hb, if_pos]
      simpa [hs] using h4.trans_le (hanti i 3 (Fin.le_last i))
    constructor <;> intro he <;> simp only [rankHeight, rankMean, Pi.sub_apply, hpi] at e1 e2 ⊢ <;>
      linarith

end HandleCalculus.ChainMail

end
