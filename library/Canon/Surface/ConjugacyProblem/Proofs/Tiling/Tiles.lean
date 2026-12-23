/-
Tiles over a necklace.
-/
import Canon.Other.Proofs.Lemmas.Topology.CoveringSecondCountable
import Canon.Surface.ConjugacyProblem.Proofs.Tiling.Lines

/-!
# Tiles over a necklace

A tile is a lift of a closed quarter.  It is cut out by the walls along its sides: it and the
closed far half planes of these walls fill the covering, as at a point of such a wall beyond the
tile the wall of the next side separates.  A place in another tile is hence separated by one of
them, and behind this wall is a tile separated from the first by it alone.

## Main definitions

* `NormalSurfaces.Conjugacy.IsTile`: a lift of a closed quarter.

## Main results

* `NormalSurfaces.Conjugacy.mem_image_or_exists_side_ne`: a tile is cut out by its walls.
* `NormalSurfaces.Conjugacy.exists_neighbour`: the tile behind a side.

This file contains lemmas and auxiliary definitions only.
-/

noncomputable section

open Set Function Filter Topology Canon
open scoped Manifold Real

namespace NormalSurfaces.Conjugacy

variable {F : Type*} [TopologicalSpace F] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) F] {n : ℕ}
  {N : Necklace F n} {E : Type*} [TopologicalSpace E] {p : E → F}

/-- The sign of a quarter for one of the functions. -/
def quarterSign (q : Bool × Bool) (b : Bool) : Bool := bif b then q.2 else q.1

variable (N) in
/-- The turn of the side of a quarter on a circle, as a sign. -/
def turnSign (q : Bool × Bool) (j : ZMod n) : ℝ :=
  bif quarterSign q (!N.plane j) then 1 else -1

variable (N) in
/-- The middle of the side of a quarter on a circle. -/
def sideMid (q : Bool × Bool) (j : ZMod n) : F := N.band j (turnSign N q j * (1 / 4), 0)

variable (N p) in
/-- A continuous lift of a closed quarter. -/
def IsTile (q : Bool × Bool) (σ : F → E) : Prop :=
  ContinuousOn σ (N.closedQuarter q) ∧ ∀ x ∈ N.closedQuarter q, p (σ x) = x

/-- The quarters in terms of the signs. -/
theorem mem_quarter_iff {q : Bool × Bool} {x : F} :
    x ∈ N.quarter q ↔ ∀ b, 0 < (bif quarterSign q b then (1 : ℝ) else -1) * N.height b x := by
  simp [Necklace.quarter, quarterSign]

/-- The closed quarters in terms of the signs. -/
theorem mem_closedQuarter_iff {q : Bool × Bool} {x : F} : x ∈ N.closedQuarter q ↔
    ∀ b, 0 ≤ (bif quarterSign q b then (1 : ℝ) else -1) * N.height b x := by
  simp [Necklace.closedQuarter, quarterSign]

/-- An open quarter lies in the closed one, off the graph. -/
theorem quarter_subset (q : Bool × Bool) :
    N.quarter q ⊆ N.closedQuarter q ∩ N.graphᶜ := fun x hx => by
  refine ⟨mem_closedQuarter_iff.2 fun b => (mem_quarter_iff.1 hx b).le, fun hg => ?_⟩
  obtain ⟨b, hb⟩ := N.mem_graph_iff.1 hg
  have := mem_quarter_iff.1 hx b
  rw [hb, mul_zero] at this
  exact lt_irrefl _ this

/-- A point off the graph in a closed quarter is in the open one, with its signs. -/
theorem side_of_mem_closedQuarter {q : Bool × Bool} {x : F} (hx : x ∈ N.closedQuarter q)
    (hg : x ∉ N.graph) : x ∈ N.quarter q ∧ ∀ b, N.side b x = quarterSign q b := by
  have h : ∀ b, 0 < (bif quarterSign q b then (1 : ℝ) else -1) * N.height b x := fun b =>
    (mem_closedQuarter_iff.1 hx b).lt_of_ne' (mul_ne_zero
      (by cases quarterSign q b <;> simp) fun e => hg (N.mem_graph_iff.2 ⟨b, e⟩))
  refine ⟨mem_quarter_iff.2 h, fun b => ?_⟩
  have := h b
  cases hq : quarterSign q b <;> rw [hq] at this <;>
    simp only [cond_true, cond_false, one_mul, neg_one_mul, neg_pos] at this
  · exact decide_eq_false (not_lt.2 this.le)
  · exact decide_eq_true this

/-- The centre of a quarter. -/
theorem model_zero_mem (q : Bool × Bool) : N.model q 0 ∈ N.quarter q :=
  (N.isDiscModel q).image_ball.subset ⟨0, by simp, rfl⟩

/-- A quarter is preconnected. -/
theorem isPreconnected_quarter (q : Bool × Bool) : IsPreconnected (N.quarter q) := by
  rw [show N.quarter q = N.model q '' Metric.ball 0 1 from (N.isDiscModel q).image_ball.symm]
  exact (convex_ball (0 : ℂ) 1).isPreconnected.image _
    ((N.isDiscModel q).continuousOn.mono Metric.ball_subset_closedBall)

/-- A closed quarter is the closure of the open one. -/
theorem closedQuarter_subset_closure (q : Bool × Bool) :
    N.closedQuarter q ⊆ closure (N.quarter q) := by
  intro x hx
  obtain ⟨z, hz, rfl⟩ := (N.isDiscModel q).image_closedBall.superset hx
  have hc : closure (Metric.ball (0 : ℂ) 1) = Metric.closedBall 0 1 :=
    closure_ball 0 one_ne_zero
  have := (hc.symm ▸ (N.isDiscModel q).continuousOn).image_closure ⟨z, hc.symm ▸ hz, rfl⟩
  rwa [(N.isDiscModel q).image_ball] at this

/-- The turns `0` to `1/2`, signed, lie in a closed quarter. -/
theorem band_mem_closedQuarter (q : Bool × Bool) (j : ZMod n) {r : ℝ} (h0 : 0 ≤ r)
    (h1 : r ≤ 1 / 2) : N.band j (turnSign N q j * r, 0) ∈ N.closedQuarter q := by
  refine mem_closedQuarter_iff.2 fun b => ?_
  rcases eq_or_ne b (N.plane j) with rfl | hb
  · rw [(sign_eq_zero_iff.1 (by rw [N.sign_height, sign_zero]) :
      N.height (N.plane j) (N.band j (turnSign N q j * r, 0)) = 0), mul_zero]
  obtain rfl := Bool.eq_not.2 hb
  have hsin : 0 ≤ Real.sin (2 * π * r) :=
    Real.sin_nonneg_of_nonneg_of_le_pi (by positivity) (by nlinarith [Real.pi_pos])
  have hs := N.sign_height_not j (turnSign N q j * r) 0
  unfold turnSign at hs ⊢
  cases hc : quarterSign q (!N.plane j) <;> rw [hc] at hs <;>
    simp only [cond_true, cond_false, one_mul, neg_one_mul, neg_nonneg, mul_neg,
      Real.sin_neg] at hs ⊢
  · by_contra! hpos
    rw [sign_pos hpos] at hs
    linarith [sign_eq_one_iff.1 hs.symm]
  · by_contra! hneg
    rw [sign_neg hneg] at hs
    linarith [sign_eq_neg_one_iff.1 hs.symm]

/-- The circle of a point of a closed quarter passes through it in the signed first half turn. -/
theorem exists_turn {q : Bool × Bool} {j : ZMod n} {x : F} (hx : x ∈ N.closedQuarter q)
    (hj : x ∈ N.core j) :
    ∃ r ∈ Icc (0 : ℝ) (1 / 2), N.band j (turnSign N q j * r, 0) = x := by
  obtain ⟨s, rfl⟩ := hj
  have he : turnSign N q j * turnSign N q j = 1 := by
    unfold turnSign
    cases quarterSign q (!N.plane j) <;> simp
  set r := Int.fract (turnSign N q j * s)
  have hband : N.band j (turnSign N q j * r, 0) = N.band j (s, 0) := by
    obtain ⟨m, hm⟩ : ∃ m : ℤ, turnSign N q j * r = s + (m : ℝ) := by
      have hr : turnSign N q j * r = s - turnSign N q j * (⌊turnSign N q j * s⌋ : ℝ) := by
        simp only [r, Int.fract]
        rw [mul_sub, ← mul_assoc, he, one_mul]
      rcases (show turnSign N q j = 1 ∨ turnSign N q j = -1 by
        unfold turnSign; cases quarterSign q (!N.plane j) <;> simp) with e | e
      · exact ⟨-⌊turnSign N q j * s⌋, by rw [hr, e]; push_cast; ring⟩
      · exact ⟨⌊turnSign N q j * s⌋, by rw [hr, e]; ring⟩
    rw [hm, (N.isAnnularBand j).apply_add_int]
  refine ⟨r, ⟨Int.fract_nonneg _, ?_⟩, hband⟩
  by_contra! hr
  have hr1 : r < 1 := Int.fract_lt_one _
  have hneg : Real.sin (2 * π * r) < 0 := by
    rw [← Real.sin_sub_two_pi]
    exact Real.sin_neg_of_neg_of_neg_pi_lt (by nlinarith [Real.pi_pos])
      (by nlinarith [Real.pi_pos])
  have h := mem_closedQuarter_iff.1 hx (!N.plane j)
  have hs := N.sign_height_not j (turnSign N q j * r) 0
  rw [hband] at hs
  unfold turnSign at hs
  cases hc : quarterSign q (!N.plane j) <;> rw [hc] at hs h <;>
    simp only [cond_true, cond_false, one_mul, neg_one_mul, neg_nonneg, mul_neg,
      Real.sin_neg] at hs h
  · rw [sign_pos (show 0 < -Real.sin (2 * π * r) by linarith)] at hs
    linarith [sign_eq_one_iff.1 hs]
  · rw [sign_neg hneg] at hs
    linarith [sign_eq_neg_one_iff.1 hs]

variable [T2Space F] [SimplyConnectedSpace E] [LocallyPathConnectedSpace E]
  {hp : IsCoveringMap p}

omit [SimplyConnectedSpace E] [LocallyPathConnectedSpace E] in
/-- A closed quarter lifts through every point over it. -/
theorem exists_tile (hp : IsCoveringMap p) (q : Bool × Bool) {z : ℂ}
    (hz : z ∈ Metric.closedBall 0 1) {e : E} (he : p e = N.model q z) :
    ∃ σ, IsTile N p q σ ∧ σ (N.model q z) = e := by
  classical
  set B : Set ℂ := Metric.closedBall 0 1
  have : CompactSpace B := isCompact_iff_compactSpace.1 (isCompact_closedBall _ _)
  have : ContractibleSpace B := (convex_closedBall _ _).contractibleSpace ⟨z, hz⟩
  have : LocallyPathConnectedSpace B :=
    (convex_closedBall _ _).locallyPathConnectedSpace
  let f : B → N.closedQuarter q := fun w =>
    ⟨N.model q w, (N.isDiscModel q).image_closedBall.subset ⟨w, w.2, rfl⟩⟩
  have hf : Continuous f :=
    (continuousOn_iff_continuous_domRestrict.1 (N.isDiscModel q).continuousOn).subtype_mk _
  have hbij : Bijective f :=
    ⟨fun a b h => Subtype.ext ((N.isDiscModel q).injOn a.2 b.2 (congrArg Subtype.val h)),
      fun ⟨x, hx⟩ => let ⟨w, hw, e⟩ := (N.isDiscModel q).image_closedBall.superset hx
        ⟨⟨w, hw⟩, Subtype.ext e⟩⟩
  let h : B ≃ₜ N.closedQuarter q :=
    Continuous.homeoOfEquivCompactToT2 (f := Equiv.ofBijective f hbij) hf
  obtain ⟨L, ⟨hL0, hLp⟩, -⟩ := hp.existsUnique_continuousMap_lifts
    ⟨fun w : B => N.model q w, continuous_subtype_val.comp hf⟩ ⟨z, hz⟩ e he
  let σ : F → E := fun x => if hx : x ∈ N.closedQuarter q then L (h.symm ⟨x, hx⟩) else e
  have hσ : ∀ x : N.closedQuarter q, σ x = L (h.symm x) := fun x => dif_pos x.2
  refine ⟨σ, ⟨?_, fun x hx => ?_⟩, ?_⟩
  · rw [continuousOn_iff_continuous_domRestrict]
    exact (L.continuous.comp h.symm.continuous).congr fun x => (hσ x).symm
  · have h2 := congrFun hLp (h.symm ⟨x, hx⟩)
    rw [show σ x = L (h.symm ⟨x, hx⟩) from dif_pos hx]
    exact h2.trans (congrArg Subtype.val (h.apply_symm_apply ⟨x, hx⟩))
  · rw [show N.model q z = ((h ⟨z, hz⟩ : N.closedQuarter q) : F) from rfl, hσ,
      h.symm_apply_apply, hL0]

variable {q : Bool × Bool} {σ : F → E}

omit [SimplyConnectedSpace E] [LocallyPathConnectedSpace E] in
/-- A point of a tile is on no wall unless it is over the graph. -/
theorem IsTile.notMem_wall (h : IsTile N p q σ) {x : F} (hx : x ∈ N.closedQuarter q)
    (hg : x ∉ N.graph) (W : (N.family hp).Wall) : σ x ∉ W.1.2 := fun hmem => by
  have hc := W.proj_mem hmem
  rw [show (N.family hp).proj (σ x) = x from h.2 x hx] at hc
  exact hg (mem_iUnion.2 ⟨_, hc⟩)

omit [SimplyConnectedSpace E] [LocallyPathConnectedSpace E] [T2Space F] in
/-- Near a point of a tile the points over its quarter are in it. -/
theorem IsTile.eventually_mem (hp : IsCoveringMap p) (h : IsTile N p q σ) {x : F}
    (hx : x ∈ N.closedQuarter q) :
    ∀ᶠ z in 𝓝 (σ x), p z ∈ N.closedQuarter q → σ (p z) = z := by
  obtain ⟨e, hex, hpe⟩ := hp.isLocalHomeomorph (σ x)
  have hnear : ∀ᶠ y in 𝓝[N.closedQuarter q] x, σ y ∈ e.source :=
    (h.1 x hx).tendsto.eventually_mem (e.open_source.mem_nhds hex)
  rw [eventually_nhdsWithin_iff] at hnear
  have hpull : ∀ᶠ z in 𝓝 (σ x), p z ∈ N.closedQuarter q → σ (p z) ∈ e.source :=
    hp.continuous.continuousAt.eventually (by rw [h.2 x hx]; exact hnear)
  filter_upwards [e.open_source.mem_nhds hex, hpull] with z hz hσz hzq
  refine e.injOn (hσz hzq) hz ?_
  rw [← hpe]
  exact h.2 _ hzq

/-- The side of a wall is the same on a tile wherever it is off the wall. -/
theorem IsTile.side_eq (h : IsTile N p q σ) {W : (N.family hp).Wall} {x : F}
    (hx : x ∈ N.closedQuarter q) (hW : σ x ∉ W.1.2) :
    (N.family hp).configuration.side W (σ x) =
      (N.family hp).configuration.side W (σ (N.model q 0)) := by
  have hs : IsPreconnected (insert x (N.quarter q)) :=
    (isPreconnected_quarter q).subset_closure (subset_insert _ _)
      (insert_subset (closedQuarter_subset_closure q hx) subset_closure)
  have hsub : insert x (N.quarter q) ⊆ N.closedQuarter q :=
    insert_subset hx fun y hy => (quarter_subset q hy).1
  refine side_eq_on (hs.image _ (h.1.mono hsub)) ?_ ⟨x, mem_insert _ _, rfl⟩
    ⟨_, mem_insert_of_mem _ (model_zero_mem q), rfl⟩
  rintro _ ⟨y, rfl | hy, rfl⟩ hyW
  · exact hW hyW
  · exact h.notMem_wall (quarter_subset q hy).1 (quarter_subset q hy).2 W hyW

/-- The side of a tile with respect to a wall along it is the sign of the quarter. -/
theorem IsTile.side_wall (h : IsTile N p q σ) {W : (N.family hp).Wall} {x : F}
    (hx : x ∈ N.closedQuarter q) (hW : σ x ∈ W.1.2) :
    (N.family hp).configuration.side W (σ (N.model q 0)) = quarterSign q (N.plane W.1.1) := by
  have hev : ∀ᶠ y in 𝓝[N.closedQuarter q] x, (N.family hp).configuration.side W (σ y) =
      N.side (N.plane W.1.1) (p (σ y)) :=
    (h.1 x hx).tendsto.eventually (Necklace.eventually_side_wall hW)
  rw [eventually_nhdsWithin_iff] at hev
  obtain ⟨y, hy, hyq⟩ := mem_closure_iff_nhds.1 (closedQuarter_subset_closure q hx) _ hev
  have hyK := (quarter_subset q hyq).1
  have hyW : σ y ∉ W.1.2 := h.notMem_wall hyK (quarter_subset q hyq).2 W
  have e := hy hyK
  rw [h.side_eq hyK hyW, h.2 y hyK,
    (side_of_mem_closedQuarter hyK (quarter_subset q hyq).2).2] at e
  exact e

/-- The side of a tile on a circle lies on one wall. -/
theorem IsTile.exists_side_line (h : IsTile N p q σ) (j : ZMod n) :
    ∃ (D : (N.family hp).Wall) (L : ℝ → E), D.1.1 = j ∧ Continuous L ∧
      (∀ s, p (L s) = N.band D.1.1 (s, 0)) ∧ range L = D.1.2 ∧
      ∀ r ∈ Icc (0 : ℝ) (1 / 2),
        L (turnSign N q j * r) = σ (N.band j (turnSign N q j * r, 0)) := by
  have hm : sideMid N q j ∈ N.closedQuarter q :=
    band_mem_closedQuarter q j (by norm_num) (by norm_num)
  obtain ⟨D, hD, hmD⟩ := TwoSidedFamily.exists_wall (F := N.family hp)
    (y := σ (sideMid N q j)) (i := j)
    (show p (σ (sideMid N q j)) ∈ N.core j by rw [h.2 _ hm]; exact ⟨_, rfl⟩)
  obtain ⟨L', ⟨hL0, hLp⟩, -⟩ := hp.existsUnique_continuousMap_lifts
    ⟨fun s : ℝ => N.band D.1.1 (s, 0),
      (N.isAnnularBand _).contMDiff.continuous.comp (by fun_prop)⟩
    (turnSign N q j * (1 / 4)) (σ (sideMid N q j)) (by rw [h.2 _ hm, hD]; rfl)
  have hLp' : ∀ s, p (L' s) = N.band D.1.1 (s, 0) := congrFun hLp
  refine ⟨D, L', hD, L'.continuous, hLp', (Necklace.range_line hLp' L'.continuous rfl
    (u := turnSign N q j * (1 / 4)) (hL0.symm ▸ hmD)).2, fun r hr => ?_⟩
  let I := Icc (0 : ℝ) (1 / 2)
  have : PreconnectedSpace I := isPreconnected_iff_preconnectedSpace.1 isPreconnected_Icc
  have hband : Continuous fun r : I => N.band j (turnSign N q j * r.1, 0) :=
    (N.isAnnularBand _).contMDiff.continuous.comp (by fun_prop)
  have := hp.eq_of_comp_eq (g₁ := fun r : I => L' (turnSign N q j * r.1))
    (g₂ := fun r : I => σ (N.band j (turnSign N q j * r.1, 0)))
    (L'.continuous.comp (by fun_prop))
    (h.1.comp_continuous hband fun r => band_mem_closedQuarter q j r.2.1 r.2.2)
    (funext fun r => ((hLp' _).trans (by rw [hD])).trans
      (h.2 _ (band_mem_closedQuarter q j r.2.1 r.2.2)).symm)
    ⟨1 / 4, by norm_num, by norm_num⟩ hL0
  exact congrFun this ⟨r, hr⟩

/-- Two numbers off zero have a product at most zero just when their signs differ. -/
theorem mul_nonpos_iff_decide_ne {a b : ℝ} (ha : a ≠ 0) (hb : b ≠ 0) :
    a * b ≤ 0 ↔ decide (0 < a) ≠ decide (0 < b) := by
  rw [Ne, decide_eq_decide]
  rcases lt_or_gt_of_ne ha with a' | a' <;> rcases lt_or_gt_of_ne hb with b' | b'
  · simp [a'.not_gt, b'.not_gt, (mul_pos_of_neg_of_neg a' b').not_ge]
  · simp [a'.not_gt, b', (mul_neg_of_neg_of_pos a' b').le]
  · simp [a', b'.not_gt, (mul_neg_of_pos_of_neg a' b').le]
  · simp [a', b', (mul_pos a' b').not_ge]

/-- Beyond the end of a side of a tile the wall of the next side separates from the tile. -/
theorem IsTile.exists_side_ne_of_notMem_Icc (h : IsTile N p q σ) {D : ZMod n → (N.family hp).Wall}
    {L : ZMod n → ℝ → E} (hD : ∀ j, (D j).1.1 = j) (hL : ∀ j, Continuous (L j))
    (hLp : ∀ j s, p (L j s) = N.band (D j).1.1 (s, 0)) (hr : ∀ j, range (L j) = (D j).1.2)
    (hLσ : ∀ j (r : ℝ), r ∈ Icc (0 : ℝ) (1 / 2) →
      L j (turnSign N q j * r) = σ (N.band j (turnSign N q j * r, 0)))
    {j : ZMod n} {s : ℝ} (hout : turnSign N q j * s ∉ Icc (0 : ℝ) (1 / 2)) :
    ∃ k, L j s ∉ (D k).1.2 ∧ (N.family hp).configuration.side (D k) (L j s) ≠
      (N.family hp).configuration.side (D k) (σ (N.model q 0)) := by
  set e := turnSign N q j with he
  have hee : e * e = 1 := by
    simp only [he, turnSign]
    cases quarterSign q (!N.plane j) <;> simp
  have hes : e * (e * s) = s := by rw [← mul_assoc, hee, one_mul]
  set r := e * s with hrdef
  obtain ⟨c, hc⟩ : ∃ c : Bool, (c = true ∧ 1 / 2 < r) ∨ (c = false ∧ r < 0) := by
    rcases not_and_or.1 hout with h' | h'
    · exact ⟨false, .inr ⟨rfl, not_le.1 h'⟩⟩
    · exact ⟨true, .inl ⟨rfl, not_le.1 h'⟩⟩
  set k := bif c then j + 1 else j - 1 with hk
  set r₀ : ℝ := bif c then 1 / 2 else 0 with hr₀
  have hr₀I : r₀ ∈ Icc (0 : ℝ) (1 / 2) := by cases c <;> norm_num [hr₀]
  have hvk : N.band j (e * r₀, 0) ∈ N.core k := by
    rcases (show e = 1 ∨ e = -1 by
      simp only [he, turnSign]; cases quarterSign q (!N.plane j) <;> simp) with h1 | h1 <;>
      cases c <;> simp only [hk, hr₀, cond_true, cond_false, h1, one_mul, neg_one_mul, mul_zero]
    · exact N.mem_band_iff.2 (.inr (.inl ⟨⟨0, by simp⟩, rfl⟩))
    · exact N.mem_band_iff.2 (.inr (.inr ⟨⟨0, by simp⟩, rfl⟩))
    · exact N.mem_band_iff.2 (.inr (.inl ⟨⟨0, by simp⟩, rfl⟩))
    · exact N.mem_band_iff.2 (.inr (.inr ⟨⟨-1, by push_cast; ring⟩, rfl⟩))
  obtain ⟨r', hr', hband⟩ := exists_turn (band_mem_closedQuarter q j hr₀I.1 hr₀I.2) hvk
  have hmem : L j (e * r₀) ∈ (D k).1.2 := by
    rw [hLσ j r₀ hr₀I, ← hband, ← hLσ k r' hr', ← hr k]
    exact mem_range_self _
  have hkj : (D k).1.1 ≠ (D j).1.1 := by
    rw [hD, hD]
    exact N.nbr_ne j c
  have hquart : (1 / 4 : ℝ) ∈ Icc (0 : ℝ) (1 / 2) := ⟨by norm_num, by norm_num⟩
  have hnotk : ∀ u, L j (e * u) ∈ (D k).1.2 → u = r₀ := fun u hu => by
    have := Necklace.eq_of_line_mem (hLp j) (hL j) hkj hu hmem
    calc u = e * (e * u) := by rw [← mul_assoc, hee, one_mul]
      _ = r₀ := by rw [this, ← mul_assoc, hee, one_mul]
  have hzk : L j s ∉ (D k).1.2 := fun hu => by
    have := hnotk r (hes.symm ▸ hu)
    rcases hc with ⟨rfl, h'⟩ | ⟨rfl, h'⟩ <;> simp [hr₀] at this <;> linarith
  refine ⟨k, hzk, ?_⟩
  have hmidside := h.side_eq (W := D k) (band_mem_closedQuarter q j hquart.1 hquart.2)
    (by
      rw [← hLσ j _ hquart]
      exact fun hu => by
        have := hnotk _ hu
        cases c <;> norm_num [hr₀] at this)
  rw [← hmidside, ← hLσ j _ hquart, ← he]
  rcases (show e = 1 ∨ e = -1 by
    simp only [he, turnSign]; cases quarterSign q (!N.plane j) <;> simp) with h1 | h1 <;>
    rcases hc with ⟨rfl, h'⟩ | ⟨rfl, h'⟩ <;>
    simp only [hrdef, h1, one_mul, neg_one_mul] at h' hmem ⊢ <;>
    simp only [hr₀, cond_true, cond_false] at hmem
  · exact (Necklace.side_line_ne (hLp j) (hL j) hkj hmem (by norm_num) (by linarith)).symm
  · exact Necklace.side_line_ne (hLp j) (hL j) hkj hmem (by linarith) (by norm_num)
  · exact Necklace.side_line_ne (hLp j) (hL j) hkj hmem (by linarith) (by norm_num)
  · exact (Necklace.side_line_ne (hLp j) (hL j) hkj hmem (by norm_num) (by linarith)).symm

/-- **A tile is cut out by the walls along its sides.** -/
theorem mem_image_or_exists_side_ne [NeZero n] (h : IsTile N p q σ) (x : Place N p) :
    x.1 ∈ σ '' N.closedQuarter q ∨ ∃ (j : ZMod n) (D : (N.family hp).Wall), D.1.1 = j ∧
      σ (sideMid N q j) ∈ D.1.2 ∧
      placeSide N hp D x ≠ (N.family hp).configuration.side D (σ (N.model q 0)) := by
  choose D L hD hL hLp hr hLσ using h.exists_side_line (hp := hp)
  set o := σ (N.model q 0) with ho
  set K := σ '' N.closedQuarter q with hKdef
  have hoff : ∀ W : (N.family hp).Wall, o ∉ W.1.2 :=
    h.notMem_wall (quarter_subset q (model_zero_mem q)).1 (quarter_subset q (model_zero_mem q)).2
  let far : ZMod n → Set E := fun j => {z | (D j).sideFun z * (D j).sideFun o ≤ 0}
  have hfar : ∀ j z, z ∉ (D j).1.2 → (z ∈ far j ↔
      (N.family hp).configuration.side (D j) z ≠ (N.family hp).configuration.side (D j) o) := by
    intro j z hz
    have h1 : (D j).sideFun z ≠ 0 := fun e => hz (((D j).sideFun_eq_zero z).1 e)
    have h2 : (D j).sideFun o ≠ 0 := fun e => hoff _ (((D j).sideFun_eq_zero o).1 e)
    show (D j).sideFun z * (D j).sideFun o ≤ 0 ↔
      decide (0 < (D j).sideFun z) ≠ decide (0 < (D j).sideFun o)
    exact mul_nonpos_iff_decide_ne h1 h2
  have hKclosed : IsClosed K := by
    have hc : IsCompact (N.closedQuarter q) := by
      rw [show N.closedQuarter q = N.model q '' Metric.closedBall 0 1 from
        (N.isDiscModel q).image_closedBall.symm]
      exact (isCompact_closedBall (0 : ℂ) 1).image_of_continuousOn (N.isDiscModel q).continuousOn
    have : T2Space E := Canon.t2Space_of_isCoveringMap hp
    exact (hc.image_of_continuousOn h.1).isClosed
  have hfclosed : ∀ j, IsClosed (far j) := fun j =>
    isClosed_le ((map_continuous _).mul continuous_const) continuous_const
  have hfarint : ∀ j z, z ∉ (D j).1.2 → z ∈ far j → far j ∈ 𝓝 z := fun j z hz hzf => by
    have hne : (D j).sideFun z * (D j).sideFun o < 0 := lt_of_le_of_ne hzf
      (mul_ne_zero (fun e => hz (((D j).sideFun_eq_zero z).1 e))
        fun e => hoff _ (((D j).sideFun_eq_zero o).1 e))
    exact mem_of_superset ((isOpen_lt ((map_continuous (D j).sideFun).mul continuous_const)
      continuous_const).mem_nhds hne) fun w (hw : _ < (0 : ℝ)) => hw.le
  set Z := K ∪ ⋃ j, far j with hZ
  have hKint : ∀ z ∈ K, Z ∈ 𝓝 z := by
    rintro _ ⟨y, hy, rfl⟩
    have hgood : ∀ᶠ z in 𝓝 (σ y), ∀ b, 0 ≤ (bif quarterSign q b then (1 : ℝ) else -1) *
        N.height b (p z) ∨ ∃ j, z ∈ far j := by
      refine eventually_all.2 fun b => ?_
      by_cases h0 : N.height b y = 0
      · obtain ⟨j, hj, hjy⟩ := (N.height_eq_zero_iff b y).1 h0
        obtain ⟨r, hr', hry⟩ := exists_turn hy hjy
        have hmem : σ y ∈ (D j).1.2 := by
          rw [← hry, ← hLσ j r hr', ← hr j]
          exact mem_range_self _
        have hside := h.side_wall hy hmem
        rw [hD j, hj] at hside
        filter_upwards [Necklace.eventually_side_wall hmem] with z hz
        by_cases hzD : z ∈ (D j).1.2
        · exact .inr ⟨j, by simp [far, ((D j).sideFun_eq_zero z).2 hzD]⟩
        rw [hD j, hj] at hz
        by_cases he : N.side b (p z) = quarterSign q b
        · refine .inl ?_
          rw [← he, Necklace.side]
          by_cases hpos : 0 < N.height b (p z)
          · simp [hpos, hpos.le]
          · simp [hpos, not_lt.1 hpos]
        · exact .inr ⟨j, (hfar j z hzD).2 (by rw [hz, ho, hside]; exact he)⟩
      · have hpos : 0 < (bif quarterSign q b then (1 : ℝ) else -1) * N.height b y :=
          (mem_closedQuarter_iff.1 hy b).lt_of_ne'
            (mul_ne_zero (by cases quarterSign q b <;> simp) h0)
        filter_upwards [(((map_continuous (N.height b)).comp hp.continuous).const_mul
          (bif quarterSign q b then (1 : ℝ) else -1)).continuousAt.eventually
          (eventually_gt_nhds (show (0 : ℝ) < _ * N.height b (p (σ y)) by
            rwa [h.2 y hy]))] with z hz using .inl hz.le
    filter_upwards [hgood, h.eventually_mem hp hy] with z hz hzK
    by_cases hall : ∀ b, 0 ≤ (bif quarterSign q b then (1 : ℝ) else -1) * N.height b (p z)
    · have hq := mem_closedQuarter_iff.2 hall
      exact .inl ⟨p z, hq, hzK hq⟩
    · obtain ⟨b, hb⟩ := not_forall.1 hall
      exact .inr (mem_iUnion.2 ((hz b).resolve_left hb))
  have hopen : IsOpen Z := isOpen_iff_mem_nhds.2 fun z hz => by
    by_cases hzK : z ∈ K
    · exact hKint z hzK
    obtain ⟨j, hzj⟩ := mem_iUnion.1 (hz.resolve_left hzK)
    suffices ∃ k, z ∉ (D k).1.2 ∧ z ∈ far k by
      obtain ⟨k, hk, hk'⟩ := this
      exact mem_of_superset (hfarint k z hk hk') fun w hw => .inr (mem_iUnion.2 ⟨k, hw⟩)
    by_cases hzD : z ∈ (D j).1.2
    swap
    · exact ⟨j, hzD, hzj⟩
    -- beyond the end of the side the next wall separates
    obtain ⟨s, rfl⟩ := (hr j).symm ▸ hzD
    set e := turnSign N q j with he
    rcases em (e * s ∈ Icc (0 : ℝ) (1 / 2)) with hin | hout
    · refine absurd ⟨_, band_mem_closedQuarter q j hin.1 hin.2, ?_⟩ hzK
      rw [← hLσ j _ hin, ← mul_assoc, show e * e = 1 by
        simp only [he, turnSign]; cases quarterSign q (!N.plane j) <;> simp, one_mul]
    obtain ⟨k, hzk, hne⟩ := h.exists_side_ne_of_notMem_Icc hD hL hLp hr hLσ hout
    exact ⟨k, hzk, (hfar k _ hzk).2 hne⟩
  have hclosed : IsClosed Z := hKclosed.union (isClosed_iUnion_of_finite hfclosed)
  have huniv : Z = univ := IsClopen.eq_univ ⟨hclosed, hopen⟩
    ⟨o, .inl ⟨_, (quarter_subset q (model_zero_mem q)).1, rfl⟩⟩
  rcases (huniv.symm ▸ mem_univ x.1 : x.1 ∈ Z) with hx | hx
  · exact .inl hx
  obtain ⟨j, hj⟩ := mem_iUnion.1 hx
  refine .inr ⟨j, D j, hD j, ?_, (hfar j x.1 (place_notMem x _)).1 hj⟩
  rw [sideMid, ← hLσ j (1 / 4) ⟨by norm_num, by norm_num⟩, ← hr j]
  exact mem_range_self _

/-- **The neighbour.**  Behind a side of a tile is a tile which that wall alone separates from
it. -/
theorem exists_neighbour (h : IsTile N p q σ) {j : ZMod n} {D : (N.family hp).Wall}
    (hD : D.1.1 = j) (hm : σ (sideMid N q j) ∈ D.1.2) :
    ∃ q' τ, IsTile N p q' τ ∧
      (sideMid N q' j = sideMid N q j ∧ τ (sideMid N q' j) = σ (sideMid N q j)) ∧
      ∀ W : (N.family hp).Wall, (N.family hp).configuration.side W (σ (N.model q 0)) ≠
        (N.family hp).configuration.side W (τ (N.model q' 0)) ↔ W = D := by
  set q' : Bool × Bool := bif N.plane j then (q.1, !q.2) else (!q.1, q.2) with hq'
  have hflip : quarterSign q' (N.plane j) = !quarterSign q (N.plane j) := by
    cases hb : N.plane j <;> simp [hq', hb, quarterSign]
  have hkeep : quarterSign q' (!N.plane j) = quarterSign q (!N.plane j) := by
    cases hb : N.plane j <;> simp [hq', hb, quarterSign]
  have hK : sideMid N q j ∈ N.closedQuarter q :=
    band_mem_closedQuarter q j (by norm_num) (by norm_num)
  have hK' : sideMid N q j ∈ N.closedQuarter q' := by
    have := band_mem_closedQuarter (N := N) q' j (r := 1 / 4) (by norm_num) (by norm_num)
    rwa [sideMid, show turnSign N q j = turnSign N q' j by rw [turnSign, turnSign, hkeep]]
  obtain ⟨z, hz, hzm⟩ := (N.isDiscModel q').image_closedBall.superset hK'
  obtain ⟨τ, hτ, hτm⟩ := exists_tile (N := N) hp q' hz (e := σ (sideMid N q j))
    ((h.2 _ hK).trans hzm.symm)
  rw [hzm] at hτm
  have hmid : sideMid N q' j = sideMid N q j := by
    simp only [sideMid, turnSign, hkeep]
  refine ⟨q', τ, hτ, ⟨hmid, by rw [hmid, hτm]⟩,
    fun W => ⟨fun hne => by_contra fun hW => hne ?_, fun hW => ?_⟩⟩
  · have hoff : σ (sideMid N q j) ∉ W.1.2 := fun hmem => by
      have hc := W.proj_mem hmem
      rw [show (N.family hp).proj (σ (sideMid N q j)) = sideMid N q j from h.2 _ hK] at hc
      rcases N.mem_band_iff.1 hc with ⟨-, e⟩ | ⟨⟨k, hk⟩, -⟩ | ⟨⟨k, hk⟩, -⟩
      · exact hW (TwoSidedFamily.Wall.eq_of_mem (e.trans hD.symm) hmem hm)
      · exact quarter_turn_ne _ k (.inl hk)
      · exact quarter_turn_ne _ k (.inr hk)
    rw [← h.side_eq hK hoff, ← hτ.side_eq hK' (hτm.symm ▸ hoff), hτm]
  · subst hW
    rw [h.side_wall hK hm, hτ.side_wall hK' (hτm.symm ▸ hm), hD, hflip]
    cases quarterSign q (N.plane j) <;> simp
where
  /-- A quarter turn is no half turn. -/
  quarter_turn_ne (c : Bool) (k : ℤ)
      (h : (bif c then 1 else -1) * (1 / 4 : ℝ) = k ∨
        (bif c then 1 else -1) * (1 / 4 : ℝ) = 1 / 2 + k) : False := by
    rcases h with h | h <;> cases c <;> simp only [cond_true, cond_false] at h
    · have : ((-1 : ℤ) : ℝ) = ((4 * k : ℤ) : ℝ) := by push_cast; linarith
      have := Int.cast_injective this
      omega
    · have : ((1 : ℤ) : ℝ) = ((4 * k : ℤ) : ℝ) := by push_cast; linarith
      have := Int.cast_injective this
      omega
    · have : ((-3 : ℤ) : ℝ) = ((4 * k : ℤ) : ℝ) := by push_cast; linarith
      have := Int.cast_injective this
      omega
    · have : ((-1 : ℤ) : ℝ) = ((4 * k : ℤ) : ℝ) := by push_cast; linarith
      have := Int.cast_injective this
      omega

end NormalSurfaces.Conjugacy

end
