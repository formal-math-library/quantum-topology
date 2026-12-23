import Canon.Other.Proofs.Lemmas.DiagramAlgebra.CapCup
import Canon.Other.Proofs.Lemmas.Skein.Finiteness.BandReduction.StateGraphs
import Canon.Other.Proofs.Lemmas.Skein.Finiteness.BandReduction.StripTangle

/-!
# A state with a turn narrows

In the slab of a turn the state of the zigzag is a cap, straight strands at the other positions of
the row and a cup. Between the turns it consists of graphs, so every state is a flat tangle and a
state with a turn is one that narrows at the level of the turn.
-/

noncomputable section

open Set Function Sum
open scoped ContDiff

namespace Canon.Skein.Encircling

open PlanarMatching

variable {k : ℕ} {δ : ℝ} {x : Fin (k + 1) → ℝ} {up : Bool} {t : Finset (Fin (k + 1) × Bool)}

/-- The points of a set between two levels. -/
def levelsPart (S : Set (ℝ × ℝ)) (a b : ℝ) : Set (ℝ × ℝ) := S ∩ {P | P.2 ∈ Icc a b}

lemma levelsPart_union (S : Set (ℝ × ℝ)) {a b e : ℝ} (hab : a ≤ b) (hbe : b ≤ e) :
    levelsPart S a b ∪ levelsPart S b e = levelsPart S a e := by
  rw [levelsPart, levelsPart, levelsPart, ← inter_union_distrib_left]
  exact congrArg _
      (Set.ext fun P => by simpa using Set.ext_iff.1 (Icc_union_Icc_eq_Icc hab hbe) P.2)

/-- Two strips of a set that realise matchings realise one together. -/
lemma exists_isPlanarTangle_levels {n m l : ℕ} {S : Set (ℝ × ℝ)} {u : Fin n → ℝ} {v : Fin m → ℝ}
    {w : Fin l → ℝ} {a b e : ℝ} (hab : a < b) (hbe : b < e) (hv : Injective v)
    (h₁ : ∃ D c, IsPlanarTangle u v a b (levelsPart S a b) D c)
    (h₂ : ∃ D c, IsPlanarTangle v w b e (levelsPart S b e) D c) :
    ∃ D c, IsPlanarTangle u w a e (levelsPart S a e) D c := by
  obtain ⟨D₁, c₁, h₁⟩ := h₁
  obtain ⟨D₂, c₂, h₂⟩ := h₂
  exact ⟨_, _, levelsPart_union S hab.le hbe.le ▸ h₁.stack hab hbe hv h₂⟩

/-- One half of a turn beside the strand at `x j`, over the levels `a` to `a + 5δ/8`, turned to the
side `σ`. -/
def turnArc (δ : ℝ) (x : Fin (k + 1) → ℝ) (j : Fin (k + 1)) (σ a : ℝ) : Set (ℝ × ℝ) :=
  (fun d => (x j + 2 * δ * (σ * smoothingWidth d + d), a + 3 * δ / 4 - δ * smoothingWidth d)) ''
    Icc (-(3 / 4)) (3 / 4)

lemma smoothingWidth_mem {d : ℝ} (hd : |d| ≤ 3 / 4) :
    1 / 8 < smoothingWidth d ∧ smoothingWidth d ≤ 3 / 4 ∧
      (smoothingWidth d = 3 / 4 → |d| = 3 / 4) := by
  rcases le_or_gt (1 / 2) |d| with h | h
  · rw [smoothingWidth_of_half_le_abs h]
    exact ⟨by linarith, hd, id⟩
  have hsq := sq_smoothingWidth d
  have hpos := smoothingWidth_pos d
  have hle := bend_le (d ^ 2)
  have hd2 : d ^ 2 < 1 / 4 := by nlinarith [sq_abs d, abs_nonneg d]
  refine ⟨?_, by nlinarith, fun e => by rw [e] at hsq; linarith⟩
  rcases le_or_gt (1 / 7) |d| with h' | h'
  · linarith [abs_le_smoothingWidth d]
  have hd3 : d ^ 2 ≤ 1 / 8 := by nlinarith [sq_abs d, abs_nonneg d]
  have hb : 1 / 32 ≤ bend (d ^ 2) := by
    rw [bend, Real.smoothTransition]
    have hmono := expNegInvGlue.monotone (show 1 - (1 - 4 * d ^ 2) ≤ 1 - 4 * d ^ 2 by linarith)
    rw [le_div_iff₀ (by norm_num : (0 : ℝ) < 16),
      le_div_iff₀ (Real.smoothTransition.pos_denom _)]
    linarith
  nlinarith

namespace IsRow

variable (hx : IsRow δ x)
include hx

/-- The row and the zigzag at the levels where the zigzag is clear of `x j` on the side `σ`. -/
lemma rowGraph_beside (j : Fin (k + 1)) {σ : ℝ} (hσ : σ = 1 ∨ σ = -1) (z : Fin 2 ⊕ Fin k) :
    rowGraph δ x (skipEquiv j z) (x j + 4 * δ * (3 / 4 * σ)) =
      z.elim (fun s => x j + 2 * δ * (3 / 4 * σ + if s = 0 then -(3 / 4) else 3 / 4))
        fun l => x (j.succAbove l) := by
  have hδ := hx.pos
  have hs : |3 / 4 * σ| = (3 / 4 : ℝ) := by rcases hσ with rfl | rfl <;> norm_num
  rw [hx.rowGraph_near (j := j) (s := 3 / 4 * σ)
      (by rw [abs_mul, hs, abs_of_pos (by linarith)]; linarith),
    smoothingWidth_of_half_le_abs (by rw [hs]; norm_num), hs]
  rcases z with s | l
  · fin_cases s
    · rw [dif_neg (by simp), if_pos (by simp)]
      simp only [Sum.elim_inl, Fin.zero_eta, if_true]; ring
    · rw [dif_neg (by simp), if_neg (by simp), if_pos (by simp)]
      simp only [Sum.elim_inl, Fin.mk_one, one_ne_zero, if_false]
  · have hl := skipEquiv_inr j l
    by_cases h : (l : ℕ) < j
    · rw [if_pos h] at hl
      rw [dif_pos (by omega)]
      simp only [Sum.elim_inr]
      rw [Fin.succAbove_of_castSucc_lt j l h]
      exact congrArg x (Fin.ext hl)
    · rw [if_neg h] at hl
      rw [dif_neg (by omega), if_neg (by omega), if_neg (by omega)]
      simp only [Sum.elim_inr]
      rw [Fin.succAbove_of_le_castSucc j l (not_lt.1 h)]
      exact congrArg x (Fin.ext (by simp [hl]))

/-- Half a turn beside straight strands realises a cap. -/
lemma isPlanarTangle_turnArc (j : Fin (k + 1)) {σ : ℝ} (hσ : σ = 1 ∨ σ = -1) (a : ℝ) :
    IsPlanarTangle (fun l => rowGraph δ x l (x j + 4 * δ * (3 / 4 * σ))) (x ∘ j.succAbove)
      a (a + 5 * δ / 8)
      (turnArc δ x j σ a ∪ ⋃ l, graphPiece (fun _ => x (j.succAbove l)) a (a + 5 * δ / 8))
      (capAt j) 0 := by
  have hδ := hx.pos
  have hmem : ∀ d ∈ Icc (-(3 / 4) : ℝ) (3 / 4), |d| ≤ 3 / 4 := fun d hd => abs_le.2 hd
  refine isPlanarTangle_cap j (f := fun l _ => x (j.succAbove l)) (by linarith)
    (fun l => continuousOn_const)
    (fun y _ => hx.injective.comp j.succAbove_right_injective)
    (isCompact_Icc.image (by have := contDiff_smoothingWidth.continuous; fun_prop))
    ((isConnected_Icc (by norm_num)).image _
      (by have := contDiff_smoothingWidth.continuous; fun_prop)) ?_ ?_ ?_ ?_
  · intro s
    refine ⟨if s = 0 then -(3 / 4) else 3 / 4, by split_ifs <;> norm_num, ?_⟩
    rw [hx.rowGraph_beside j hσ, Sum.elim_inl]
    have hw : ∀ e : ℝ, |e| = 3 / 4 → smoothingWidth e = 3 / 4 := fun e he => by
      rw [smoothingWidth_of_half_le_abs (by rw [he]; norm_num), he]
    have hw₁ := hw (3 / 4) (by norm_num)
    have hw₂ := hw (-(3 / 4)) (by norm_num)
    split_ifs <;> simp only [hw₁, hw₂] <;> exact Prod.ext (by ring) (by ring)
  · rintro _ ⟨d, hd, rfl⟩
    obtain ⟨h₁, h₂, h₃⟩ := smoothingWidth_mem (hmem d hd)
    refine ⟨⟨by simp only; nlinarith, by simp only; nlinarith⟩, fun e => ?_⟩
    have hw : smoothingWidth d = 3 / 4 := by simp only at e; nlinarith
    rcases (abs_eq (by norm_num)).1 (h₃ hw) with rfl | rfl
    · exact ⟨1, by rw [hx.rowGraph_beside j hσ, Sum.elim_inl]; simp [hw, mul_comm σ]⟩
    · exact ⟨0, by rw [hx.rowGraph_beside j hσ, Sum.elim_inl]; simp [hw, mul_comm σ]⟩
  · rintro _ ⟨d, hd, rfl⟩ l e
    obtain ⟨-, h₂, -⟩ := smoothingWidth_mem (hmem d hd)
    have hg := hx.abs_sub_gap (j.succAbove_ne l)
    simp only at e
    rw [← e, add_sub_cancel_left, abs_mul, abs_of_pos (by linarith : (0 : ℝ) < 2 * δ)] at hg
    have := abs_add_le (σ * smoothingWidth d) d
    rw [abs_mul, show |σ| = 1 by rcases hσ with rfl | rfl <;> simp, one_mul,
      abs_of_pos (smoothingWidth_pos d)] at this
    nlinarith [hmem d hd]
  · exact fun l => hx.rowGraph_beside j hσ (inr l)

/-- In the slab of a turn the state is the other strands and two arcs. -/
lemma mem_statePlane_turn {p : Fin (k + 1) × Bool} (ht : ¬IsGraphState up t p) {P : ℝ × ℝ}
    (hy : |P.2 - crossAt x p| ≤ 3 * δ / 4) :
    P ∈ statePlane up δ x t ↔ (∃ l, P.1 = x (p.1.succAbove l)) ∨
      ∃ e d : ℝ, (e = 1 ∨ e = -1) ∧ |d| ≤ 3 / 4 ∧
        P.1 = x p.1 + 2 * δ * (e * boolSign p.2 * smoothingWidth d + d) ∧
        P.2 = crossAt x p + e * δ * smoothingWidth d := by
  have hδ := hx.pos
  have hrow : (∃ i, i ≠ p.1 ∧ P.1 = x i) ↔ ∃ l, P.1 = x (p.1.succAbove l) :=
    ⟨fun ⟨i, hi, h⟩ => (Fin.exists_succAbove_eq hi).imp fun l hl => by rw [hl]; exact h,
      fun ⟨l, h⟩ => ⟨_, p.1.succAbove_ne l, h⟩⟩
  have harc : (∃ q ∈ localArcs up t p, localPoint δ x p q = P) ↔
      ∃ e d : ℝ, (e = 1 ∨ e = -1) ∧ |d| ≤ 3 / 4 ∧
        P.1 = x p.1 + 2 * δ * (e * boolSign p.2 * smoothingWidth d + d) ∧
        P.2 = crossAt x p + e * δ * smoothingWidth d := by
    constructor
    · rintro ⟨q, ⟨-, hturn, hq⟩, rfl⟩
      have hw := hturn ht
      refine ⟨boolSign p.2 * (q.1 / smoothingWidth q.2), q.2, ?_,
        by linarith [abs_le_smoothingWidth q.2], ?_, ?_⟩
      · rcases (abs_eq (smoothingWidth_pos _).le).1 hw with e | e <;>
          rcases boolSign_eq p.2 with h | h <;>
          simp [e, h, neg_div, div_self (smoothingWidth_pos q.2).ne']
      · have := (smoothingWidth_pos q.2).ne'
        show x p.1 + 2 * δ * (q.1 + q.2) = _
        field_simp
        linear_combination -2 * δ * q.1 * boolSign_mul_self p.2
      · have := (smoothingWidth_pos q.2).ne'
        show crossAt x p + δ * boolSign p.2 * q.1 = _
        field_simp
    · rintro ⟨e, d, he, hd, h₁, h₂⟩
      obtain ⟨-, hw, -⟩ := smoothingWidth_mem hd
      have ha : |e * boolSign p.2 * smoothingWidth d| = smoothingWidth d := by
        rw [abs_mul, abs_mul, abs_boolSign, abs_of_pos (smoothingWidth_pos d)]
        rcases he with rfl | rfl <;> simp
      refine ⟨(e * boolSign p.2 * smoothingWidth d, d),
        ⟨fun h => absurd h ht, fun _ => ha, ha.trans_le hw⟩, Prod.ext h₁.symm ?_⟩
      show crossAt x p + δ * boolSign p.2 * (e * boolSign p.2 * smoothingWidth d) = P.2
      rw [h₂]
      linear_combination δ * e * smoothingWidth d * boolSign_mul_self p.2
  rcases hy.lt_or_eq with hlt | heq
  · rw [hx.mem_statePlane_near hlt, hrow, harc]
  · have hall : ∀ q, 3 * δ / 4 ≤ |P.2 - crossAt x q| := fun q => by
      by_cases h : q = p
      · rw [h, heq]
      · have hap : 4 * δ < |crossAt x q - crossAt x p| := hx.levels_apart h
        have := abs_sub_le (crossAt x q) P.2 (crossAt x p)
        rw [abs_sub_comm (crossAt x q) P.2] at this
        linarith
    constructor
    · intro h
      rcases (hx.mem_statePlane_of_far hall).1 h with h | ⟨i, h⟩
      · refine .inr (harc.1 ?_)
        set s := boolSign p.2 * (P.2 - crossAt x p) / δ with hs
        have habs : |s| = 3 / 4 := by
          rw [hs, abs_div, abs_mul, abs_boolSign, one_mul, abs_of_pos hδ, heq]; field_simp
        refine ⟨(s, s), ⟨fun hg => absurd hg ht, fun _ => ?_, habs.le⟩, ?_⟩
        · rw [smoothingWidth_of_half_le_abs (by rw [habs]; norm_num)]
        have hP : (localPoint δ x p (s, s)).2 = P.2 := by
          show crossAt x p + δ * boolSign p.2 * s = P.2
          rw [hs]; field_simp
          linear_combination (P.2 - crossAt x p) * boolSign_mul_self p.2
        refine Prod.ext ?_ hP
        rw [h, ← hP, hx.zigPos_localPoint (q := (s, s)) (by show |s| < 2; linarith)]
        show x p.1 + 2 * δ * (s + s) = _
        ring
      · by_cases hi : i = p.1
        · refine .inr (harc.1 ?_)
          set s := boolSign p.2 * (P.2 - crossAt x p) / δ with hs
          have habs : |s| = 3 / 4 := by
            rw [hs, abs_div, abs_mul, abs_boolSign, one_mul, abs_of_pos hδ, heq]; field_simp
          refine ⟨(s, -s), ⟨fun hg => absurd hg ht, fun _ => ?_, habs.le⟩, ?_⟩
          · show |s| = smoothingWidth (-s)
            rw [smoothingWidth_of_half_le_abs (by rw [abs_neg, habs]; norm_num), abs_neg]
          refine Prod.ext (by show x p.1 + 2 * δ * (s + -s) = P.1; rw [h, hi]; ring) ?_
          show crossAt x p + δ * boolSign p.2 * s = P.2
          rw [hs]; field_simp
          linear_combination (P.2 - crossAt x p) * boolSign_mul_self p.2
        · exact .inl (hrow.1 ⟨i, hi, h⟩)
    · rintro (⟨l, h⟩ | h)
      · exact (hx.mem_statePlane_of_far hall).2 (.inr ⟨_, h⟩)
      · obtain ⟨q, hq, rfl⟩ := harc.2 h
        exact .inr (mem_iUnion.2 ⟨p, q, hq, rfl⟩)

lemma rowAt_turn {p : Fin (k + 1) × Bool} {e y : ℝ} (he : e = 1 ∨ e = -1)
    (hy : y = crossAt x p + e * (3 * δ / 4)) :
    rowAt δ x y = fun l => rowGraph δ x l (x p.1 + 4 * δ * (3 / 4 * (e * boolSign p.2))) := by
  have hδ := hx.pos
  funext l
  have hq : y = (localPoint δ x p (3 / 4 * (e * boolSign p.2), 0)).2 := by
    show y = crossAt x p + δ * boolSign p.2 * (3 / 4 * (e * boolSign p.2))
    rw [hy]
    linear_combination -(3 / 4 * δ * e) * boolSign_mul_self p.2
  rw [rowAt, hq, hx.zigPos_localPoint]
  show |3 / 4 * (e * boolSign p.2)| < 2
  rw [abs_mul, abs_mul, abs_boolSign]
  rcases he with rfl | rfl <;> norm_num

/-- Below the middle of a turn the state is a cap. -/
lemma isPlanarTangle_below_turn {p : Fin (k + 1) × Bool} (ht : ¬IsGraphState up t p) :
    IsPlanarTangle (rowAt δ x (crossAt x p - 3 * δ / 4)) (x ∘ p.1.succAbove)
      (crossAt x p - 3 * δ / 4) (crossAt x p - δ / 8)
      (levelsPart (statePlane up δ x t) (crossAt x p - 3 * δ / 4) (crossAt x p - δ / 8))
      (capAt p.1) 0 := by
  have hδ := hx.pos
  set c := crossAt x p
  have h := hx.isPlanarTangle_turnArc p.1 (σ := -boolSign p.2)
    (by rcases boolSign_eq p.2 with e | e <;> simp [e]) (c - 3 * δ / 4)
  rw [hx.rowAt_turn (p := p) (e := -1) (.inr rfl) (by ring)]
  rw [show c - 3 * δ / 4 + 5 * δ / 8 = c - δ / 8 by ring] at h
  convert h using 1
  · funext l; ring_nf
  ext P
  simp only [levelsPart, turnArc, mem_inter_iff, mem_ofPred_eq, mem_union, mem_iUnion, mem_image,
    mem_graphPiece]
  constructor
  · rintro ⟨hP, hy⟩
    rcases (hx.mem_statePlane_turn ht (abs_le.2 ⟨by linarith [hy.1], by linarith [hy.2]⟩)).1 hP
      with ⟨l, hl⟩ | ⟨e, d, he, hd, h₁, h₂⟩
    · exact .inr ⟨l, hy, hl⟩
    · rcases he with rfl | rfl
      · nlinarith [hy.2, smoothingWidth_pos d]
      · exact .inl ⟨d, abs_le.1 hd, Prod.ext (by rw [h₁]; ring) (by rw [h₂]; ring)⟩
  · rintro (⟨d, hd, rfl⟩ | ⟨l, hy, hl⟩)
    · have hd' : |d| ≤ 3 / 4 := abs_le.2 hd
      obtain ⟨w₁, w₂, -⟩ := smoothingWidth_mem hd'
      refine ⟨(hx.mem_statePlane_turn ht ?_).2
          (.inr ⟨-1, d, .inr rfl, hd', by simp, by simp; ring⟩),
        by simp only; constructor <;> nlinarith⟩
      simp only; rw [abs_le]; constructor <;> nlinarith
    · exact ⟨(hx.mem_statePlane_turn ht (abs_le.2 ⟨by linarith [hy.1], by linarith [hy.2]⟩)).2
        (.inl ⟨l, hl⟩), hy⟩

/-- Above the middle of a turn the state is a cup. -/
lemma isPlanarTangle_above_turn {p : Fin (k + 1) × Bool} (ht : ¬IsGraphState up t p) :
    IsPlanarTangle (x ∘ p.1.succAbove) (rowAt δ x (crossAt x p + 3 * δ / 4))
      (crossAt x p + δ / 8) (crossAt x p + 3 * δ / 4)
      (levelsPart (statePlane up δ x t) (crossAt x p + δ / 8) (crossAt x p + 3 * δ / 4))
      (cupAt p.1) 0 := by
  have hδ := hx.pos
  set c := crossAt x p
  have h := (hx.isPlanarTangle_turnArc p.1 (σ := boolSign p.2) (boolSign_eq _) (c + δ / 8)).flip
  rw [hx.rowAt_turn (p := p) (e := 1) (.inl rfl) (by ring)]
  rw [show c + δ / 8 + 5 * δ / 8 = c + 3 * δ / 4 by ring] at h
  simp only [one_mul]
  rw [cupAt]
  convert h using 1
  ext P
  simp only [levelsPart, turnArc, mem_inter_iff, mem_ofPred_eq, mem_union, mem_iUnion, mem_image,
    mem_graphPiece]
  constructor
  · rintro ⟨hP, hy⟩
    refine ⟨(P.1, c + δ / 8 + (c + 3 * δ / 4) - P.2), ?_, Prod.ext rfl (by ring)⟩
    rcases (hx.mem_statePlane_turn ht (abs_le.2 ⟨by linarith [hy.1], by linarith [hy.2]⟩)).1 hP
      with ⟨l, hl⟩ | ⟨e, d, he, hd, h₁, h₂⟩
    · exact .inr ⟨l, ⟨by linarith [hy.2], by linarith [hy.1]⟩, hl⟩
    · rcases he with rfl | rfl
      · exact .inl ⟨d, abs_le.1 hd, Prod.ext (by rw [h₁]; ring) (by rw [h₂]; ring)⟩
      · nlinarith [hy.1, smoothingWidth_pos d]
  · rintro ⟨Q, hQ, rfl⟩
    rcases hQ with ⟨d, hd, rfl⟩ | ⟨l, hy, hl⟩
    · have hd' : |d| ≤ 3 / 4 := abs_le.2 hd
      obtain ⟨w₁, w₂, -⟩ := smoothingWidth_mem hd'
      refine ⟨(hx.mem_statePlane_turn ht ?_).2 (.inr ⟨1, d, .inl rfl, hd', by simp, by simp; ring⟩),
        by simp only; constructor <;> nlinarith⟩
      simp only; rw [abs_le]; constructor <;> nlinarith
    · exact ⟨(hx.mem_statePlane_turn ht (abs_le.2 ⟨by simp only; linarith [hy.2],
        by simp only; linarith [hy.1]⟩)).2 (.inl ⟨l, hl⟩),
        ⟨by simp only; linarith [hy.2], by simp only; linarith [hy.1]⟩⟩

/-- Where no turn meets a strip the state is graphs in it. -/
lemma isPlanarTangle_clear {a b : ℝ} (hab : a < b)
    (h : ∀ p, ¬IsGraphState up t p →
      crossAt x p + 3 * δ / 4 ≤ a ∨ b ≤ crossAt x p - 3 * δ / 4) :
    IsPlanarTangle (rowAt δ x a) (rowAt δ x b) a b (levelsPart (statePlane up δ x t) a b)
      (PlanarMatching.id (k + 2)) 0 := by
  have hT := isPlanarTangle_graphs (f := fun l y => rowAt δ x y l) hab
    (fun l => (contDiff_rowAt δ x l).continuous.continuousOn)
    fun y _ => (hx.strictMono_rowGraph _).injective
  convert hT using 1
  ext P
  simp only [levelsPart, mem_inter_iff, mem_ofPred_eq, mem_iUnion, mem_graphPiece]
  have key : P.2 ∈ Icc a b → ∀ p, |P.2 - crossAt x p| < 3 * δ / 4 → IsGraphState up t p :=
    fun hy p hp => by_contra fun hg => by
      obtain ⟨h₁, h₂⟩ := abs_lt.1 hp
      rcases h p hg with e | e <;> linarith [hy.1, hy.2]
  exact ⟨fun ⟨hP, hy⟩ => ((hx.mem_statePlane_iff (key hy)).1 hP).imp fun l hl => ⟨hy, hl⟩,
    fun ⟨l, hy, hl⟩ => ⟨(hx.mem_statePlane_iff (key hy)).2 ⟨l, hl⟩, hy⟩⟩

omit hx in
lemma injective_middle (hinj : Injective x) (j : Fin (k + 1)) : Injective (x ∘ j.succAbove) :=
  hinj.comp j.succAbove_right_injective

/-- In the middle of a turn only the other strands of the row are left. -/
lemma levelsPart_middle {p : Fin (k + 1) × Bool} (ht : ¬IsGraphState up t p) :
    levelsPart (statePlane up δ x t) (crossAt x p - δ / 8) (crossAt x p + δ / 8) =
      {P | |P.2 - crossAt x p| ≤ δ / 8 ∧ ∃ l, P.1 = x (p.1.succAbove l)} := by
  have hδ := hx.pos
  ext P
  simp only [levelsPart, mem_inter_iff, mem_ofPred_eq, mem_Icc]
  constructor
  · rintro ⟨hP, h₁, h₂⟩
    have hy : |P.2 - crossAt x p| ≤ δ / 8 := abs_le.2 ⟨by linarith, by linarith⟩
    refine ⟨hy, ((hx.mem_statePlane_turn ht (by linarith)).1 hP).resolve_right ?_⟩
    rintro ⟨e, d, he, hd, -, h⟩
    rw [h, add_sub_cancel_left, abs_mul, abs_mul, abs_of_pos hδ,
      abs_of_pos (smoothingWidth_pos d)] at hy
    obtain ⟨hw, -⟩ := smoothingWidth_mem hd
    rcases he with rfl | rfl <;> norm_num at hy <;> nlinarith
  · rintro ⟨hy, hl⟩
    obtain ⟨h₁, h₂⟩ := abs_le.1 hy
    exact ⟨(hx.mem_statePlane_turn ht (by linarith)).2 (.inl hl), by linarith, by linarith⟩

lemma isPlanarTangle_middle {p : Fin (k + 1) × Bool} (ht : ¬IsGraphState up t p) :
    IsPlanarTangle (x ∘ p.1.succAbove) (x ∘ p.1.succAbove) (crossAt x p - δ / 8)
      (crossAt x p + δ / 8)
      (levelsPart (statePlane up δ x t) (crossAt x p - δ / 8) (crossAt x p + δ / 8))
      (PlanarMatching.id k) 0 := by
  have hδ := hx.pos
  rw [hx.levelsPart_middle ht]
  convert isPlanarTangle_graphs (f := fun l _ => x (p.1.succAbove l))
    (a := crossAt x p - δ / 8) (b := crossAt x p + δ / 8) (by linarith)
    (fun _ => continuousOn_const) fun y _ => injective_middle hx.injective p.1 using 1
  · rfl
  · rfl
  ext P
  simp only [mem_ofPred_eq, mem_iUnion, mem_graphPiece, abs_le, mem_Icc]
  exact ⟨fun ⟨h, l, hl⟩ => ⟨l, ⟨by linarith [h.1], by linarith [h.2]⟩, hl⟩,
    fun ⟨l, h, hl⟩ => ⟨⟨by linarith [h.1], by linarith [h.2]⟩, l, hl⟩⟩

/-- From below, up to the middle of a turn. -/
lemma exists_below_turn {a : ℝ} {p : Fin (k + 1) × Bool} (ht : ¬IsGraphState up t p)
    (ha : a < crossAt x p - δ)
    (h : ∃ D c, IsPlanarTangle (rowAt δ x a) (rowAt δ x (crossAt x p - δ)) a (crossAt x p - δ)
      (levelsPart (statePlane up δ x t) a (crossAt x p - δ)) D c) :
    ∃ D c, IsPlanarTangle (rowAt δ x a) (x ∘ p.1.succAbove) a (crossAt x p - δ / 8)
      (levelsPart (statePlane up δ x t) a (crossAt x p - δ / 8)) D c := by
  have hδ := hx.pos
  refine exists_isPlanarTangle_levels ha (by linarith) (hx.strictMono_rowGraph _).injective h ?_
  refine exists_isPlanarTangle_levels (b := crossAt x p - 3 * δ / 4) (by linarith) (by linarith)
    (hx.strictMono_rowGraph _).injective
    ⟨_, _, hx.isPlanarTangle_clear (by linarith) fun q hq => ?_⟩
    ⟨_, _, hx.isPlanarTangle_below_turn ht⟩
  rcases eq_or_ne q p with rfl | hne
  · exact .inr le_rfl
  · have hap : 4 * δ < |crossAt x q - crossAt x p| := hx.levels_apart hne
    rcases lt_abs.1 hap with e | e
    exacts [.inr (by linarith), .inl (by linarith)]

/-- From the middle of a turn upwards. -/
lemma exists_above_turn {b : ℝ} {p : Fin (k + 1) × Bool} (ht : ¬IsGraphState up t p)
    (hb : crossAt x p + δ < b)
    (h : ∃ D c, IsPlanarTangle (rowAt δ x (crossAt x p + δ)) (rowAt δ x b) (crossAt x p + δ) b
      (levelsPart (statePlane up δ x t) (crossAt x p + δ) b) D c) :
    ∃ D c, IsPlanarTangle (x ∘ p.1.succAbove) (rowAt δ x b) (crossAt x p + δ / 8) b
      (levelsPart (statePlane up δ x t) (crossAt x p + δ / 8) b) D c := by
  have hδ := hx.pos
  refine exists_isPlanarTangle_levels (by linarith) hb (hx.strictMono_rowGraph _).injective ?_ h
  refine exists_isPlanarTangle_levels (b := crossAt x p + 3 * δ / 4) (by linarith) (by linarith)
    (hx.strictMono_rowGraph _).injective ⟨_, _, hx.isPlanarTangle_above_turn ht⟩
    ⟨_, _, hx.isPlanarTangle_clear (by linarith) fun q hq => ?_⟩
  rcases eq_or_ne q p with rfl | hne
  · exact .inl le_rfl
  · have hap : 4 * δ < |crossAt x q - crossAt x p| := hx.levels_apart hne
    rcases lt_abs.1 hap with e | e
    exacts [.inr (by linarith), .inl (by linarith)]

/-- **States are tangles.** Between two levels clear of the turns the state is a flat tangle. -/
theorem exists_isPlanarTangle_state (S : Finset (Fin (k + 1) × Bool)) {a b : ℝ} (hab : a < b)
    (hS : ∀ p ∈ S, a + δ < crossAt x p ∧ crossAt x p < b - δ)
    (hout : ∀ p, ¬IsGraphState up t p → p ∉ S →
      crossAt x p + 3 * δ / 4 ≤ a ∨ b ≤ crossAt x p - 3 * δ / 4) :
    ∃ D c, IsPlanarTangle (rowAt δ x a) (rowAt δ x b) a b
      (levelsPart (statePlane up δ x t) a b) D c := by
  classical
  induction S using Finset.strongInduction generalizing a b with
  | _ S ih =>
    have hδ := hx.pos
    by_cases hturn : ∃ p ∈ S, ¬IsGraphState up t p
    swap
    · push Not at hturn
      exact ⟨_, _, hx.isPlanarTangle_clear hab fun p hp =>
        hout p hp fun hm => hp (hturn p hm)⟩
    obtain ⟨p, hp, hpt⟩ := hturn
    obtain ⟨hap, hpb⟩ := hS p hp
    have hapart : ∀ q, q ≠ p → crossAt x q + 4 * δ < crossAt x p ∨
        crossAt x p + 4 * δ < crossAt x q := fun q hq => by
      have h : 4 * δ < |crossAt x q - crossAt x p| := hx.levels_apart hq
      rcases lt_abs.1 h with e | e
      exacts [.inr (by linarith), .inl (by linarith)]
    have hlt : ∀ {P : Fin (k + 1) × Bool → Prop} [DecidablePred P],
        (S.erase p).filter P ⊂ S := fun {P} _ =>
      lt_of_le_of_lt (Finset.filter_subset _ _) (Finset.erase_ssubset hp)
    have hlow := ih ((S.erase p).filter fun q => crossAt x q < crossAt x p) hlt
      (a := a) (b := crossAt x p - δ) (by linarith) (fun q hq => by
        simp only [Finset.mem_filter, Finset.mem_erase] at hq
        obtain ⟨⟨hne, hm⟩, hl⟩ := hq
        rcases hapart q hne with e | e
        exacts [⟨(hS q hm).1, by linarith⟩, absurd hl (by linarith)])
      fun q hq hm => by
        rcases eq_or_ne q p with rfl | hne
        · exact .inr (by linarith)
        by_cases hqS : q ∈ S
        · simp only [Finset.mem_filter, Finset.mem_erase, ne_eq, hne, not_false_eq_true, hqS,
            and_true, true_and, not_lt] at hm
          exact .inr (by rcases hapart q hne with e | e <;> linarith)
        · rcases hout q hq hqS with e | e
          exacts [.inl e, .inr (by linarith)]
    have hhigh := ih ((S.erase p).filter fun q => crossAt x p < crossAt x q) hlt
      (a := crossAt x p + δ) (b := b) (by linarith) (fun q hq => by
        simp only [Finset.mem_filter, Finset.mem_erase] at hq
        obtain ⟨⟨hne, hm⟩, hl⟩ := hq
        rcases hapart q hne with e | e
        exacts [absurd hl (by linarith), ⟨by linarith, (hS q hm).2⟩])
      fun q hq hm => by
        rcases eq_or_ne q p with rfl | hne
        · exact .inl (by linarith)
        by_cases hqS : q ∈ S
        · simp only [Finset.mem_filter, Finset.mem_erase, ne_eq, hne, not_false_eq_true, hqS,
            and_true, true_and, not_lt] at hm
          exact .inl (by rcases hapart q hne with e | e <;> linarith)
        · rcases hout q hq hqS with e | e
          exacts [.inl (by linarith), .inr e]
    refine exists_isPlanarTangle_levels (b := crossAt x p - δ / 8) (by linarith) (by linarith)
      (injective_middle hx.injective p.1) (hx.exists_below_turn hpt (by linarith) hlow) ?_
    refine exists_isPlanarTangle_levels (b := crossAt x p + δ / 8) (by linarith) (by linarith)
      (injective_middle hx.injective p.1)
      ⟨PlanarMatching.id k, 0, hx.isPlanarTangle_middle hpt⟩
      (hx.exists_above_turn hpt (by linarith) hhigh)

omit hx in
/-- **A state with a turn narrows** at the level of the turn. -/
theorem exists_narrow_state (hx : IsRow δ x) (up : Bool) (t : Finset (Fin (k + 1) × Bool))
    (ht : ∃ p, ¬IsGraphState up t p) :
    ∃ (c : ℝ) (i : Fin (k + 1)) (lower upper : Set (ℝ × ℝ)) (D₁ : PlanarMatching (k + 2) k)
      (D₂ : PlanarMatching k (k + 2)) (c₁ c₂ : ℕ), |c| + δ / 8 < 1 / 4 ∧
      IsPlanarTangle (Fin.snoc x 0) (x ∘ i.succAbove) (-1) (c - δ / 8) lower D₁ c₁ ∧
      IsPlanarTangle (x ∘ i.succAbove) (Fin.snoc x 0) (c + δ / 8) 1 upper D₂ c₂ ∧
      (∀ P ∈ lower ∪ upper, |P.1| ≤ 1 / 2) ∧
      statePlane up δ x t ∩ {P | P.2 ∈ Icc (-1) 1} =
        lower ∪ {P | |P.2 - c| ≤ δ / 8 ∧ ∃ l, P.1 = x (i.succAbove l)} ∪ upper := by
  classical
  obtain ⟨p, hp⟩ := ht
  have hδ := hx.pos
  have hs := hx.small
  have hlev : ∀ q : Fin (k + 1) × Bool, |crossAt x q| < 1 / 8 := fun q => by
    obtain ⟨h₁, h₂⟩ := hx.crossLevel_mem q.1
    rw [crossAt, abs_mul, abs_boolSign, one_mul, abs_of_pos (by linarith)]
    linarith
  obtain ⟨hl, hr⟩ := abs_lt.1 (hlev p)
  have hend : ∀ y : ℝ, |y| = 1 → rowAt δ x y = (Fin.snoc x 0 : Fin (k + 2) → ℝ) := fun y hy =>
    funext fun l => hx.rowAt_outer (by rw [hy]; norm_num) l
  have hlow := hx.exists_isPlanarTangle_state (up := up) (t := t)
    (Finset.univ.filter fun q => crossAt x q < crossAt x p) (a := -1) (b := crossAt x p - δ)
    (by linarith) (fun q hq => by
      obtain ⟨hq₁, -⟩ := abs_lt.1 (hlev q)
      have hne : q ≠ p := by rintro rfl; simp at hq
      have hap : 4 * δ < |crossAt x q - crossAt x p| := hx.levels_apart hne
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hq
      exact ⟨by linarith, by rcases lt_abs.1 hap with e | e <;> linarith⟩)
    fun q _ hq => by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at hq
      exact .inr (by linarith)
  have hhigh := hx.exists_isPlanarTangle_state (up := up) (t := t)
    (Finset.univ.filter fun q => crossAt x p < crossAt x q) (a := crossAt x p + δ) (b := 1)
    (by linarith) (fun q hq => by
      obtain ⟨-, hq₂⟩ := abs_lt.1 (hlev q)
      have hne : q ≠ p := by rintro rfl; simp at hq
      have hap : 4 * δ < |crossAt x q - crossAt x p| := hx.levels_apart hne
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hq
      exact ⟨by rcases lt_abs.1 hap with e | e <;> linarith, by linarith⟩)
    fun q _ hq => by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at hq
      exact .inl (by linarith)
  obtain ⟨D₁, c₁, h₁⟩ := hx.exists_below_turn hp (by linarith) hlow
  obtain ⟨D₂, c₂, h₂⟩ := hx.exists_above_turn hp (by linarith) hhigh
  rw [hend (-1) (by simp)] at h₁
  rw [hend 1 (by simp)] at h₂
  refine ⟨crossAt x p, p.1, _, _, D₁, D₂, c₁, c₂, by linarith [hlev p], h₁, h₂, ?_, ?_⟩
  · rintro P (hP | hP) <;> exact hx.abs_fst_of_mem_statePlane hP.1
  · rw [← hx.levelsPart_middle hp, levelsPart_union _ (by linarith) (by linarith),
      levelsPart_union _ (by linarith) (by linarith)]
    rfl

end IsRow

end Canon.Skein.Encircling

end
