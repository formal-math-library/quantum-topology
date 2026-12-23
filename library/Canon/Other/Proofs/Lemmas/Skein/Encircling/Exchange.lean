import Canon.Other.Proofs.Lemmas.Skein.Encircling.Step
import Canon.Other.Proofs.Lemmas.Skein.Encircling.Strip
import Canon.Other.Proofs.Lemmas.Skein.Encircling.Winding
import Mathlib.Data.Finset.Max

/-!
# A winding strand exchanged back to a straight one

A strand that winds once round some of the straight strands of a box passes the last of them
twice. Resolving these two crossings shows that, up to links that meet some level in two points
fewer, it is the square of the parameter or of its inverse times the strand that winds round the
others only; so it is a power of the parameter times the straight strand.
-/

noncomputable section

open Set Function Bundle
open scoped Manifold ContDiff

namespace Canon.Skein.Encircling

open LineKink (Space framed axis)

lemma mem_crossingBox {over : Bool} {e k δ x₀ y₀ u v w : ℝ} (hX : IsCrossing over e k δ x₀ y₀)
    {p : Space} (hu : |u| < 1) (hwu : |w - u| < 1) (hv : |v| ≤ 1 / 15) (h0 : p 0 = x₀ + k * δ * u)
    (h1 : p 1 = y₀ + δ * w) (h2 : p 2 = upperHeight over + v) :
    p ∈ crossingChart over e k δ x₀ y₀ '' modelBox := by
  have hee := hX.sign_mul_self
  set a := if over then u else w - u with ha
  have habs : ∀ t, |e * t| = |t| := fun t => by
    rcases hX.sign with rfl | rfl <;> simp
  have hp0 : |a| < 1 := by cases over <;> simpa [ha]
  have hp1 : |e * (w - a)| < 1 := by cases over <;> simpa [habs, ha]
  refine ⟨!₂[a, e * (w - a), v + bend (a ^ 2)], fun i => ?_, ?_⟩
  · fin_cases i
    · exact hp0
    · exact hp1
    · show |v + bend (a ^ 2)| < 1
      obtain ⟨v1, v2⟩ := abs_le.1 hv
      rw [abs_lt]
      constructor <;> linarith [bend_le (a ^ 2), bend_nonneg (a ^ 2)]
  · have he : ∀ t, e * (e * t) = t := fun t => by rw [← mul_assoc, hee, one_mul]
    ext i
    fin_cases i
    · show x₀ + k * δ * (if over then a else e * (e * (w - a))) = p 0
      cases over <;> simp [h0, he, ha]
    · show y₀ + δ * (a + e * (e * (w - a))) = p 1
      rw [h1, he]; ring
    · show upperHeight over + crossingHeight (v + bend (a ^ 2) - bend (a ^ 2)) = p 2
      rw [add_sub_cancel_right, crossingHeight_eq_self hv, h2]

lemma crossingBox_bounds {over : Bool} {e k δ x₀ y₀ : ℝ} (hX : IsCrossing over e k δ x₀ y₀)
    {p : Space} (hp : p ∈ crossingChart over e k δ x₀ y₀ '' modelBox) :
    |p 0 - x₀| ≤ |k| * δ ∧ |p 1 - y₀| < 2 * δ := by
  obtain ⟨q, hq, rfl⟩ := hp
  obtain ⟨c0, c1, -⟩ := IsCrossing.image_coords (over := over) (e := e) (k := k) (δ := δ)
    (x₀ := x₀) (y₀ := y₀) (p := q)
  have he : |e * q 1| < 1 := by
    rcases hX.sign with rfl | rfl <;> simpa using hq 1
  rw [c0, c1, abs_mul, abs_mul, abs_mul, abs_of_pos hX.pos]
  refine ⟨mul_le_of_le_one_right (mul_nonneg (abs_nonneg k) hX.pos.le) ?_, ?_⟩
  · cases over
    exacts [he.le, (hq 0).le]
  · rw [mul_comm 2 δ]
    exact mul_lt_mul_of_pos_left ((abs_add_le _ _).trans_lt (by linarith [hq 0])) hX.pos

/-- The excursion and the straight strand it passes. -/
def crossedSet (ν m κ : ℝ) : Set (Space × Space) :=
  graphSet (excursion ν m κ) ∪ graphSet fun _ => (m, 0)

/-- The two paths of the resolved excursion. -/
def resolvedSet (ν m κ : ℝ) : Set (Space × Space) :=
  graphSet (shortened ν m κ) ∪ graphSet (bulge ν m κ)

/-- The box of the crossing at the time `τ / 12`. -/
def exchangeBox (over : Bool) (ν m κ τ : ℝ) : Set Space :=
  crossingChart over ν (τ * κ) (1 / 128) m (τ / 12) '' modelBox

lemma mem_graphSet_congr {f g : ℝ → ℝ × ℝ} {q : Space × Space} (h : f (q.1 1) = g (q.1 1)) :
    q ∈ graphSet f ↔ q ∈ graphSet g := by
  simp [graphSet, h]

namespace IsSplit

variable {m κ : ℝ} {In Out : Finset ℝ} (hs : IsSplit m κ In Out) {ν τ : ℝ} {over : Bool}
  (hν : ν = 1 ∨ ν = -1) (hτ : τ = 1 ∨ τ = -1) (hover : over = true ↔ ν = τ)
include hs hν hτ hover

lemma isCrossing : IsCrossing over ν (τ * κ) (1 / 128) m (τ / 12) where
  sign := hν
  pos := by norm_num
  slope := by
    have := hs.pos
    cases over
    · rcases hν with rfl | rfl <;> rcases hτ with rfl | rfl <;> simp at hover ⊢ <;> linarith
    · rw [hover.1 rfl]
      rcases hτ with rfl | rfl <;> simp <;> linarith
  fst_lt := by
    have := hs.slope_lt
    rw [abs_mul, abs_of_neg (by linarith [hs.upper, hs.pos] : m < 0),
      show |τ| = 1 by rcases hτ with rfl | rfl <;> simp, one_mul, abs_of_pos hs.pos]
    linarith [hs.lower]
  snd_lt := by rcases hτ with rfl | rfl <;> norm_num [abs_div]

/-- In the box of a crossing the excursion and the strand are the slanted and the vertical one,
and the resolved paths are the two arcs. -/
lemma mem_crossedSet_iff {q : Space × Space} (hq : q.1 ∈ exchangeBox over ν m κ τ) :
    (q ∈ crossedSet ν m κ ∪ lineSet (In ∪ Out) ↔
      q ∈ graphSet (slantPath over (τ * κ) m (τ / 12)) ∪ graphSet fun _ => (m, 0)) ∧
    (q ∈ resolvedSet ν m κ ∪ lineSet (In ∪ Out) ↔
      q ∈ graphSet (arcPath over (τ * κ) (1 / 128) m (τ / 12) 1) ∪
        graphSet (arcPath over (τ * κ) (1 / 128) m (τ / 12) (-1))) := by
  obtain ⟨hx, hy⟩ := crossingBox_bounds (hs.isCrossing hν hτ hover) hq
  rw [abs_mul, show |τ| = 1 by rcases hτ with rfl | rfl <;> simp, one_mul,
    abs_of_pos hs.pos] at hx
  obtain ⟨e1, e2, e3⟩ := paths_at_crossing (m := m) (κ := κ) hν hτ hover
    (y := q.1 1) (by linarith)
  have hline : q ∉ lineSet (In ∪ Out) := fun h => by
    obtain ⟨x1, x2⟩ := abs_le.1 hx
    have := hs.pos
    rcases Finset.mem_union.1 h.1 with h | h
    · linarith [hs.gap_in _ h]
    · linarith [hs.gap_out _ h]
  simp only [crossedSet, resolvedSet, mem_union, hline, or_false, mem_graphSet_congr e1]
  refine ⟨trivial, ?_⟩
  rw [← mem_graphSet_congr e2, ← mem_graphSet_congr e3]
  rcases hτ with rfl | rfl
  · rfl
  · rw [neg_neg]; exact or_comm

omit hν hτ hover in
/-- Away from the boxes of the two crossings nothing has changed. -/
lemma mem_resolvedSet_iff {q : Space × Space} {o₁ o₂ : Bool} (hν : ν = 1 ∨ ν = -1)
    (h₁ : o₁ = true ↔ ν = -1) (h₂ : o₂ = true ↔ ν = 1)
    (hq₁ : q.1 ∉ exchangeBox o₁ ν m κ (-1)) (hq₂ : q.1 ∉ exchangeBox o₂ ν m κ 1) :
    q ∈ resolvedSet ν m κ ↔ q ∈ crossedSet ν m κ := by
  rcases le_or_gt (1 / 2) |crossTime (q.1 1)| with h | h
  · rcases le_abs.1 h with h | h
    · obtain ⟨e1, e2⟩ := shortened_bulge_of_ge (ν := ν) (m := m) (κ := κ) h
      simp only [resolvedSet, crossedSet, mem_union]
      rw [mem_graphSet_congr e1, mem_graphSet_congr (g := fun _ => (m, 0)) e2]
    · obtain ⟨e1, e2⟩ := shortened_bulge_of_le (ν := ν) (m := m) (κ := κ) (y := q.1 1) (by linarith)
      simp only [resolvedSet, crossedSet, mem_union]
      rw [mem_graphSet_congr (g := fun _ => (m, 0)) e1, mem_graphSet_congr e2, or_comm]
  -- at the height of a crossing all four paths run in its box
  obtain ⟨c1, c2⟩ := abs_lt.1 h
  rw [crossTime] at c1 c2
  have hy : 1 / 128 ≤ |q.1 1| := by linarith [bendRadius_le (q.1 1)]
  have hr := bendRadius_eq_abs hy
  obtain ⟨τ, o, hτ, hover, hyτ, hbox⟩ : ∃ (τ : ℝ) (o : Bool), (τ = 1 ∨ τ = -1) ∧
      (o = true ↔ ν = τ) ∧ |q.1 1 - τ / 12| < 1 / 256 ∧ q.1 ∉ exchangeBox o ν m κ τ := by
    rw [hr] at c1 c2
    rcases abs_cases (q.1 1) with ⟨e, -⟩ | ⟨e, -⟩ <;> rw [e] at c1 c2
    · exact ⟨1, o₂, .inl rfl, h₂, abs_lt.2 ⟨by linarith, by linarith⟩, hq₂⟩
    · exact ⟨-1, o₁, .inr rfl, h₁, abs_lt.2 ⟨by linarith, by linarith⟩, hq₁⟩
  obtain ⟨e1, e2, e3⟩ := paths_at_crossing (m := m) (κ := κ) hν hτ hover (y := q.1 1)
    (hyτ.trans (by norm_num))
  have hX := hs.isCrossing hν hτ hover
  set w := crossingPos (1 / 128) (τ / 12) (q.1 1) with hwdef
  have hw : |w| < 1 / 2 := by
    rw [hwdef, crossingPos, abs_div, div_lt_iff₀ (by norm_num)]
    norm_num
    linarith
  have h1 : q.1 1 = τ / 12 + 1 / 128 * w := by rw [hwdef, crossingPos]; ring
  obtain ⟨w1, w2⟩ := abs_lt.1 hw
  have hvb : |(-(1 / 16) : ℝ)| ≤ 1 / 15 := by norm_num
  have h15 : |(0 : ℝ)| ≤ 1 / 15 := by norm_num
  have hslant : q ∉ graphSet (excursion ν m κ) := fun hg => by
    obtain ⟨g0, g2, -⟩ := (mem_graphSet_congr e1).1 hg
    refine hbox (mem_crossingBox hX (u := w) (w := w) (v := slantHeight o - upperHeight o)
      (hw.trans (by norm_num)) (by norm_num) ?_ ?_ h1 (by rw [g2, slantPath]; ring))
    · (cases o <;> simp [slantHeight, upperHeight]); norm_num
    · rw [g0, slantPath, h1]; ring
  have hvert : q ∉ graphSet fun _ => (m, 0) := fun hg => by
    refine hbox (mem_crossingBox hX (u := 0) (w := w) (v := -upperHeight o) (by norm_num)
      (by rw [sub_zero]; linarith) ?_ (by rw [hg.1]; ring) h1 (by rw [hg.2.1]; ring))
    (cases o <;> simp [upperHeight]); norm_num
  have harc : ∀ σ : ℝ, (σ = 1 ∨ σ = -1) →
      q ∉ graphSet (arcPath o (τ * κ) (1 / 128) m (τ / 12) σ) := fun σ hσ hg => by
    obtain ⟨g0, g2, -⟩ := hg
    have ha := smoothingWidth_pos w
    have ha' := smoothingWidth_le_abs_add w
    refine hbox (mem_crossingBox hX (u := (w + σ * smoothingWidth w) / 2) (w := w)
      (v := -bend (((w + (if o then σ else -σ) * smoothingWidth w) / 2) ^ 2))
      ?_ ?_ (by simpa using (bend_sq_mem _).le) g0 h1 g2) <;>
    · rw [abs_lt]
      rcases hσ with rfl | rfl <;> constructor <;> linarith
  have hτ' : -τ = 1 ∨ -τ = -1 := by rcases hτ with rfl | rfl <;> simp
  simp only [resolvedSet, crossedSet, mem_union, hslant, hvert, ← mem_graphSet_congr e2,
    ← mem_graphSet_congr e3, harc τ hτ, harc (-τ) hτ']

end IsSplit

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M] {o : ManifoldOrientation I M}
  {R : Type*} [CommRing R] {φ : Space → M} {C : Set (TangentBundle I M)}
  {L L₀ : FramedLink I M} {m κ : ℝ} {In Out : Finset ℝ} {ν : ℤ}

/-- Resolving the two crossings of an excursion. -/
lemma IsSplit.exists_resolved (hs : IsSplit m κ In Out) (hφ : IsPositiveEmbedding o φ) (A : Rˣ)
    (hν : ν = 1 ∨ ν = -1) {n : ℕ} (hn : (In ∪ Out).card + 2 ≤ n)
    (hL : HoldsInBox φ C (crossedSet (ν : ℝ) m κ ∪ lineSet (In ∪ Out)) L) :
    ∃ L', HoldsInBox φ C (resolvedSet (ν : ℝ) m κ ∪ lineSet (In ∪ Out)) L' ∧
      SkeinModule.mk o R A L - ((A ^ (2 * ν) : Rˣ) : R) • SkeinModule.mk o R A L' ∈
        fewerSpan o R A φ C n := by
  classical
  set Y := In ∪ Out
  have hνR : (ν : ℝ) = 1 ∨ (ν : ℝ) = -1 := by rcases hν with rfl | rfl <;> simp
  set o₁ : Bool := decide ((ν : ℝ) = -1)
  set o₂ : Bool := decide ((ν : ℝ) = 1)
  have h₁ : o₁ = true ↔ (ν : ℝ) = -1 := decide_eq_true_iff
  have h₂ : o₂ = true ↔ (ν : ℝ) = 1 := decide_eq_true_iff
  have hX₁ := hs.isCrossing hνR (.inr rfl) h₁
  have hX₂ := hs.isCrossing hνR (.inl rfl) h₂
  set U₁ := exchangeBox o₁ (ν : ℝ) m κ (-1) with hU₁
  set U₂ := exchangeBox o₂ (ν : ℝ) m κ 1 with hU₂
  have sep : ∀ {p : Space}, p ∈ U₁ → p ∉ U₂ := fun {p} h h' => by
    have := abs_lt.1 (crossingBox_bounds hX₁ h).2
    have := abs_lt.1 (crossingBox_bounds hX₂ h').2
    linarith
  -- the points of the strands at the level of a crossing, outside its box
  have count : ∀ (y : ℝ), y = -1 / 12 ∨ y = 1 / 12 → ∀ q : Space × Space, q.1 1 = y →
      q.1 ∉ U₁ → q.1 ∉ U₂ → q ∈ crossedSet (ν : ℝ) m κ ∪ lineSet Y →
      q.1 ∈ Y.image fun x => graphPt (x, 0) y := fun y hy q hqy h1 h2 hq => by
    rcases hq with hq | hq
    · exfalso
      have hw : |crossTime (q.1 1)| < 1 / 2 := by
        rw [hqy, crossTime]
        rcases hy with rfl | rfl <;> rw [bendRadius_eq_abs (by norm_num)] <;> norm_num
      obtain ⟨c1, c2⟩ := abs_lt.1 hw
      rcases hy with rfl | rfl
      · obtain ⟨e1, -⟩ := paths_at_crossing (m := m) (κ := κ) hνR (.inr rfl) h₁ (y := q.1 1)
          (by rw [hqy]; norm_num)
        refine h1 ?_
        rcases hq with hq | hq
        · obtain ⟨g0, g2, -⟩ := (mem_graphSet_congr e1).1 hq
          refine mem_crossingBox hX₁ (u := 0) (w := 0) (v := slantHeight o₁ - upperHeight o₁)
            (by norm_num) (by norm_num) ?_ ?_ (by rw [hqy]; ring) (by rw [g2, slantPath]; ring)
          · (cases o₁ <;> simp [slantHeight, upperHeight]); norm_num
          · rw [g0, slantPath, hqy]; ring
        · refine mem_crossingBox hX₁ (u := 0) (w := 0) (v := -upperHeight o₁) (by norm_num)
            (by norm_num) ?_ (by rw [hq.1]; ring) (by rw [hqy]; ring) (by rw [hq.2.1]; ring)
          (cases o₁ <;> simp [upperHeight]); norm_num
      · obtain ⟨e1, -⟩ := paths_at_crossing (m := m) (κ := κ) hνR (.inl rfl) h₂ (y := q.1 1)
          (by rw [hqy]; norm_num)
        refine h2 ?_
        rcases hq with hq | hq
        · obtain ⟨g0, g2, -⟩ := (mem_graphSet_congr e1).1 hq
          refine mem_crossingBox hX₂ (u := 0) (w := 0) (v := slantHeight o₂ - upperHeight o₂)
            (by norm_num) (by norm_num) ?_ ?_ (by rw [hqy]; ring) (by rw [g2, slantPath]; ring)
          · (cases o₂ <;> simp [slantHeight, upperHeight]); norm_num
          · rw [g0, slantPath, hqy]; ring
        · refine mem_crossingBox hX₂ (u := 0) (w := 0) (v := -upperHeight o₂) (by norm_num)
            (by norm_num) ?_ (by rw [hq.1]; ring) (by rw [hqy]; ring) (by rw [hq.2.1]; ring)
          (cases o₂ <;> simp [upperHeight]); norm_num
    · exact Finset.mem_image.2 ⟨q.1 0, hq.1, by
        rw [← hqy]; conv_rhs => rw [← graphPt_eq_self q.1]
        rw [hq.2.1]⟩
  have hcard : ∀ y : ℝ, (Y.image fun x => graphPt (x, 0) y).card + 2 ≤ n := fun y =>
    le_trans (Nat.add_le_add_right Finset.card_image_le 2) hn
  -- the first crossing
  obtain ⟨L₁, hL₁, hm₁⟩ := Encircling.exists_resolved hφ A hν hX₁ hL (n := n)
    (P := Y.image fun x => graphPt (x, 0) (-1 / 12)) (ext fun q =>
      and_congr_left fun hq => (hs.mem_crossedSet_iff hνR (.inr rfl) h₁ hq).1)
    (fun q hq hy hU => count _ (.inl rfl) q hy hU (fun h => by
      have := abs_lt.1 (crossingBox_bounds hX₂ h).2
      rw [hy] at this
      norm_num at this) hq.1) (hcard _)
  -- the second crossing
  obtain ⟨L₂, hL₂, hm₂⟩ := Encircling.exists_resolved hφ A hν hX₂ hL₁ (n := n)
    (P := Y.image fun x => graphPt (x, 0) (1 / 12)) (ext fun q => by
      refine and_congr_left fun hq => ?_
      have hnot : q.1 ∉ U₁ := fun h => sep h hq
      rw [← (hs.mem_crossedSet_iff hνR (.inl rfl) h₂ hq).1]
      exact ⟨fun h => h.elim And.left fun h => absurd h.2 hnot, fun h => .inl ⟨h, hnot⟩⟩)
    (fun q hq hy hU => by
      have hnot : q.1 ∉ U₁ := fun h => by
        have := abs_lt.1 (crossingBox_bounds hX₁ h).2
        rw [hy] at this
        norm_num at this
      refine count _ (.inr rfl) q hy hnot hU ?_
      exact hq.1.elim And.left fun h => absurd h.2 hnot) (hcard _)
  refine ⟨L₂, hL₂.congr (ext fun q => ?_), ?_⟩
  · refine and_congr_left fun _ => ?_
    by_cases hq₂ : q.1 ∈ U₂
    · have h := (hs.mem_crossedSet_iff hνR (.inl rfl) h₂ hq₂).2
      exact ⟨fun hq => hq.elim (fun hq => absurd hq₂ hq.2) fun hq => h.2 hq.1,
        fun hq => .inr ⟨h.1 hq, hq₂⟩⟩
    by_cases hq₁ : q.1 ∈ U₁
    · have h := (hs.mem_crossedSet_iff hνR (.inr rfl) h₁ hq₁).2
      refine ⟨fun hq => ?_, fun hq => .inl ⟨.inr ⟨h.1 hq, hq₁⟩, hq₂⟩⟩
      rcases hq with ⟨hq | hq, -⟩ | hq
      exacts [absurd hq₁ hq.2, h.2 hq.1, absurd hq.2 hq₂]
    · have h := hs.mem_resolvedSet_iff hνR h₁ h₂ hq₁ hq₂
      refine ⟨fun hq => ?_, fun hq => .inl ⟨.inl ⟨hq.imp h.1 id, hq₁⟩, hq₂⟩⟩
      rcases hq with ⟨hq | hq, -⟩ | hq
      exacts [hq.1.imp h.2 id, absurd hq.2 hq₁, absurd hq.2 hq₂]
  · rw [two_mul, zpow_add, Units.val_mul, mul_smul]
    have := Submodule.add_mem _ hm₁ (Submodule.smul_mem _ ((A ^ ν : Rˣ) : R) hm₂)
    rwa [smul_sub, sub_add_sub_cancel] at this

/-- A straight strand with a bulge beside a path to its right: some link holds it, and it is
isotopic to the straight strand. -/
lemma IsSplit.exists_bulge (hs : IsSplit m κ In Out) (hφ : IsPositiveEmbedding o φ) {ν : ℝ}
    {f : ℝ → ℝ × ℝ} (hf : Continuous f) (hgt : ∀ y, m < (f y).1)
    (hL : HoldsInBox φ C
      (graphSet (fun _ => (m, 0)) ∪ (graphSet f ∪ lineSet (In ∪ Out))) L) :
    ∃ L', HoldsInBox φ C (graphSet (bulge ν m κ) ∪ (graphSet f ∪ lineSet (In ∪ Out))) L' ∧
      L'.IsIsotopic L := by
  set Q := graphSet f ∪ lineSet (In ∪ Out)
  have hw := hs.pos
  have hm : |m| + κ < 1 := by
    rw [abs_of_neg (by linarith [hs.upper])]; linarith [hs.lower, hs.slope_lt]
  have hQv : ∀ q ∈ Q, q.2 = vertical := fun q hq => hq.elim (·.2.2) (·.2.2)
  have hpull : ∀ g : ℝ → ℝ × ℝ, (∀ y, (g y).1 ∈ Ioc (m - κ) m) → (∀ y, |(g y).2| < 1) →
      ∀ q ∈ inBox (graphSet g), q.1 ∈ stripChart m κ '' modelBox := fun g hg hg2 q hq => by
    obtain ⟨⟨g0, g2, -⟩, hb⟩ := hq
    refine ⟨graphPt ((q.1 0 - m) / κ, q.1 2) (q.1 1), graphPt_mem_modelBox.2 ⟨?_, hb 1, hb 2⟩, ?_⟩
    · rw [abs_div, abs_of_pos hw, div_lt_one hw, g0, abs_lt]
      exact ⟨by linarith [(hg (q.1 1)).1], by linarith [(hg (q.1 1)).2]⟩
    · ext i; fin_cases i <;> simp [stripChart, graphPt]
      field_simp
      ring
  have hψ : IsPositiveEmbedding o (φ ∘ stripChart m κ) :=
    (isPositiveEmbedding_stripChart hw).comp hφ.2.1 hφ.1.injective hφ.isOrientationPreserving
  set g := fun y : ℝ => (((bulge ν m κ y).1 - m) / κ, (bulge ν m κ y).2)
  have hg : stripSet m κ (graphSet (bulge ν m κ)) = graphSet g := stripSet_graphSet hw.ne' _
  have h0 : stripSet m κ (graphSet fun _ => (m, 0)) = axisSet := by
    rw [stripSet_graphSet hw.ne', ← graphSet_zero]; simp [Prod.zero_eq_mk]
  have hv : ∀ g : ℝ → ℝ × ℝ, ∀ q ∈ graphSet g, q.2 = vertical := fun g q hq => hq.2.2
  have hiff := fun (g : ℝ → ℝ × ℝ) (L : FramedLink I M) hg1 hg2 =>
    holdsInBox_strip_iff (L := L) (Q := Q) hφ hm hw hL.1 (hv g) hQv (hpull g hg1 hg2)
  have hstrand := (hiff _ L (fun _ => ⟨by linarith, le_rfl⟩) fun _ => by simp).2 hL
  rw [stripSet_union, h0] at hstrand
  have hclosed : IsClosed (Prod.fst '' Q) := by
    rw [image_union]
    exact (isClosed_image_fst_graphSet hf).union (isClosed_image_fst_lineSet _)
  have hpos : Prod.fst '' stripSet m κ Q = stripChart m κ ⁻¹' (Prod.fst '' Q) := by
    ext p
    constructor
    · rintro ⟨q, hq, rfl⟩; exact ⟨_, hq, rfl⟩
    · rintro ⟨⟨x, v⟩, hq, rfl⟩; exact ⟨(p, v), hq, rfl⟩
  have hblend : ∀ s y, graphPt (blend s (g y) 0) y ∉ Prod.fst '' stripSet m κ Q := fun s y h => by
    have e : stripChart m κ (graphPt (blend s (g y) 0) y) =
        graphPt (blend s (bulge ν m κ y) (m, 0)) y := by
      ext i
      fin_cases i <;> simp [stripChart, graphPt, blend, g]
      field_simp
      ring
    rw [hpos, mem_preimage, e] at h
    exact hs.bulge_blend_notMem (ν := ν) hgt s y h
  have hS : IsStrand (φ ∘ stripChart m κ) (stripOutside I φ C m κ Q) (stripSet m κ Q) L :=
    ⟨hψ.1, hψ.2.1, fun p => hψ.bijective_mfderiv p, hstrand,
      by rw [hpos]; exact hclosed.preimage (isPositiveEmbedding_stripChart hw).1.continuous,
      fun σ => by
        simpa [blend_eq_one_right le_rfl, graphPt_zero_eq_axis] using hblend 1 σ⟩
  obtain ⟨L', hL'⟩ := hS.exists_holds_path hs.isPath_bulge isFrame_vertical (fun _ => by simp)
    fun y => by simpa [blend_eq_zero_left le_rfl] using hblend 0 y
  refine ⟨L', (hiff _ L' hs.bulge_fst_mem fun y => IsSplit.abs_bulge_snd_lt y).1 ?_,
    hS.isIsotopic_paths hs.isPath_bulge isPath_zero isFrame_vertical isFrame_vertical
      (fun _ _ => by simp) (fun s y _ => hblend s y) hL'
      (by rwa [framedGraph_vertical, graphSet_zero])⟩
  rw [framedGraph_vertical] at hL'
  rwa [stripSet_union, hg]

lemma lineSet_insert (m : ℝ) (X : Finset ℝ) :
    lineSet (insert m X) = graphSet (fun _ => (m, 0)) ∪ lineSet X := by
  ext q
  simp [mem_lineSet]

/-- One exchange: a strand that winds round the strands in `In` and the one at `m` is, up to fewer
points, `A ^ (2 ν)` times one that winds round those in `In` only. -/
theorem exists_winding_step (hφ : IsPositiveEmbedding o φ) (A : Rˣ) (hν : ν = 1 ∨ ν = -1)
    (hm : -(1 / 2) < m) (hm0 : m < 0) (hi : ∀ x ∈ In, m < x) (ho : ∀ x ∈ Out, x < m)
    (hneg : ∀ x ∈ In ∪ Out, x < 0) {n : ℕ} (hn : (In ∪ Out).card + 2 ≤ n)
    (hS : IsStrand φ C (lineSet (insert m In ∪ Out)) L₀) {P : ℝ → ℝ × ℝ}
    (hP : IsWinding (ν : ℝ) (insert m In) Out P)
    (hL : HoldsInBox φ C (graphSet P ∪ lineSet (insert m In ∪ Out)) L) :
    ∃ P' L', IsWinding (ν : ℝ) In (insert m Out) P' ∧
      HoldsInBox φ C (graphSet P' ∪ lineSet (In ∪ insert m Out)) L' ∧
      SkeinModule.mk o R A L - ((A ^ (2 * ν) : Rˣ) : R) • SkeinModule.mk o R A L' ∈
        fewerSpan o R A φ C n := by
  obtain ⟨κ, hs⟩ := exists_isSplit hm hm0 hi ho hneg
  have hνR : (ν : ℝ) = 1 ∨ (ν : ℝ) = -1 := by rcases hν with rfl | rfl <;> simp
  have hexc := hs.isWinding_excursion hνR
  have hret := hs.isWinding_retreat hνR
  have eX : lineSet (insert m In ∪ Out) = graphSet (fun _ => (m, 0)) ∪ lineSet (In ∪ Out) := by
    rw [Finset.insert_union, lineSet_insert]
  have eX' : In ∪ insert m Out = insert m In ∪ Out := by
    rw [Finset.union_insert, Finset.insert_union]
  have hfv := fun {W : ℝ → ℝ × ℝ} => (framedGraph_vertical W).symm
  -- the standard excursion
  obtain ⟨Lq, hLq⟩ := hS.exists_holds_path hexc.isPath isFrame_vertical (fun _ => by simp)
    hexc.notMem
  rw [← hfv] at hLq
  have hiso₁ := hS.isIsotopic_winding hP hexc hL hLq
  have hLq' : HoldsInBox φ C
      (crossedSet (ν : ℝ) m κ ∪ lineSet (In ∪ Out)) Lq := by
    rwa [crossedSet, union_assoc, ← eX]
  obtain ⟨L₂, hL₂, hm₂⟩ := hs.exists_resolved hφ A hν hn hLq'
  -- the retreat
  obtain ⟨La, hLa⟩ := hS.exists_holds_path hret.isPath isFrame_vertical (fun _ => by simp)
    (eX' ▸ hret.notMem)
  rw [← hfv] at hLa
  refine ⟨_, La, hret, eX' ▸ hLa, ?_⟩
  -- the bulge beside the retreat, and beside the straight strand
  obtain ⟨Lab, hLab, hiso₂⟩ := hs.exists_bulge hφ (ν := (ν : ℝ)) hret.isPath.smooth.continuous
    hs.retreat_fst_gt (L := La) (by rwa [← union_assoc, union_comm (graphSet fun _ => _),
      union_assoc, ← eX])
  obtain ⟨Lb, hLb, -⟩ := hs.exists_bulge hφ (ν := (ν : ℝ)) (f := fun _ => 0) continuous_const
    (fun _ => hm0) (L := L₀) (by
      rw [graphSet_zero, ← union_assoc, union_comm (graphSet fun _ => _), union_assoc, ← eX]
      exact hS.holds)
  have hSb : IsStrand φ C (graphSet (bulge (ν : ℝ) m κ) ∪ lineSet (In ∪ Out)) Lb := by
    refine ⟨hS.isOpenEmbedding, hS.smooth, hS.bijective_mfderiv, ?_, ?_, ?_⟩
    · rwa [graphSet_zero, ← union_assoc, union_comm (graphSet (bulge _ _ _)), union_assoc] at hLb
    · rw [image_union]
      exact (isClosed_image_fst_graphSet contDiff_bulge.continuous).union
        (isClosed_image_fst_lineSet _)
    · intro σ h
      rw [image_union] at h
      rcases h with h | h
      · have := congrArg Prod.fst (mem_image_fst_graphSet.1 h)
        simp [axis] at this
        linarith [(hs.bulge_fst_mem (ν := (ν : ℝ)) σ).2]
      · have := hs.neg _ (mem_image_fst_lineSet.1 h).1
        simp [axis] at this
  have hiso₃ : L₂.IsIsotopic Lab := by
    refine hSb.isIsotopic_paths hs.isPath_shortened hret.isPath isFrame_vertical isFrame_vertical
      (fun _ _ => by simp) (fun s y _ => hs.shortened_blend_notMem hνR s y) ?_ ?_
    · rw [← hfv]; rwa [resolvedSet, union_assoc] at hL₂
    · rw [← hfv]
      rwa [← union_assoc, union_comm (graphSet (retreat _ _ _)), union_assoc]
  rwa [SkeinModule.mk_eq_mk_of_isIsotopic hiso₁, ← SkeinModule.mk_eq_mk_of_isIsotopic hiso₂,
    ← SkeinModule.mk_eq_mk_of_isIsotopic hiso₃]

/-- **Exchanges.** A strand that winds once round the strands in `In` is, up to links that meet
some level in two points fewer, `A ^ (2 ν |In|)` times the straight strand. -/
theorem mk_winding_sub_smul_mem (hφ : IsPositiveEmbedding o φ) (A : Rˣ) (hν : ν = 1 ∨ ν = -1)
    (hX : ∀ x ∈ In ∪ Out, x ∈ Ioo (-(1 / 2) : ℝ) 0) (hlt : ∀ x ∈ In, ∀ z ∈ Out, z < x)
    {n : ℕ} (hn : (In ∪ Out).card + 1 ≤ n) (hS : IsStrand φ C (lineSet (In ∪ Out)) L₀)
    {P : ℝ → ℝ × ℝ} (hP : IsWinding (ν : ℝ) In Out P)
    (hL : HoldsInBox φ C (graphSet P ∪ lineSet (In ∪ Out)) L) :
    SkeinModule.mk o R A L - ((A ^ (2 * ν * In.card) : Rˣ) : R) • SkeinModule.mk o R A L₀ ∈
      fewerSpan o R A φ C n := by
  induction In using Finset.induction_on_min generalizing Out P L with
  | empty =>
    simp only [Finset.card_empty, Nat.cast_zero, mul_zero, zpow_zero, Units.val_one, one_smul]
    have hiso : L.IsIsotopic L₀ := hS.isIsotopic_winding hP
      (isWinding_zero _ fun x hx => (hX x (Finset.mem_union_right _ hx)).2) hL
      (by rw [graphSet_zero]; exact hS.holds)
    rw [SkeinModule.mk_eq_mk_of_isIsotopic hiso, sub_self]
    exact zero_mem _
  | insert m In hmin ih =>
    have hm := hX m (by simp)
    have hmIn : m ∉ In := fun h => lt_irrefl m (hmin m h)
    have eX : In ∪ insert m Out = insert m In ∪ Out := by
      rw [Finset.union_insert, Finset.insert_union]
    have hsub : In ∪ Out ⊆ insert m In ∪ Out :=
      Finset.union_subset_union (Finset.subset_insert _ _) le_rfl
    have hno : m ∉ In ∪ Out := fun h => (Finset.mem_union.1 h).elim hmIn fun h =>
      lt_irrefl m (hlt m (Finset.mem_insert_self _ _) m h)
    have hn' : (In ∪ Out).card + 2 ≤ n := by
      rw [Finset.insert_union, Finset.card_insert_of_notMem hno] at hn
      omega
    obtain ⟨P', L', hP', hL', hstep⟩ := exists_winding_step (R := R) hφ A hν hm.1 hm.2 hmin
      (fun z hz => hlt m (Finset.mem_insert_self _ _) z hz) (fun x hx => (hX x (hsub hx)).2) hn'
      hS hP hL
    have := ih (Out := insert m Out) (fun x hx => hX x (eX ▸ hx))
      (fun x hx z hz => (Finset.mem_insert.1 hz).elim (fun h => h ▸ hmin x hx)
        (hlt x (Finset.mem_insert_of_mem hx) z)) (eX.symm ▸ hn) (eX.symm ▸ hS) hP' hL'
    have := Submodule.add_mem _ hstep
      (Submodule.smul_mem _ ((A ^ (2 * ν) : Rˣ) : R) this)
    rwa [smul_sub, sub_add_sub_cancel, ← mul_smul, ← Units.val_mul, ← zpow_add,
      show 2 * ν + 2 * ν * (In.card : ℤ) = 2 * ν * ((insert m In).card : ℤ) by
        rw [Finset.card_insert_of_notMem hmIn]; push_cast; ring] at this

end Canon.Skein.Encircling
