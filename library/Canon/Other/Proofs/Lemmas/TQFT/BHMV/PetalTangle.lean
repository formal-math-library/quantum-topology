import Canon.Other.Proofs.Lemmas.DiagramAlgebra.TemperleyLieb.RowBend
import Canon.Other.Proofs.Lemmas.Skein.Finiteness.BandReduction.SplitFamily
import Canon.Other.Proofs.Lemmas.TQFT.BHMV.PetalStrands

/-!
# The tangle between two rows of petals

Petals in the handlebody and petals above it, turned upside down, pass through a box for each
hole. Whatever split tangles fill the boxes, stubs, arcs and the tangles form a tangle between the
two cuts whose matching puts the upper matching of a box on the left bundles of its petals and the
lower one on the right bundles.

## Main results

* `Canon.BHMVPlanar.isPlanarTangle_petalMiddle`
-/

noncomputable section

open Set Function Real Sum
open Canon.PlanarMatching (petalSize petalPlace petalMatching leftPlace rightPlace leftBend
  rightBend rowMap)
open Canon.Skein (IsPlanarTangle stripEnd)
open Canon.Skein.Encircling (SplitTangle)
open scoped ContDiff

namespace Canon.BHMVPlanar

/-- Reflection in a horizontal line of the plane, with the line at half the given height. -/
def mirror (Y : ℝ) (p : ℝ × ℝ) : ℝ × ℝ := (p.1, Y - p.2)

lemma mirror_mirror (Y : ℝ) (p : ℝ × ℝ) : mirror Y (mirror Y p) = p :=
  Prod.ext rfl (sub_sub_cancel Y p.2)

lemma injective_mirror (Y : ℝ) : Injective (mirror Y) :=
  LeftInverse.injective (mirror_mirror Y)

lemma continuous_mirror (Y : ℝ) : Continuous (mirror Y) :=
  continuous_fst.prodMk (continuous_const.sub continuous_snd)

/-- A box over the hole of centre `c` for `a` legs near the first axis and `b` above the
handlebody. -/
structure PetalBox (Y c : ℝ) (a b : ℕ) where
  /-- The coordinates of the box. -/
  chart : ℝ × ℝ → ℝ × ℝ
  /-- The positions of the legs in the row of the box. -/
  pos : Fin a ⊕ Fin b → ℝ
  /-- The scale of the levels of the box. -/
  scale : ℝ
  scale_pos : 0 < scale
  scale_le : scale ≤ 1 / 500
  contDiff : ContDiff ℝ ∞ chart
  injective : Injective chart
  det_pos : ∀ p, 0 < (fderiv ℝ chart p (1, 0)).1 * (fderiv ℝ chart p (0, 1)).2 -
    (fderiv ℝ chart p (0, 1)).1 * (fderiv ℝ chart p (1, 0)).2
  abs_pos_lt : ∀ w, |pos w| < 1 / 16
  pos_inl_lt : ∀ i i', pos (inl i) < pos (inl i') ↔ i' < i
  pos_inl_lt_inr : ∀ i j, pos (inl i) < pos (inr j)
  pos_inr_lt : ∀ j j', pos (inr j) < pos (inr j') ↔ j < j'
  chart_inl : ∀ i s, chart (pos (inl i), s) =
    (c - 5 / 4 + legPos a i, -legPos a i - scale * arctan s)
  chart_inr : ∀ j s, chart (pos (inr j), s) =
    (c - 5 / 4 + legPos b j, Y + legPos b j + scale * arctan s)
  chart_mem : ∀ p, |p.1| ≤ 1 → (chart p).1 ∈ Ioo (c - 5 / 4 - 1 / 100) (c - 5 / 4 + 5 / 8) ∧
    (chart p).2 ∈ Ioo (-(5 / 8)) (Y + 5 / 8)
  fst_eq_inl : ∀ i p, (chart p).1 = c - 5 / 4 + legPos a i → (chart p).2 < Y / 2 →
    p.1 = pos (inl i)
  fst_eq_inr : ∀ j p, (chart p).1 = c - 5 / 4 + legPos b j → Y / 2 ≤ (chart p).2 →
    p.1 = pos (inr j)
  snd_outside : ∀ p, 1 / 20 ≤ (chart p).1 - (c - 5 / 4) → (chart p).2 < 0 ∨ Y < (chart p).2
  clear_of_body : ∀ p, 1 / 2 ≤ |p.1| → |p.1| ≤ 1 →
    ((chart p).1 - c) ^ 2 + (chart p).2 ^ 2 < 1 ∨ Y < (chart p).2

/-- One chart over a hole has boxes for all numbers of legs below and above. -/
theorem exists_petalBox_chart {Y : ℝ} (hY : 4 ≤ Y) (c : ℝ) :
    ∃ G : ℝ × ℝ → ℝ × ℝ, ∀ a b, ∃ B : PetalBox Y c a b, B.chart = G := by
  obtain ⟨G, ε, h₁, h₂, h₃, h₄, h₅, h₁₂, h₁₅, h₁₆, h⟩ := exists_petalBox (c - 5 / 4) hY
  refine ⟨G, fun a b => ?_⟩
  obtain ⟨x, h₆, h₇, h₈, h₉, h₁₀, h₁₁, h₁₃, h₁₄⟩ := h a b
  exact ⟨⟨G, x, ε, h₁, h₂, h₃, h₄, h₅, h₆, h₇, h₈, h₉, h₁₀, h₁₁, h₁₂, h₁₃, h₁₄, h₁₅,
    fun p h h' => by simpa using h₁₆ p h h'⟩, rfl⟩

namespace PetalBox

variable {Y c : ℝ} {a b : ℕ} (B : PetalBox Y c a b)

/-- The row of the box, from left to right. -/
def row (r : Fin (a + b)) : ℝ := B.pos ((leftPlace a b).symm r)

lemma row_leftPlace (w : Fin a ⊕ Fin b) : B.row (leftPlace a b w) = B.pos w := by
  rw [row, Equiv.symm_apply_apply]

lemma strictMono_row : StrictMono B.row := by
  intro r r' h
  obtain ⟨w, rfl⟩ := (leftPlace a b).surjective r
  obtain ⟨w', rfl⟩ := (leftPlace a b).surjective r'
  rw [B.row_leftPlace, B.row_leftPlace]
  rw [Fin.lt_def] at h
  rcases w with i | k <;> rcases w' with i' | k' <;>
    simp only [PlanarMatching.leftPlace_inl, PlanarMatching.leftPlace_inr] at h
  · exact (B.pos_inl_lt i i').2 (Fin.lt_def.2 (by omega))
  · exact B.pos_inl_lt_inr i k'
  · omega
  · exact (B.pos_inr_lt k k').2 (Fin.lt_def.2 (by omega))

lemma abs_row_lt (r : Fin (a + b)) : |B.row r| < 1 / 16 := B.abs_pos_lt _

lemma abs_scale_le : |B.scale| ≤ 1 / 500 := by
  rw [abs_of_pos B.scale_pos]; exact B.scale_le

end PetalBox

lemma rightPlace_eq_leftPlace_rev {a b : ℕ} (w : Fin a ⊕ Fin b) :
    rightPlace a b w = leftPlace a b (w.map Fin.rev Fin.rev) := by
  refine Fin.ext ?_
  rcases w with i | k <;>
    simp [PlanarMatching.leftPlace_inl, PlanarMatching.leftPlace_inr,
      PlanarMatching.rightPlace_inl, PlanarMatching.rightPlace_inr, Fin.val_rev] <;> omega

variable {g : ℕ} {Y : ℝ} {a b : Fin g → ℕ} (B : ∀ j, PetalBox Y (petalCentre j) (a j) (b j))

/-- The part outside the box of the strand at an end of the left (`false`) or right (`true`)
bundle of a petal. -/
def petalSide (a : Fin g → ℕ) (j : Fin g) (ε : ℝ) : Bool → Fin (a j) → Set (ℝ × ℝ)
  | false, i => petalStub a j ε i
  | true, i => petalArc a j ε i.rev

/-- The part outside its box of the strand at an end on one of the two cuts. -/
def sidePiece (j : Fin g) (s : Bool) : Fin (a j) ⊕ Fin (b j) → Set (ℝ × ℝ) :=
  Sum.elim (petalSide a j (B j).scale s) fun i => mirror Y '' petalSide b j (B j).scale s i

/-- The point of the box next to an end of a bundle. -/
def boxEnd (j : Fin g) : Bool → Fin (a j) ⊕ Fin (b j) → ℝ × ℝ
  | false, w => ((B j).pos w, 1)
  | true, w => ((B j).pos (w.map Fin.rev Fin.rev), -1)

/-- The strands between the cuts, with the given sets in the boxes. -/
def petalMiddle (S : Fin g → Set (ℝ × ℝ)) : Set (ℝ × ℝ) :=
  ⋃ j, ((⋃ s, ⋃ w, sidePiece B j s w) ∪ (B j).chart '' S j)

/-- The ends of the bundles of a petal on the cuts. -/
def petalEnd (a b : Fin g → ℕ) (j : Fin g) (s : Bool) (w : Fin (a j) ⊕ Fin (b j)) :
    Fin (petalSize a) ⊕ Fin (petalSize b) :=
  w.map (petalPlace a j s) (petalPlace b j s)

variable {B} {j : Fin g} {ε : ℝ}

/-- The matchings on the left and right bundles of a petal made by a split tangle in its box. -/
def boxDiagram (T : SplitTangle (B j).row) :
    PlanarMatching (a j) (b j) × PlanarMatching (a j) (b j) :=
  (leftBend.symm T.upperMatching, rightBend.symm T.lowerMatching)

lemma petalSide_bounds (hε : |ε| ≤ 1 / 500) {s : Bool} {i : Fin (a j)} {q : ℝ × ℝ}
    (hq : q ∈ petalSide a j ε s i) :
    |q.1 - petalCentre j| < 6 / 5 ∧ q.2 ∈ Icc (-(4 / 5)) (3 / 2) ∧
      (q.2 = -(4 / 5) → q.1 = legX a j s i) := by
  cases s
  · obtain ⟨h₁, h₂, h₃⟩ := mem_petalStub_bounds hε hq
    exact ⟨h₁, ⟨h₂, by linarith⟩, fun _ => hq.1⟩
  · obtain ⟨h₁, h₂⟩ := mem_petalArc_bounds hε hq
    refine ⟨h₁, h₂, fun h => ?_⟩
    have := exitLevel_mem hε (-1) i.rev
    rcases hq with (⟨-, h', -⟩ | hq) | ⟨e, -⟩
    · linarith [this.1]
    · linarith [(petalCap_cases hq).2.1.1]
    · rwa [Fin.rev_rev] at e

lemma petalSide_spec (hε : |ε| ≤ 1 / 500) (s : Bool) (i : Fin (a j)) :
    IsCompact (petalSide a j ε s i) ∧ IsConnected (petalSide a j ε s i) ∧
      (legX a j s i, -(4 / 5)) ∈ petalSide a j ε s i ∧
      (legX a j false (if s then i.rev else i),
        exitLevel a j ε (if s then -1 else 1) (if s then i.rev else i)) ∈ petalSide a j ε s i := by
  cases s
  · exact petalStub_spec hε i
  · obtain ⟨h₁, h₂, h₃, h₄⟩ := petalArc_spec hε i.rev
    exact ⟨h₁, h₂, by rwa [Fin.rev_rev] at h₄, h₃⟩

lemma disjoint_petalSide (hε : 0 < ε) (hε' : ε ≤ 1 / 500) {s s' : Bool} {i i' : Fin (a j)}
    (h : (s, i) ≠ (s', i')) : Disjoint (petalSide a j ε s i) (petalSide a j ε s' i') := by
  cases s <;> cases s'
  exacts [disjoint_petalStub fun e => h (by rw [e]), disjoint_petalStub_petalArc hε hε' _ _,
    (disjoint_petalStub_petalArc hε hε' _ _).symm,
    disjoint_petalArc fun e => h (by rw [Fin.rev_injective e])]

/-- The strand at an end lies on a leg of its box wherever it passes the box. -/
lemma petalSide_near {s : Bool} {i : Fin (a j)} {q : ℝ × ℝ} (hq : q ∈ petalSide a j ε s i)
    (hx : q.1 < petalCentre j + 21 / 20)
    (hclear : petalCentre j - 6 / 5 ≤ q.1 → q.2 < 4 / 5 ∨ 3 / 2 < q.2) :
    q.1 = legX a j false (if s then i.rev else i) ∧
      if s then exitLevel a j ε (-1) i.rev ≤ q.2 else q.2 ≤ exitLevel a j ε 1 i := by
  cases s
  · exact ⟨hq.1, hq.2.2⟩
  · rcases hq with (⟨h₁, h₂, -⟩ | hq) | ⟨h₁, -⟩
    · exact ⟨h₁, h₂⟩
    · obtain ⟨⟨h₁, -⟩, ⟨h₂, h₂'⟩, -⟩ := petalCap_cases hq
      rcases hclear ((legX_mem a j i.rev).1.1.le.trans h₁) with h | h <;> linarith
    · have := (legX_mem a j i.rev.rev).2.1
      linarith

/-- Where the pieces of strands outside the boxes lie, and their ends. -/
lemma sidePiece_bounds (hY : 4 ≤ Y) {s : Bool} {w : Fin (a j) ⊕ Fin (b j)} {q : ℝ × ℝ}
    (hq : q ∈ sidePiece B j s w) :
    |q.1 - petalCentre j| < 3 / 2 ∧ q.2 ∈ Icc (-(4 / 5)) (Y + 4 / 5) ∧
      (q.2 = -(4 / 5) ∨ q.2 = Y + 4 / 5 →
        q = stripEnd (petalRow a) (petalRow b) (-(4 / 5)) (Y + 4 / 5) (petalEnd a b j s w)) := by
  rcases w with i | i
  · obtain ⟨h₁, ⟨h₂, h₂'⟩, h₃⟩ := petalSide_bounds (B j).abs_scale_le hq
    refine ⟨by linarith, ⟨h₂, by linarith⟩, fun h => ?_⟩
    rcases h with h | h
    · exact Prod.ext ((h₃ h).trans (by simp [stripEnd, petalEnd])) h
    · linarith
  · obtain ⟨p, hp, rfl⟩ := hq
    obtain ⟨h₁, ⟨h₂, h₂'⟩, h₃⟩ := petalSide_bounds (B j).abs_scale_le hp
    simp only [mirror]
    refine ⟨by linarith, ⟨by linarith, by linarith⟩, fun h => ?_⟩
    rcases h with h | h
    · linarith
    · exact Prod.ext ((h₃ (by linarith)).trans (by simp [stripEnd, petalEnd])) h

lemma sidePiece_spec (s : Bool) (w : Fin (a j) ⊕ Fin (b j)) :
    IsCompact (sidePiece B j s w) ∧ IsConnected (sidePiece B j s w) ∧
      (B j).chart (boxEnd B j s w) ∈ sidePiece B j s w ∧
      stripEnd (petalRow a) (petalRow b) (-(4 / 5)) (Y + 4 / 5) (petalEnd a b j s w) ∈
        sidePiece B j s w := by
  rcases w with i | i
  · obtain ⟨h₁, h₂, h₃, h₄⟩ := petalSide_spec (B j).abs_scale_le s i
    refine ⟨h₁, h₂, ?_, mem_of_eq_of_mem (by simp [stripEnd, petalEnd]) h₃⟩
    cases s <;> refine mem_of_eq_of_mem ?_ h₄ <;>
      simp [boxEnd, (B j).chart_inl, legX, exitLevel]
  · obtain ⟨h₁, h₂, h₃, h₄⟩ := petalSide_spec (a := b) (B j).abs_scale_le s i
    refine ⟨h₁.image (continuous_mirror Y), h₂.image _ (continuous_mirror Y).continuousOn,
      ⟨_, h₄, ?_⟩, _, h₃, by simp [mirror, stripEnd, petalEnd]⟩
    cases s <;> simp [boxEnd, (B j).chart_inr, mirror, legX, exitLevel] <;> ring

/-- A box meets a piece outside it only in its end. -/
lemma eq_boxEnd_of_chart_mem (hY : 4 ≤ Y) {s : Bool} {w : Fin (a j) ⊕ Fin (b j)} {p : ℝ × ℝ}
    (hp₁ : |p.1| ≤ 1) (hp₂ : p.2 ∈ Icc (-1) 1) (h : (B j).chart p ∈ sidePiece B j s w) :
    p = boxEnd B j s w := by
  have hε := (B j).scale_pos
  obtain ⟨⟨hx₁, hx₂⟩, -⟩ := (B j).chart_mem p hp₁
  rcases w with i | i
  · obtain ⟨-, ⟨-, hy⟩, -⟩ := petalSide_bounds (B j).abs_scale_le h
    obtain ⟨h₁, h₂⟩ := petalSide_near h (by linarith) fun hc =>
      ((B j).snd_outside p (by linarith)).imp (by intro; linarith) (by intro; linarith)
    have e := (B j).fst_eq_inl _ p h₁ (by linarith)
    have e' := congrArg Prod.snd ((B j).chart_inl (if s then i.rev else i) p.2)
    rw [← e, Prod.mk.eta] at e'
    cases s <;> refine Prod.ext e ?_ <;>
      simp only [exitLevel, if_true, Bool.false_eq_true, if_false] at h₂ e'
    · show p.2 = 1
      exact le_antisymm hp₂.2 (arctan_strictMono.le_iff_le.1
        (le_of_mul_le_mul_left (by linarith) hε))
    · show p.2 = -1
      exact le_antisymm (arctan_strictMono.le_iff_le.1
        (le_of_mul_le_mul_left (by linarith) hε)) hp₂.1
  · obtain ⟨q, hq, hq'⟩ := h
    obtain ⟨f1, f2⟩ : q.1 = ((B j).chart p).1 ∧ Y - q.2 = ((B j).chart p).2 := Prod.ext_iff.1 hq'
    obtain ⟨-, ⟨-, hy⟩, -⟩ := petalSide_bounds (B j).abs_scale_le hq
    obtain ⟨h₁, h₂⟩ := petalSide_near hq (by linarith) fun hc =>
      ((B j).snd_outside p (by linarith)).elim (fun h => .inr (by linarith))
        fun h => .inl (by linarith)
    have e := (B j).fst_eq_inr _ p (f1.symm.trans h₁) (by linarith)
    have e' := congrArg Prod.snd ((B j).chart_inr (if s then i.rev else i) p.2)
    rw [← e, Prod.mk.eta, ← f2] at e'
    cases s <;> refine Prod.ext e ?_ <;>
      simp only [exitLevel, if_true, Bool.false_eq_true, if_false] at h₂ e'
    · show p.2 = 1
      exact le_antisymm hp₂.2 (arctan_strictMono.le_iff_le.1
        (le_of_mul_le_mul_left (by linarith) hε))
    · show p.2 = -1
      exact le_antisymm (arctan_strictMono.le_iff_le.1
        (le_of_mul_le_mul_left (by linarith) hε)) hp₂.1

lemma disjoint_sidePiece (hY : 4 ≤ Y) {s s' : Bool} {w w' : Fin (a j) ⊕ Fin (b j)}
    (h : (s, w) ≠ (s', w')) : Disjoint (sidePiece B j s w) (sidePiece B j s' w') := by
  have cross : ∀ s s' i k, Disjoint (petalSide a j (B j).scale s i)
      (mirror Y '' petalSide b j (B j).scale s' k) := fun s s' i k =>
    Set.disjoint_left.2 fun p hp hp' => by
      obtain ⟨q, hq, rfl⟩ := hp'
      have h1 := (petalSide_bounds (B j).abs_scale_le hp).2.1.2
      have h2 := (petalSide_bounds (B j).abs_scale_le hq).2.1.2
      simp only [mirror] at h1
      linarith
  rcases w with i | i <;> rcases w' with k | k
  · exact disjoint_petalSide (B j).scale_pos (B j).scale_le (by simpa using h)
  · exact cross s s' i k
  · exact (cross s' s k i).symm
  · exact (disjoint_image_iff (injective_mirror Y)).2
      (disjoint_petalSide (B j).scale_pos (B j).scale_le (by simpa using h))

/-- Where the boxes lie. -/
lemma chart_bounds {p : ℝ × ℝ} (hp : |p.1| ≤ 1) :
    |((B j).chart p).1 - petalCentre j| < 3 / 2 ∧
      ((B j).chart p).2 ∈ Ioo (-(4 / 5)) (Y + 4 / 5) := by
  obtain ⟨⟨h₁, h₂⟩, h₃, h₄⟩ := (B j).chart_mem p hp
  refine ⟨abs_lt.2 ⟨by linarith, by linarith⟩, by linarith, by linarith⟩

/-- The ends of bundles are all the ends on the cuts. -/
lemma bijective_petalEnd (a b : Fin g → ℕ) :
    Bijective fun z : Σ j, Bool × (Fin (a j) ⊕ Fin (b j)) => petalEnd a b z.1 z.2.1 z.2.2 := by
  refine ⟨?_, ?_⟩
  · rintro ⟨j, s, i | i⟩ ⟨j', s', i' | i'⟩ h <;>
      simp only [petalEnd, Sum.map_inl, Sum.map_inr, inl.injEq, inr.injEq, reduceCtorEq] at h
    all_goals
      obtain ⟨rfl, h'⟩ := Sigma.mk.inj_iff.1 (PlanarMatching.petalPlace_injective _
        (a₁ := ⟨j, s, i⟩) (a₂ := ⟨j', s', i'⟩) h)
      obtain ⟨rfl, rfl⟩ := Prod.ext_iff.1 (eq_of_heq h')
      rfl
  · rintro (r | r) <;> obtain ⟨j, s, i, rfl⟩ := PlanarMatching.exists_petalPlace _ r
    exacts [⟨⟨j, s, inl i⟩, rfl⟩, ⟨⟨j, s, inr i⟩, rfl⟩]

/-- The pieces of a split tangle in a box, by the ends of the bundles that they join. -/
theorem exists_box_pieces (T : SplitTangle (B j).row) :
    ∃ (K : Bool → Fin (a j) ⊕ Fin (b j) → Set (ℝ × ℝ))
      (O : Fin T.lowerCircles ⊕ Fin T.upperCircles → Set (ℝ × ℝ)),
      T.lower ∪ T.upper = (⋃ s, ⋃ w, K s w) ∪ ⋃ i, O i ∧
      (∀ s w, IsCompact (K s w) ∧ IsConnected (K s w) ∧ boxEnd B j s w ∈ K s w ∧
        K s ((if s then (boxDiagram T).2 else (boxDiagram T).1).partner w) = K s w ∧
        ∀ p ∈ K s w, |p.1| ≤ 1 ∧ p.2 ∈ Icc (-1) 1) ∧
      (∀ i, IsCompact (O i) ∧ IsConnected (O i) ∧ ∀ p ∈ O i, |p.1| ≤ 1 ∧ p.2 ∈ Ioo (-1) 1) ∧
      (∀ s w s' w', (s', w') ≠ (s, w) →
        (s', w') ≠ (s, (if s then (boxDiagram T).2 else (boxDiagram T).1).partner w) →
        Disjoint (K s w) (K s' w')) ∧
      (∀ s w i, Disjoint (K s w) (O i)) ∧ Pairwise fun i k => Disjoint (O i) (O k) := by
  obtain ⟨Kl, Ol, hTl, hKl, hOl, hKKl, hKOl, hOOl⟩ := T.isPlanarTangle_lower.exists_pieces
  obtain ⟨Ku, Ou, hTu, hKu, hOu, hKKu, hKOu, hOOu⟩ := T.isPlanarTangle_upper.exists_pieces
  have hsubU : ∀ r, Ku r ⊆ T.upper := fun r => by
    rw [hTu]; exact subset_union_of_subset_left (subset_iUnion Ku r) _
  have hsubL : ∀ r, Kl r ⊆ T.lower := fun r => by
    rw [hTl]; exact subset_union_of_subset_left (subset_iUnion Kl r) _
  have habs : ∀ p ∈ T.lower ∪ T.upper, |p.1| ≤ 1 := fun p hp =>
    (T.abs_fst_le p hp).trans (by norm_num)
  have hposU : ∀ r, ∀ p ∈ Ku r, 0 < p.2 ∧ p.2 ≤ 1 := fun r p hp => by
    obtain ⟨-, -, -, -, h⟩ := hKu r
    obtain ⟨⟨h0, h1⟩, h2⟩ := h p hp
    refine ⟨lt_of_le_of_ne h0 fun e => ?_, h1⟩
    rcases r with z | r
    · exact z.elim0
    rcases h2 (.inl e.symm) with e' | e' <;> rw [e'] at e
    · simp [stripEnd] at e
    · rw [PlanarMatching.partner_inr_eq] at e
      simp [stripEnd] at e
  have hposL : ∀ r, ∀ p ∈ Kl r, -1 ≤ p.2 ∧ p.2 < 0 := fun r p hp => by
    obtain ⟨-, -, -, -, h⟩ := hKl r
    obtain ⟨⟨h0, h1⟩, h2⟩ := h p hp
    refine ⟨h0, lt_of_le_of_ne h1 fun e => ?_⟩
    rcases r with r | z
    swap
    · exact z.elim0
    rcases h2 (.inr e) with e' | e' <;> rw [e'] at e
    · simp [stripEnd] at e
    · simp [stripEnd, PlanarMatching.reflect, PlanarMatching.partner_inr_eq] at e
  have hXu : ∀ w, rowMap T.upperMatching (leftPlace (a j) (b j) w) =
      leftPlace (a j) (b j) ((boxDiagram T).1.partner w) := fun w => by
    conv_lhs => rw [← leftBend.apply_symm_apply T.upperMatching]
    exact PlanarMatching.rowMap_leftBend _ w
  have hXl : ∀ w, rowMap T.lowerMatching (rightPlace (a j) (b j) w) =
      rightPlace (a j) (b j) ((boxDiagram T).2.partner w) := fun w => by
    conv_lhs => rw [← rightBend.apply_symm_apply T.lowerMatching]
    exact PlanarMatching.rowMap_rightBend _ w
  let K : Bool → Fin (a j) ⊕ Fin (b j) → Set (ℝ × ℝ) := fun s w =>
    if s then Kl (inl (rightPlace (a j) (b j) w)) else Ku (inr (leftPlace (a j) (b j) w))
  have hcross : ∀ w w', Disjoint (K true w) (K false w') := fun w w' =>
    Set.disjoint_left.2 fun p hp hp' => by
      linarith [(hposL _ p hp).2, (hposU _ p hp').1]
  refine ⟨K, Sum.elim Ol Ou, ?_, fun s w => ?_, fun i => ?_, fun s w s' w' h₁ h₂ => ?_,
    fun s w i => ?_,
    fun i k h => ?_⟩
  · rw [iUnion_sumElim, hTl, hTu]
    have eu : (⋃ w, K false w) = ⋃ r, Ku r := subset_antisymm
      (iUnion_subset fun w => subset_iUnion Ku _) (iUnion_subset fun r => by
        rcases r with z | r
        · exact z.elim0
        obtain ⟨w, rfl⟩ := (leftPlace (a j) (b j)).surjective r
        exact subset_iUnion (K false) w)
    have el : (⋃ w, K true w) = ⋃ r, Kl r := subset_antisymm
      (iUnion_subset fun w => subset_iUnion Kl _) (iUnion_subset fun r => by
        rcases r with r | z
        swap
        · exact z.elim0
        obtain ⟨w, rfl⟩ := (rightPlace (a j) (b j)).surjective r
        exact subset_iUnion (K true) w)
    have ek : (⋃ s, ⋃ w, K s w) = (⋃ w, K true w) ∪ ⋃ w, K false w := by
      ext q
      simp [Bool.exists_bool, or_comm]
    rw [ek, eu, el]
    ac_rfl
  · cases s
    · obtain ⟨hk, hk', he, hp, -⟩ := hKu (inr (leftPlace (a j) (b j) w))
      refine ⟨hk, hk', mem_of_eq_of_mem (by simp [stripEnd, boxEnd, PetalBox.row_leftPlace]) he, ?_,
        fun p hp => ⟨habs p (.inr (hsubU _ hp)), by linarith [(hposU _ p hp).1],
          (hposU _ p hp).2⟩⟩
      rw [PlanarMatching.partner_inr_eq, hXu] at hp
      exact hp
    · obtain ⟨hk, hk', he, hp, -⟩ := hKl (inl (rightPlace (a j) (b j) w))
      refine ⟨hk, hk', mem_of_eq_of_mem
        (by simp [stripEnd, boxEnd, rightPlace_eq_leftPlace_rev, PetalBox.row_leftPlace]) he, ?_,
        fun p hp => ⟨habs p (.inl (hsubL _ hp)), (hposL _ p hp).1,
          by linarith [(hposL _ p hp).2]⟩⟩
      simp only [PlanarMatching.reflect, Sum.swap_inl, Sum.swap_inr,
        PlanarMatching.partner_inr_eq, hXl] at hp
      exact hp
  · rcases i with i | i
    · refine ⟨(hOl i).1, (hOl i).2.1, fun p hp => ⟨habs p (.inl ?_), ?_⟩⟩
      · rw [hTl]; exact .inr (mem_iUnion.2 ⟨i, hp⟩)
      · exact Ioo_subset_Ioo_right zero_le_one ((hOl i).2.2 p hp)
    · refine ⟨(hOu i).1, (hOu i).2.1, fun p hp => ⟨habs p (.inr ?_), ?_⟩⟩
      · rw [hTu]; exact .inr (mem_iUnion.2 ⟨i, hp⟩)
      · exact Ioo_subset_Ioo_left (by norm_num) ((hOu i).2.2 p hp)
  · cases s <;> cases s'
    · refine hKKu _ _ (fun e => h₁ ?_) (fun e => h₂ ?_)
      · rw [(leftPlace _ _).injective (inr_injective e)]
      · rw [PlanarMatching.partner_inr_eq, hXu] at e
        rw [(leftPlace _ _).injective (inr_injective e)]; rfl
    · exact (hcross w' w).symm
    · exact hcross w w'
    · refine hKKl _ _ (fun e => h₁ ?_) (fun e => h₂ ?_)
      · rw [(rightPlace _ _).injective (inl_injective e)]
      · simp only [PlanarMatching.reflect, Sum.swap_inl, Sum.swap_inr,
          PlanarMatching.partner_inr_eq, hXl] at e
        rw [(rightPlace _ _).injective (inl_injective e)]; rfl
  · cases s <;> rcases i with i | i
    exacts [Set.disjoint_left.2 fun p hp hp' => by
        linarith [(hposU _ p hp).1, ((hOl i).2.2 p hp').2],
      hKOu _ i, hKOl _ i, Set.disjoint_left.2 fun p hp hp' => by
        linarith [(hposL _ p hp).2, ((hOu i).2.2 p hp').1]]
  · rcases i with i | i <;> rcases k with k | k
    exacts [hOOl fun e => h (congrArg inl e), Set.disjoint_left.2 fun p hp hp' => by
        linarith [((hOl i).2.2 p hp).2, ((hOu k).2.2 p hp').1],
      Set.disjoint_left.2 fun p hp hp' => by
        linarith [((hOl k).2.2 p hp').2, ((hOu i).2.2 p hp).1], hOOu fun e => h (congrArg inr e)]

/-- Split tangles in the boxes make with stubs and arcs a tangle between the cuts, pairing the
bundles by their upper and lower matchings. -/
theorem isPlanarTangle_petalMiddle (hY : 4 ≤ Y) (T : ∀ j, SplitTangle (B j).row) :
    IsPlanarTangle (petalRow a) (petalRow b) (-(4 / 5)) (Y + 4 / 5)
      (petalMiddle B fun j => (T j).lower ∪ (T j).upper)
      (petalMatching fun j => boxDiagram (T j)) (∑ j, (T j).circles) := by
  choose K O hT hK hO hKK hKO hOO using fun j => exists_box_pieces (T j)
  let par : ∀ j, Bool → Fin (a j) ⊕ Fin (b j) → Fin (a j) ⊕ Fin (b j) := fun j s w =>
    (if s then (boxDiagram (T j)).2 else (boxDiagram (T j)).1).partner w
  have par_par : ∀ j s w, par j s (par j s w) = w := fun j s w =>
    PlanarMatching.partner_partner _ _
  let P : (Σ j, Bool × (Fin (a j) ⊕ Fin (b j))) → Set (ℝ × ℝ) := fun z =>
    sidePiece B z.1 z.2.1 z.2.2 ∪ sidePiece B z.1 z.2.1 (par z.1 z.2.1 z.2.2) ∪
      (B z.1).chart '' K z.1 z.2.1 z.2.2
  let e := Equiv.ofBijective _ (bijective_petalEnd a b)
  have hpart : ∀ j s w, (petalMatching fun j => boxDiagram (T j)).partner (e ⟨j, s, w⟩) =
      e ⟨j, s, par j s w⟩ := fun j s w =>
    PlanarMatching.petalMatching_partner (fun j => boxDiagram (T j)) j s w
  have hKp : ∀ j s w, K j s (par j s w) = K j s w := fun j s w => (hK j s w).2.2.2.1
  have hnear : ∀ z, ∀ q ∈ P z, |q.1 - petalCentre z.1| < 3 / 2 := by
    rintro ⟨j, s, w⟩ q ((hq | hq) | ⟨p, hp, rfl⟩)
    exacts [(sidePiece_bounds hY hq).1, (sidePiece_bounds hY hq).1,
      (chart_bounds ((hK j s w).2.2.2.2 p hp).1).1]
  let eO : (Σ j, Fin (T j).lowerCircles ⊕ Fin (T j).upperCircles) ≃ Fin (∑ j, (T j).circles) :=
    (Equiv.sigmaCongrRight fun j => finSumFinEquiv).trans finSigmaFinEquiv
  let C : (Σ j, Fin (T j).lowerCircles ⊕ Fin (T j).upperCircles) → Set (ℝ × ℝ) :=
    fun z => (B z.1).chart '' O z.1 z.2
  refine ⟨⟨fun z => P (e.symm z), fun i => C (eO.symm i), ?_, fun z => ?_, fun i => ?_,
    fun z w h₁ h₂ => ?_, fun z i => ?_, fun i i' h => ?_⟩⟩
  · rw [e.symm.surjective.iUnion_comp P, eO.symm.surjective.iUnion_comp C]
    refine subset_antisymm (fun q hq => ?_) (fun q hq => ?_)
    · obtain ⟨j, hq | ⟨p, hp, rfl⟩⟩ := mem_iUnion.1 hq
      · obtain ⟨s, w, hq⟩ := by simpa only [mem_iUnion] using hq
        exact .inl (mem_iUnion.2 ⟨⟨j, s, w⟩, .inl (.inl hq)⟩)
      · simp only [hT j, Set.mem_union, mem_iUnion] at hp
        rcases hp with ⟨s, w, hp⟩ | ⟨i, hp⟩
        exacts [.inl (mem_iUnion.2 ⟨⟨j, s, w⟩, .inr ⟨p, hp, rfl⟩⟩),
          .inr (mem_iUnion.2 ⟨⟨j, i⟩, p, hp, rfl⟩)]
    · rcases hq with hq | hq
      · obtain ⟨⟨j, s, w⟩, (hq | hq) | ⟨p, hp, rfl⟩⟩ := mem_iUnion.1 hq
        exacts [mem_iUnion.2 ⟨j, .inl (mem_iUnion₂.2 ⟨s, _, hq⟩)⟩,
          mem_iUnion.2 ⟨j, .inl (mem_iUnion₂.2 ⟨s, _, hq⟩)⟩,
          mem_iUnion.2 ⟨j, .inr ⟨p, (hT j).ge (.inl (mem_iUnion₂.2 ⟨s, w, hp⟩)), rfl⟩⟩]
      · obtain ⟨⟨j, i⟩, p, hp, rfl⟩ := mem_iUnion.1 hq
        exact mem_iUnion.2 ⟨j, .inr ⟨p, (hT j).ge (.inr (mem_iUnion.2 ⟨i, hp⟩)), rfl⟩⟩
  · obtain ⟨⟨j, s, w⟩, rfl⟩ := e.surjective z
    simp only [hpart, e.symm_apply_apply]
    obtain ⟨hk, hk', hend, -, hbox⟩ := hK j s w
    obtain ⟨s₁, s₁', c₁, e₁⟩ := sidePiece_spec (B := B) s w
    obtain ⟨s₂, s₂', c₂, -⟩ := sidePiece_spec (B := B) s (par j s w)
    have hc := (B j).contDiff.continuous
    refine ⟨(s₁.union s₂).union (hk.image hc), ?_, .inl (.inl e₁), ?_, fun q hq => ?_⟩
    · have hu := IsConnected.union ⟨_, c₂, .inr (mem_image_of_mem _
        (hKp j s w ▸ (hK j s (par j s w)).2.2.1))⟩ s₂'
        (IsConnected.union ⟨_, c₁, mem_image_of_mem _ hend⟩ s₁' (hk'.image _ hc.continuousOn))
      convert hu using 1
      simp only [P]
      ac_rfl
    · simp only [P, hKp, par_par]
      ac_rfl
    · rcases hq with (hq | hq) | ⟨p, hp, rfl⟩
      exacts [⟨(sidePiece_bounds hY hq).2.1, fun h => .inl ((sidePiece_bounds hY hq).2.2 h)⟩,
        ⟨(sidePiece_bounds hY hq).2.1, fun h => .inr ((sidePiece_bounds hY hq).2.2 h)⟩,
        ⟨Ioo_subset_Icc_self (chart_bounds (hbox p hp).1).2,
          fun h => (h.elim (chart_bounds (hbox p hp).1).2.1.ne'
            (chart_bounds (hbox p hp).1).2.2.ne).elim⟩]
  · obtain ⟨⟨j, z⟩, rfl⟩ := eO.surjective i
    simp only [eO.symm_apply_apply]
    have hc := (B j).contDiff.continuous
    refine ⟨(hO j z).1.image hc, (hO j z).2.1.image _ hc.continuousOn, ?_⟩
    rintro _ ⟨p, hp, rfl⟩
    exact (chart_bounds ((hO j z).2.2 p hp).1).2
  · obtain ⟨⟨j, s, u⟩, rfl⟩ := e.surjective z
    obtain ⟨⟨j', s', v⟩, rfl⟩ := e.surjective w
    simp only [e.symm_apply_apply]
    by_cases hj : j = j'
    swap
    · exact Set.disjoint_left.2 fun q hq hq' =>
        hj (eq_of_abs_sub_petalCentre_lt (hnear ⟨j, s, u⟩ q hq) (hnear ⟨j', s', v⟩ q hq'))
    subst hj
    have hv : (s', v) ≠ (s, u) := fun h => h₁ (by cases h; rfl)
    have hv' : (s', v) ≠ (s, par j s u) := fun h => h₂ (by rw [hpart]; cases h; rfl)
    have hw : (s', par j s' v) ≠ (s, u) := fun h => by cases h; exact hv' (by rw [par_par])
    have hw' : (s', par j s' v) ≠ (s, par j s u) := fun h => by
      obtain ⟨rfl, h⟩ := Prod.ext_iff.1 h
      exact hv (by rw [← par_par j _ v, show par j _ v = _ from h, par_par])
    -- a piece outside a box meets one inside only at the end of its own strand
    have hSK : ∀ s x s' y, (s', y) ≠ (s, x) → (s', y) ≠ (s, par j s x) →
        Disjoint (sidePiece B j s x) ((B j).chart '' K j s' y) := fun s x s' y h h' =>
      Set.disjoint_left.2 fun q hq ⟨p, hp, e'⟩ => by
        subst e'
        obtain ⟨hp₁, hp₂⟩ := (hK j s' y).2.2.2.2 p hp
        exact (hKK j s x s' y h h').le_bot
          ⟨eq_boxEnd_of_chart_mem hY hp₁ hp₂ hq ▸ (hK j s x).2.2.1, hp⟩
    simp only [P, disjoint_union_left, disjoint_union_right]
    exact ⟨⟨⟨⟨disjoint_sidePiece hY hv.symm, disjoint_sidePiece hY hv'.symm⟩,
        (hSK s' v s u hv.symm fun h => hw h.symm).symm⟩,
      ⟨disjoint_sidePiece hY hw.symm, disjoint_sidePiece hY hw'.symm⟩,
        (hSK s' (par j s' v) s u hw.symm fun h => hv (by rw [h, par_par])).symm⟩,
      ⟨hSK s u s' v hv hv', hSK s (par j s u) s' v hv' (by rw [par_par]; exact hv)⟩,
      (disjoint_image_iff (B j).injective).2 (hKK j s u s' v hv hv')⟩
  · obtain ⟨⟨j, s, w⟩, rfl⟩ := e.surjective z
    obtain ⟨⟨j', o⟩, rfl⟩ := eO.surjective i
    simp only [e.symm_apply_apply, eO.symm_apply_apply]
    refine Set.disjoint_left.2 fun q hq ⟨p, hp, e'⟩ => ?_
    obtain ⟨hp₁, hp₂⟩ := (hO j' o).2.2 p hp
    subst e'
    obtain rfl : j = j' :=
      eq_of_abs_sub_petalCentre_lt (hnear ⟨j, s, w⟩ _ hq) (chart_bounds (B := B) hp₁).1
    have hend : ∀ x, (B j).chart p ∉ sidePiece B j s x := fun x hx =>
      (hKO j s x o).le_bot ⟨(eq_boxEnd_of_chart_mem hY hp₁ (Ioo_subset_Icc_self hp₂) hx).symm ▸
        (hK j s x).2.2.1, hp⟩
    rcases hq with (hq | hq) | ⟨p', hp', e'⟩
    exacts [hend _ hq, hend _ hq, (hKO j s w o).le_bot ⟨(B j).injective e' ▸ hp', hp⟩]
  · obtain ⟨⟨j, o⟩, rfl⟩ := eO.surjective i
    obtain ⟨⟨j', o'⟩, rfl⟩ := eO.surjective i'
    show Disjoint (C (eO.symm (eO ⟨j, o⟩))) (C (eO.symm (eO ⟨j', o'⟩)))
    rw [eO.symm_apply_apply, eO.symm_apply_apply]
    by_cases hj : j = j'
    swap
    · refine Set.disjoint_left.2 fun q ⟨p, hp, e₁⟩ ⟨p', hp', e₂⟩ => hj ?_
      exact eq_of_abs_sub_petalCentre_lt (e₁ ▸ (chart_bounds (B := B) ((hO j o).2.2 p hp).1).1)
        (e₂ ▸ (chart_bounds (B := B) ((hO j' o').2.2 p' hp').1).1)
    subst hj
    exact (disjoint_image_iff (B j).injective).2 (hOO j fun e' => h (by cases e'; rfl))

end Canon.BHMVPlanar

end
