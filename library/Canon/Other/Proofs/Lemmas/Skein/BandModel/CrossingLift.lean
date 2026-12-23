import Canon.Other.Proofs.Lemmas.Skein.BandModel.CrossingCube

/-!
# Lifting two crossing chords to the model crossing

Two neighbouring chords that cross are lifted so that in a cube over the square at their meeting
point they are the model crossing and no other chord or strand is there. Outside that cube
the two chords are at the level of the lower one.
-/

noncomputable section

open Set Real Canon.ChordCalculus
open scoped ContDiff Manifold

namespace Canon.Skein.BandModel

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {F : Type*} [TopologicalSpace F] [ChartedSpace H F] [IsManifold I ∞ F]

namespace BandData

variable (G : BandData F) (l : List (Port (Fin G.numEdges) × Port (Fin G.numEdges)))
  (a c b d : Port (Fin G.numEdges)) (B : CrossingBox) (μ : ℝ)

/-- The heights that raise the first of two crossing chords over their meeting point, both being
otherwise at the level of the second. -/
def raisedHeight (p : Port (Fin G.numEdges)) (x : Plane) : ℝ :=
  G.flatHeight l [a, c, b, d] ((G.rankLayout l).level b) B.flat p x +
    if p ∈ [a, c] then μ * bend (‖x - B.centre‖ ^ 2 / B.size ^ 2) else 0

/-- The point of the thickening over a point of the square of a port at a height of its chord. -/
def liftPoint (η : Port (Fin G.numEdges) → Plane → ℝ) (p : Port (Fin G.numEdges)) (x : Plane) :
    F × openUnitInterval :=
  (G.disc (G.sideSquare (side p)) x, heightPoint (η p x))

/-- The curve of the chord at a port in the turning layout. -/
def chordTrace (p : Port (Fin G.numEdges)) : Set Plane :=
  G.chordCurve (G.turnLayout l) p (mate l p) '' Icc 0 1

/-- The points of the strands in the turning layout. -/
def strandTraces (I : ModelWithCorners ℝ E H) : Set (F × openUnitInterval) :=
  Bundle.TotalSpace.proj '' (⋃ p ∈ ends l, G.strandPoint I (G.turnLayout l) l p.1 '' Icc 0 1)

/-- The cube over the square of a crossing at the level of the second chord. -/
def crossingCube : EuclideanSpace ℝ (Fin 3) → F × openUnitInterval :=
  patchCube (fun q => G.disc (G.sideSquare (side a)) (B.chart q))
    (1 / 2 + (G.rankLayout l).level b) B.size μ

/-- The crossing of the chords from `a` to `c` and from `b` to `d` is isolated by a square and a
depth. -/
structure IsCrossingLift : Prop where
  valid : B.IsValid (G.foot (G.turnLayout l) a) (G.foot (G.turnLayout l) c)
    (G.foot (G.turnLayout l) b) (G.foot (G.turnLayout l) d)
  nodup : [a, c, b, d].Nodup
  mem : ∀ w ∈ [a, c, b, d], w ∈ ends l
  square_eq : ∀ w ∈ [a, c, b, d], G.sideSquare (side w) = G.sideSquare (side a)
  mates : mate l a = c ∧ mate l c = a ∧ mate l b = d ∧ mate l d = b
  depth_pos : 0 < μ
  depth_le : 4 * μ ≤ (G.rankLayout l).level b
  below : (G.rankLayout l).level b + 4 * μ ≤ (G.rankLayout l).level a
  levels : (G.rankLayout l).level c = (G.rankLayout l).level a ∧
    (G.rankLayout l).level d = (G.rankLayout l).level b
  level_mem : ∀ p ∈ ends l, 0 < (G.rankLayout l).level p ∧ (G.rankLayout l).level p ≤ 1 / 4
  gap : ∀ p ∈ ends l, p ∉ [a, c, b, d] → (G.rankLayout l).level a < (G.rankLayout l).level p ∨
    (G.rankLayout l).level p + 4 * μ ≤ (G.rankLayout l).level b

end BandData

open BandData

variable {o : ManifoldOrientation I F} {G : BandData F}
  {l : List (Port (Fin G.numEdges) × Port (Fin G.numEdges))}
  {a c b d : Port (Fin G.numEdges)} {B : CrossingBox} {μ : ℝ}

omit [FiniteDimensional ℝ E] [IsManifold I ∞ F] [TopologicalSpace F] in
/-- The raised height on the four ports at a point of the square. -/
lemma BandData.raisedHeight_square {p : Port (Fin G.numEdges)} (hp : p ∈ [a, c, b, d]) {x : Plane}
    (hx : flatShare B.flat x = 1) :
    G.raisedHeight l a c b d B μ p x = 1 / 2 + (G.rankLayout l).level b +
      μ * if p ∈ [a, c] then bend (‖x - B.centre‖ ^ 2 / B.size ^ 2) else 0 := by
  simp only [raisedHeight, flatHeight, if_pos hp, hx, one_mul, mul_ite, mul_zero]

namespace BandData.IsCrossingLift

variable (hS : G.IsCrossingLift l a c b d B μ)
include hS

omit [FiniteDimensional ℝ E] [IsManifold I ∞ F] [TopologicalSpace F] in
/-- The first two ports are not among the last two. -/
lemma not_mem_first {p : Port (Fin G.numEdges)} (hp : p = b ∨ p = d) : p ∉ [a, c] := by
  have := hS.nodup
  simp [List.nodup_cons] at this ⊢
  rcases hp with rfl | rfl <;> tauto

omit [FiniteDimensional ℝ E] [IsManifold I ∞ F] [TopologicalSpace F] in
/-- Away from the meeting point nothing is raised. -/
lemma norm_sub_lt_of_bend_ne_zero {x : Plane}
    (h : bend (‖x - B.centre‖ ^ 2 / B.size ^ 2) ≠ 0) : ‖x - B.centre‖ < B.size / 2 := by
  have hδ := hS.valid.size_pos
  by_contra hle
  refine h (bend_eq_zero ?_)
  rw [le_div_iff₀ (by positivity)]
  nlinarith [pow_le_pow_left₀ (by positivity) (not_lt.1 hle) 2]

omit [FiniteDimensional ℝ E] [IsManifold I ∞ F] [TopologicalSpace F] in
/-- The squared distance from the meeting point along the first axis, in units of the square. -/
lemma bend_arg_axis (t : ℝ) :
    ‖B.chart !₂[t, 0] - B.centre‖ ^ 2 / B.size ^ 2 = (t / B.size) ^ 2 := by
  simp only [CrossingBox.chart]
  rw [div_pow]
  congr 1
  simp [norm_smul, hS.valid.norm_dir]

omit [FiniteDimensional ℝ E] [IsManifold I ∞ F] [TopologicalSpace F] in
/-- Raised heights lie in the thickening. -/
lemma raisedHeight_mem {p : Port (Fin G.numEdges)} (hp : p ∈ ends l) (x : Plane) :
    G.raisedHeight l a c b d B μ p x ∈ Ioo (0 : ℝ) 1 := by
  obtain ⟨s₀, s₁⟩ := flatShare_mem B.flat x
  obtain ⟨z₀, z₁⟩ := hS.level_mem b (hS.mem b (by simp))
  obtain ⟨l₀, l₁⟩ := hS.level_mem p hp
  have := bend_le (‖x - B.centre‖ ^ 2 / B.size ^ 2)
  have := bend_nonneg (‖x - B.centre‖ ^ 2 / B.size ^ 2)
  have := hS.depth_pos
  have := hS.depth_le
  simp only [raisedHeight, flatHeight]
  split_ifs <;> constructor <;> nlinarith

omit [FiniteDimensional ℝ E] [IsManifold I ∞ F] [TopologicalSpace F] in
/-- In the circle and outside it the raised chords are at the base. -/
lemma raisedHeight_out {p : Port (Fin G.numEdges)} {x : Plane} (hx : 3 / 4 ≤ ‖x‖) :
    G.raisedHeight l a c b d B μ p x = 1 / 2 := by
  have hB := hS.valid
  have hz := flatShare_of_le hB.flat_nonneg hB.flat_lt hx
  have hb : bend (‖x - B.centre‖ ^ 2 / B.size ^ 2) = 0 := by
    by_contra hne
    have := hB.flatShare_of_dist (x := x)
      (by linarith [hS.norm_sub_lt_of_bend_ne_zero hne, hB.size_pos])
    rw [hz] at this
    exact zero_ne_one this
  simp [raisedHeight, flatHeight, hz, hb]

section Graph

variable (hG : IsBandGraph o G) (hl : IsState G.sideDisc l)
include hG hl

/-- Inside the circle the first chord is on the first axis, the second on the second. -/
lemma mem_axis {p : Port (Fin G.numEdges)} (hp : p ∈ [a, c, b, d]) {τ : ℝ}
    (hτ : ‖G.chordCurve (G.turnLayout l) p (mate l p) τ‖ < 3 / 4) :
    (p ∈ [a, c] → ∃ t, G.chordCurve (G.turnLayout l) p (mate l p) τ = B.chart !₂[t, 0]) ∧
      (p ∉ [a, c] → ∃ t, G.chordCurve (G.turnLayout l) p (mate l p) τ = B.chart !₂[0, t]) := by
  have hB := hS.valid
  have hΛ := hG.isAdmissible_turnLayout hl
  obtain ⟨ma, mc, mb, md⟩ := hS.mates
  obtain ⟨s, -, e⟩ := mem_segment_of_norm_lt hG hl hΛ (hS.mem p hp) hτ
  have key : ∀ {P P' : Plane}, P + s • (P' - P) = P' + (1 - s) • (P - P') := fun {P P'} => by
    module
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl
  · rw [ma, hB.segment_eq] at e
    exact ⟨fun _ => ⟨_, by rw [ma, e]⟩, fun h => absurd (by simp) h⟩
  · rw [mc, key, hB.segment_eq] at e
    exact ⟨fun _ => ⟨_, by rw [mc, e]⟩, fun h => absurd (by simp) h⟩
  · rw [mb, hB.segment_eq'] at e
    exact ⟨fun h => absurd h (hS.not_mem_first (.inl rfl)), fun _ => ⟨_, by rw [mb, e]⟩⟩
  · rw [md, key, hB.segment_eq'] at e
    exact ⟨fun h => absurd h (hS.not_mem_first (.inr rfl)), fun _ => ⟨_, by rw [md, e]⟩⟩

/-- The raised heights keep the order of crossing chords. -/
lemma raisedHeight_order : ∀ p ∈ ends l, ∀ q ∈ ends l, [p, mate l p, q, mate l q].Nodup →
    G.sideSquare (side p) = G.sideSquare (side q) →
    ∀ σ ∈ Ico (0 : ℝ) 1, ∀ τ ∈ Ico (0 : ℝ) 1,
    G.chordCurve (G.turnLayout l) p (mate l p) σ = G.chordCurve (G.turnLayout l) q (mate l q) τ →
    ‖G.chordCurve (G.turnLayout l) p (mate l p) σ‖ < 3 / 4 →
    G.chordHeight (G.turnLayout l) p (G.chordCurve (G.turnLayout l) p (mate l p) σ) <
      G.chordHeight (G.turnLayout l) q (G.chordCurve (G.turnLayout l) p (mate l p) σ) →
    G.raisedHeight l a c b d B μ p (G.chordCurve (G.turnLayout l) p (mate l p) σ) <
      G.raisedHeight l a c b d B μ q (G.chordCurve (G.turnLayout l) p (mate l p) σ) := by
  have hB := hS.valid
  have hδ := hB.size_pos
  have hμ := hS.depth_pos
  have hμb := hS.depth_le
  have hμa := hS.below
  have hz4 := (hS.level_mem b (hS.mem b (by simp))).2
  have hΛ := hG.isAdmissible_turnLayout hl
  obtain ⟨hlc, hld⟩ := hS.levels
  set Λ := G.turnLayout l
  set lev := (G.rankLayout l).level with hlev_def
  set z := lev b with hz
  set O := B.centre with hO
  set δ := B.size with hδ_def
  intro p hp q hq _ _ σ _ τ _ e hlt hlev'
  set x := G.chordCurve Λ p (mate l p) σ with hx'
  have hpq : lev p < lev q := by
    have h : (1 / 2 : ℝ) + levelShare x * lev p < 1 / 2 + levelShare x * lev q := hlev'
    exact lt_of_mul_lt_mul_left (lt_of_add_lt_add_left h) (levelShare_pos hlt).le
  have hfs := flatShare_pos hB.flat_nonneg hB.flat_lt hlt
  have hb0 := bend_nonneg (‖x - O‖ ^ 2 / δ ^ 2)
  have hb1 := bend_le (‖x - O‖ ^ 2 / δ ^ 2)
  have hclass : ∀ r ∈ ends l, (r ∈ [a, c] ∧ lev r = lev a) ∨
      (r ∈ [a, c, b, d] ∧ r ∉ [a, c] ∧ lev r = z) ∨ r ∉ [a, c, b, d] := fun r hr => by
    by_cases hX : r ∈ [a, c, b, d]
    · by_cases h₁ : r ∈ [a, c]
      · refine .inl ⟨h₁, ?_⟩
        simp only [List.mem_cons, List.not_mem_nil, or_false] at h₁
        rcases h₁ with rfl | rfl
        exacts [rfl, hlc]
      · refine .inr (.inl ⟨hX, h₁, ?_⟩)
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hX h₁
        rcases hX with rfl | rfl | rfl | rfl
        exacts [absurd (.inl rfl) h₁, absurd (.inr rfl) h₁, rfl, hld]
    · exact .inr (.inr hX)
  have hsub : ∀ r, r ∈ [a, c] → r ∈ [a, c, b, d] := fun r hr => by
    simp at hr ⊢; tauto
  simp only [raisedHeight, flatHeight, ← hO, ← hδ_def]
  rcases hclass p hp with ⟨hp₁, ep⟩ | ⟨hp₁, hp₂, ep⟩ | hp₁ <;>
    rcases hclass q hq with ⟨hq₁, eq'⟩ | ⟨hq₁, hq₂, eq'⟩ | hq₁
  · linarith
  · linarith
  · rw [if_pos (hsub p hp₁), if_pos hp₁, if_neg hq₁, if_neg fun h => hq₁ (hsub q h), add_zero]
    by_cases hb : bend (‖x - O‖ ^ 2 / δ ^ 2) = 0
    · rw [hb]; nlinarith
    · rw [hB.flatShare_of_dist (by linarith [hS.norm_sub_lt_of_bend_ne_zero hb])]; nlinarith
  · rw [if_pos hp₁, if_neg hp₂, if_pos (hsub q hq₁), if_pos hq₁, add_zero]
    obtain ⟨t, ht⟩ := (hS.mem_axis hG hl hp₁ hlt).2 hp₂
    obtain ⟨t', ht'⟩ := (hS.mem_axis hG hl (hsub q hq₁) (τ := τ) (e ▸ hlt)).1 hq₁
    rw [← hx'] at ht
    rw [← e] at ht'
    have ht0 := congrArg (fun w : Plane => w 0) (hB.chart_injective (ht.symm.trans ht'))
    simp only [Matrix.cons_val_zero] at ht0
    rw [ht', ← ht0, hS.bend_arg_axis]
    have := bend_pos (show ((0 : ℝ) / δ) ^ 2 < 1 / 4 by norm_num)
    nlinarith
  · linarith
  · rw [if_pos hp₁, if_neg hp₂, if_neg hq₁, if_neg fun h => hq₁ (hsub q h)]
    nlinarith
  · rw [if_neg hp₁, if_neg fun h => hp₁ (hsub p h), if_pos (hsub q hq₁), if_pos hq₁]
    rcases hS.gap p hp hp₁ with h | h
    · linarith
    · nlinarith
  · rw [if_neg hp₁, if_neg fun h => hp₁ (hsub p h), if_pos hq₁, if_neg hq₂]
    nlinarith
  · rw [if_neg hp₁, if_neg fun h => hp₁ (hsub p h), if_neg hq₁, if_neg fun h => hq₁ (hsub q h)]
    nlinarith

omit [TopologicalSpace F] hG in
/-- Turning a chord round keeps the raised height. -/
lemma raisedHeight_mate {p : Port (Fin G.numEdges)} (hp : p ∈ ends l) :
    G.raisedHeight l a c b d B μ (mate l p) = G.raisedHeight l a c b d B μ p := by
  obtain ⟨ma, mc, mb, md⟩ := hS.mates
  have key : ∀ S : List (Port (Fin G.numEdges)), (∀ q ∈ S, mate l q ∈ S) →
      (mate l p ∈ S ↔ p ∈ S) := fun S hS' =>
    ⟨fun h => (hl.mate_spec hp).2.1 ▸ hS' _ h, hS' p⟩
  have h₁ := key [a, c, b, d] fun q hq => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq ⊢
    rcases hq with rfl | rfl | rfl | rfl <;> simp [ma, mc, mb, md]
  have h₂ := key [a, c] fun q hq => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq ⊢
    rcases hq with rfl | rfl <;> simp [ma, mc]
  have h₃ : (G.rankLayout l).level (mate l p) = (G.rankLayout l).level p := by
    obtain ⟨e, he, h | h⟩ := exists_chord hl.nodup hp <;>
      have h' := BandData.rankLayout_level_eq G hl he <;> rw [h] at h'
    · exact h'.symm
    · exact h'
  funext x
  simp only [raisedHeight, flatHeight, h₁, h₂, h₃]

/-- The two chords meet the whole of the doubled square. -/
lemma axis_mem_chordTrace {s : ℝ} (hs : |s| ≤ 2 * B.size) :
    B.chart !₂[s, 0] ∈ G.chordTrace l a ∧ B.chart !₂[0, s] ∈ G.chordTrace l b := by
  have hB := hS.valid
  have hΛ := hG.isAdmissible_turnLayout hl
  obtain ⟨ma, -, mb, -⟩ := hS.mates
  set Λ := G.turnLayout l
  set O := B.centre with hO
  set δ := B.size with hδ_def
  obtain ⟨s₀, s₁⟩ := abs_le.1 hs
  obtain ⟨-, h₁⟩ := hB.arm_start
  obtain ⟨-, h₂⟩ := hB.arm_finish
  obtain ⟨-, h₃⟩ := hB.arm_start'
  obtain ⟨-, h₄⟩ := hB.arm_finish'
  rw [← hδ_def, ← hO] at h₁ h₂ h₃ h₄
  have hδ : 0 < δ := hB.size_pos
  constructor
  · set α := ‖G.foot Λ a - O‖
    set α' := ‖G.foot Λ c - O‖
    have hr : (s + α) / (α + α') ∈ Icc (0 : ℝ) 1 :=
      ⟨div_nonneg (by linarith) (by linarith), (div_le_one (by linarith)).2 (by linarith)⟩
    have := segment_mem_chordCurve hl hΛ (hS.mem a (by simp)) hr
    rw [ma, hB.segment_eq, ← hO, div_mul_cancel₀ _ (by linarith : 0 < α + α').ne',
      show -α + (s + α) = s by ring] at this
    simpa [chordTrace, ma, Λ] using this
  · set β := ‖G.foot Λ b - O‖
    set β' := ‖G.foot Λ d - O‖
    have hr : (s + β) / (β + β') ∈ Icc (0 : ℝ) 1 :=
      ⟨div_nonneg (by linarith) (by linarith), (div_le_one (by linarith)).2 (by linarith)⟩
    have := segment_mem_chordCurve hl hΛ (hS.mem b (by simp)) hr
    rw [mb, hB.segment_eq', ← hO, div_mul_cancel₀ _ (by linarith : 0 < β + β').ne',
      show -β + (s + β) = s by ring] at this
    simpa [chordTrace, mb, Λ] using this

omit [TopologicalSpace F] hG hl in
/-- The heights in the cube of a crossing. -/
lemma crossingCube_height {q : EuclideanSpace ℝ (Fin 3)} (hq : q ∈ modelBox) :
    ((G.crossingCube l a b B μ q).2 : ℝ) = 1 / 2 + (G.rankLayout l).level b + μ * q 2 := by
  obtain ⟨q₀, q₁⟩ := abs_lt.1 (hq 2)
  have := hS.depth_pos
  have := hS.depth_le
  have := (hS.level_mem b (hS.mem b (by simp))).2
  exact val_heightPoint ⟨by nlinarith, by nlinarith⟩

/-- A raised chord meets the cube only on the model crossing. -/
lemma mem_crossingModel {p : Port (Fin G.numEdges)} (hp : p ∈ ends l) {τ : ℝ}
    (hτ : τ ∈ Icc (0 : ℝ) 1) {q : EuclideanSpace ℝ (Fin 3)} (hq : q ∈ modelBox)
    (e : G.crossingCube l a b B μ q = G.liftPoint (G.raisedHeight l a c b d B μ) p
      (G.chordCurve (G.turnLayout l) p (mate l p) τ)) :
    p ∈ [a, c, b, d] ∧ q ∈ crossingModel ∧ G.chordCurve (G.turnLayout l) p (mate l p) τ =
      B.chart !₂[B.size * q 0, B.size * q 1] := by
  have hB := hS.valid
  have hδ := hB.size_pos
  have hμ := hS.depth_pos
  have hμb := hS.depth_le
  have hμa := hS.below
  have hz4 := (hS.level_mem b (hS.mem b (by simp))).2
  have hΛ := hG.isAdmissible_turnLayout hl
  obtain ⟨hlc, hld⟩ := hS.levels
  set Λ := G.turnLayout l
  set lev := (G.rankLayout l).level with hlev_def
  set z := lev b with hz
  set O := B.centre with hO
  set δ := B.size with hδ_def
  set x := G.chordCurve Λ p (mate l p) τ with hx'
  set h := 1 / 2 + z with hh
  set v := G.sideSquare (side a) with hv
  have hq' : ∀ i, |(!₂[δ * q 0, δ * q 1] : Plane) i| < δ := fun i => by
    fin_cases i <;> simp [abs_mul, abs_of_pos hδ] <;> nlinarith [hq 0, hq 1]
  have hy := hB.chart_mem_vertexBox fun i => (hq' i).trans (by linarith)
  have hxbox : x ∈ vertexBox := vertexSquare_subset_vertexBox (mem_vertexSquare_of_norm_lt
    (hΛ.norm_chordCurve_lt hl hG hp ⟨by linarith [hτ.1], by linarith [hτ.2]⟩))
  have e₁ : G.disc v (B.chart !₂[δ * q 0, δ * q 1]) = G.disc (G.sideSquare (side p)) x :=
    congrArg Prod.fst e
  have hvp : v = G.sideSquare (side p) := by
    by_contra hne
    exact (hG.disc_disjoint hne).notMem_of_mem_left (mem_image_of_mem _ hy)
      (e₁ ▸ mem_image_of_mem _ hxbox)
  have hxy : B.chart !₂[δ * q 0, δ * q 1] = x :=
    (hG.disc_patch v).injOn hy hxbox (e₁.trans (by rw [hvp]))
  have hfl : flatShare B.flat x = 1 := hxy ▸ hB.flatShare_chart fun i =>
    (hq' i).le.trans (by linarith)
  have hlt : ‖x‖ < 3 / 4 := by
    have h0 : |δ * q 0| < δ := by simpa using hq' 0
    have h1 : |δ * q 1| < δ := by simpa using hq' 1
    have := hB.norm_chart_le !₂[δ * q 0, δ * q 1]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, hxy] at this
    linarith [hB.near, hB.flat_lt]
  have e₂ : h + μ * q 2 = G.raisedHeight l a c b d B μ p x := by
    rw [← hS.crossingCube_height hq, e]
    exact val_heightPoint (hS.raisedHeight_mem hp x)
  obtain ⟨q₀, q₁⟩ := abs_lt.1 (hq 2)
  simp only [raisedHeight, flatHeight, hfl, one_mul, ← hO, ← hδ_def] at e₂
  by_cases hX : p ∈ [a, c, b, d]
  · refine ⟨hX, ?_, hxy.symm⟩
    rw [if_pos hX] at e₂
    by_cases h₁ : p ∈ [a, c]
    · obtain ⟨t, ht⟩ := (hS.mem_axis hG hl hX hlt).1 h₁
      rw [← hx', ← hxy] at ht
      have hq0 := congrArg (fun w : Plane => w 0) (hB.chart_injective ht)
      have hq1 := congrArg (fun w : Plane => w 1) (hB.chart_injective ht)
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at hq0 hq1
      rw [if_pos h₁, ← hxy, ht, hS.bend_arg_axis, ← hq0, mul_div_cancel_left₀ _ hδ.ne'] at e₂
      exact .inl ⟨(mul_eq_zero.1 hq1).resolve_left hδ.ne',
        mul_left_cancel₀ hμ.ne' (by linarith)⟩
    · obtain ⟨t, ht⟩ := (hS.mem_axis hG hl hX hlt).2 h₁
      rw [← hx', ← hxy] at ht
      have hq0 := congrArg (fun w : Plane => w 0) (hB.chart_injective ht)
      simp only [Matrix.cons_val_zero] at hq0
      rw [if_neg h₁] at e₂
      exact .inr ⟨(mul_eq_zero.1 hq0).resolve_left hδ.ne',
        mul_left_cancel₀ hμ.ne' (by linarith)⟩
  · exfalso
    rw [if_neg hX, if_neg fun h' => hX (by simp at h' ⊢; tauto)] at e₂
    rcases hS.gap p hp hX with h' | h' <;> nlinarith

/-- The strands are below the cube. -/
lemma disjoint_strandTraces :
    Disjoint (G.strandTraces l I) (G.crossingCube l a b B μ '' modelBox) := by
  rw [Set.disjoint_left]
  rintro _ ⟨w, hw, rfl⟩ ⟨q, hq, e⟩
  simp only [mem_iUnion, mem_image] at hw
  obtain ⟨p, hp, τ, -, rfl⟩ := hw
  have e' := congrArg (fun y : F × openUnitInterval => (y.2 : ℝ)) e
  rw [hS.crossingCube_height hq] at e'
  have hb : ((G.strandPoint I (G.turnLayout l) l p.1 τ).proj.2 : ℝ) = 1 / 2 :=
    verticalPoint_snd _ ((hG.isAdmissible_turnLayout hl).base_mem p hp) _
  rw [hb] at e'
  have := abs_lt.1 (hq 2)
  nlinarith [hS.depth_pos, hS.depth_le]

omit [TopologicalSpace F] hG hl in
/-- A chord at the height of a point of the cube over that point is there. -/
lemma liftPoint_eq_crossingCube {p : Port (Fin G.numEdges)} (hp : p ∈ [a, c, b, d]) {s t w : ℝ}
    (e : G.raisedHeight l a c b d B μ p (B.chart !₂[B.size * s, B.size * t]) =
      1 / 2 + (G.rankLayout l).level b + μ * w) :
    G.liftPoint (G.raisedHeight l a c b d B μ) p (B.chart !₂[B.size * s, B.size * t]) =
      G.crossingCube l a b B μ !₂[s, t, w] := by
  simp only [liftPoint, crossingCube, patchCube, hS.square_eq p hp, e, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val]

omit [TopologicalSpace F] hG hl in
/-- Within the doubled square the chords are at their levels. -/
lemma flatShare_scaled {s t : ℝ} (hs : |s| ≤ 2) (ht : |t| ≤ 2) :
    flatShare B.flat (B.chart !₂[B.size * s, B.size * t]) = 1 :=
  hS.valid.flatShare_chart fun i => by
    have := hS.valid.size_pos
    fin_cases i <;> simp [abs_mul, abs_of_pos hS.valid.size_pos] <;> nlinarith

/-- The raised diagram is the model crossing in the cube. -/
lemma inter_crossingCube :
    ((⋃ p ∈ ends l, G.liftPoint (G.raisedHeight l a c b d B μ) p '' G.chordTrace l p) ∪
      G.strandTraces l I) ∩ G.crossingCube l a b B μ '' modelBox =
      G.crossingCube l a b B μ '' (crossingModel ∩ modelBox) := by
  have hδ := hS.valid.size_pos
  refine Subset.antisymm ?_ ?_
  · rintro y ⟨hy | hy, q, hq, rfl⟩
    · simp only [chordTrace, mem_iUnion, mem_image, exists_exists_and_eq_and] at hy
      obtain ⟨p, hp, τ, hτ, e⟩ := hy
      exact ⟨q, ⟨(hS.mem_crossingModel hG hl hp hτ hq e.symm).2.1, hq⟩, rfl⟩
    · exact absurd ⟨q, hq, rfl⟩ (Set.disjoint_left.1 (hS.disjoint_strandTraces hG hl) hy)
  · rintro _ ⟨q, ⟨hq', hq⟩, rfl⟩
    refine ⟨.inl ?_, q, hq, rfl⟩
    have hq₀ : |B.size * q 0| ≤ 2 * B.size := by
      rw [abs_mul, abs_of_pos hδ]; nlinarith [hq 0]
    have hq₁ : |B.size * q 1| ≤ 2 * B.size := by
      rw [abs_mul, abs_of_pos hδ]; nlinarith [hq 1]
    have e3 : (!₂[q 0, q 1, q 2] : EuclideanSpace ℝ (Fin 3)) = q := by
      ext i; fin_cases i <;> simp
    have hfl := hS.flatShare_scaled (s := q 0) (t := q 1) (by linarith [hq 0]) (by linarith [hq 1])
    rcases hq' with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩
    · refine mem_iUnion₂.2 ⟨a, hS.mem a (by simp), B.chart !₂[B.size * q 0, B.size * q 1], ?_, ?_⟩
      · rw [h₁, mul_zero]; exact (hS.axis_mem_chordTrace hG hl hq₀).1
      · rw [hS.liftPoint_eq_crossingCube (by simp) (w := q 2) ?_, e3]
        rw [BandData.raisedHeight_square (by simp) hfl, if_pos (by simp), h₁, mul_zero,
          hS.bend_arg_axis,
          mul_div_cancel_left₀ _ hδ.ne', h₂]
    · refine mem_iUnion₂.2 ⟨b, hS.mem b (by simp), B.chart !₂[B.size * q 0, B.size * q 1], ?_, ?_⟩
      · rw [h₁, mul_zero]; exact (hS.axis_mem_chordTrace hG hl hq₁).2
      · rw [hS.liftPoint_eq_crossingCube (by simp) (w := q 2) ?_, e3]
        rw [BandData.raisedHeight_square (by simp) hfl, if_neg (hS.not_mem_first (.inl rfl)), h₂]

/-- Outside the square the four chords are at the height of the second. -/
lemma liftPoint_of_notMem_square {p : Port (Fin G.numEdges)} (hp : p ∈ [a, c, b, d]) {τ : ℝ}
    (hx : G.chordCurve (G.turnLayout l) p (mate l p) τ ∉ B.square) :
    G.liftPoint (G.raisedHeight l a c b d B μ) p (G.chordCurve (G.turnLayout l) p (mate l p) τ) =
      (G.disc (G.sideSquare (side a)) (G.chordCurve (G.turnLayout l) p (mate l p) τ),
        heightPoint (G.flatHeight l [a, c, b, d] ((G.rankLayout l).level b) B.flat b
          (G.chordCurve (G.turnLayout l) p (mate l p) τ))) := by
  have hB := hS.valid
  set x := G.chordCurve (G.turnLayout l) p (mate l p) τ with hx'
  have hbz : p ∈ [a, c] → bend (‖x - B.centre‖ ^ 2 / B.size ^ 2) = 0 := fun h₁ => by
    by_contra hne
    have hd := hS.norm_sub_lt_of_bend_ne_zero hne
    have hlt : ‖x‖ < 3 / 4 := by
      linarith [norm_le_norm_add_norm_sub' x B.centre, hB.near, hB.flat_lt, hB.size_pos]
    obtain ⟨t, ht⟩ := (hS.mem_axis hG hl hp hlt).1 h₁
    rw [← hx'] at ht
    refine hx ⟨!₂[t, 0], fun i => ?_, ht.symm⟩
    have : |t| < B.size / 2 := by
      simpa [ht, CrossingBox.chart, norm_smul, hB.norm_dir] using hd
    have := hB.size_pos
    fin_cases i <;> simp <;> linarith
  simp only [liftPoint, hS.square_eq p hp, raisedHeight, flatHeight, if_pos hp,
    if_pos (show b ∈ [a, c, b, d] by simp)]
  split_ifs with h₁
  · rw [hbz h₁, mul_zero, add_zero]
  · rw [add_zero]
/-- Outside the cube the raised diagram is the other chords and the strands, and over the outside
of the square the two chords at the level of the second. -/
lemma sdiff_crossingCube {others : List (Port (Fin G.numEdges))}
    (hsplit : ∀ p, p ∈ ends l ↔ p ∈ others ∨ p ∈ [a, c, b, d])
    (hothers : ∀ p ∈ others, p ∉ [a, c, b, d]) :
    ((⋃ p ∈ ends l, G.liftPoint (G.raisedHeight l a c b d B μ) p '' G.chordTrace l p) ∪
      G.strandTraces l I) \ G.crossingCube l a b B μ '' modelBox =
    ((⋃ p ∈ others, G.liftPoint (G.raisedHeight l a c b d B μ) p '' G.chordTrace l p) ∪
      G.strandTraces l I) ∪
      (fun x => (G.disc (G.sideSquare (side a)) x, heightPoint
        (G.flatHeight l [a, c, b, d] ((G.rankLayout l).level b) B.flat b x))) ''
        ((G.chordTrace l a ∪ G.chordTrace l b) \ B.square) := by
  have hδ := hS.valid.size_pos
  obtain ⟨ma, mc, mb, md⟩ := hS.mates
  have key : ∀ p ∈ ends l, G.chordTrace l (mate l p) = G.chordTrace l p := fun p hp => by
    simp only [chordTrace]
    rw [show G.chordCurve (G.turnLayout l) (mate l p) (mate l (mate l p)) =
      G.chordCurve (G.turnLayout l) p (mate l p) ∘ fun τ => 1 - τ from
      funext fun τ => G.chordCurve_mate hl hp τ, image_comp, image_const_sub_Icc, sub_self,
      sub_zero]
  have hcv : G.chordTrace l c = G.chordTrace l a ∧ G.chordTrace l d = G.chordTrace l b :=
    ⟨ma ▸ key a (hS.mem a (by simp)), mb ▸ key b (hS.mem b (by simp))⟩
  ext y
  constructor
  · rintro ⟨hy | hy, hnot⟩
    · simp only [chordTrace, mem_iUnion, mem_image, exists_exists_and_eq_and] at hy
      obtain ⟨p, hp, τ, hτ, rfl⟩ := hy
      rcases (hsplit p).1 hp with h' | hX
      · exact .inl (.inl (mem_iUnion₂.2 ⟨p, h', mem_image_of_mem _ (mem_image_of_mem _ hτ)⟩))
      set x := G.chordCurve (G.turnLayout l) p (mate l p) τ with hx'
      have hxsq : x ∉ B.square := by
        rintro ⟨q, hq, e⟩
        have hq0 : |q 0 / B.size| < 1 := by
          rw [abs_div, abs_of_pos hδ, div_lt_one hδ]; exact hq 0
        have hq1 : |q 1 / B.size| < 1 := by
          rw [abs_div, abs_of_pos hδ, div_lt_one hδ]; exact hq 1
        have hq' : q = !₂[B.size * (q 0 / B.size), B.size * (q 1 / B.size)] := by
          ext i; fin_cases i <;> simp [mul_div_cancel₀ _ hδ.ne']
        have hfl := hS.flatShare_scaled (s := q 0 / B.size) (t := q 1 / B.size) (by linarith)
          (by linarith)
        rw [← hq', e] at hfl
        set w := if p ∈ [a, c] then bend (‖x - B.centre‖ ^ 2 / B.size ^ 2) else 0 with hw
        have hw0 : 0 ≤ w ∧ w ≤ 1 / 16 := by
          rw [hw]; split_ifs
          exacts [⟨bend_nonneg _, bend_le _⟩, ⟨le_rfl, by norm_num⟩]
        refine hnot ⟨!₂[q 0 / B.size, q 1 / B.size, w], fun i => ?_, ?_⟩
        · fin_cases i
          · simpa using hq0
          · simpa using hq1
          · simp [abs_of_nonneg hw0.1]; linarith
        rw [← hS.liftPoint_eq_crossingCube hX (w := w) ?_, ← hq', e]
        rw [← hq', e, BandData.raisedHeight_square hX hfl]
      refine .inr ⟨x, ⟨?_, hxsq⟩, (hS.liftPoint_of_notMem_square hG hl hX hxsq).symm⟩
      have hxcv : x ∈ G.chordTrace l p := mem_image_of_mem _ hτ
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hX
      rcases hX with rfl | rfl | rfl | rfl
      exacts [.inl hxcv, .inl (hcv.1 ▸ hxcv), .inr hxcv, .inr (hcv.2 ▸ hxcv)]
    · exact .inl (.inr hy)
  · rintro ((hy | hy) | ⟨x, ⟨hxt, hxsq⟩, rfl⟩)
    · simp only [chordTrace, mem_iUnion, mem_image, exists_exists_and_eq_and] at hy
      obtain ⟨p, hp, τ, hτ, rfl⟩ := hy
      have hp' := (hsplit p).2 (.inl hp)
      exact ⟨.inl (mem_iUnion₂.2 ⟨p, hp', mem_image_of_mem _ (mem_image_of_mem _ hτ)⟩),
        fun ⟨q, hq, e⟩ => hothers p hp (hS.mem_crossingModel hG hl hp' hτ hq e).1⟩
    · exact ⟨.inr hy, Set.disjoint_left.1 (hS.disjoint_strandTraces hG hl) hy⟩
    · obtain ⟨p, hX, τ, hτ, rfl⟩ : ∃ p ∈ [a, c, b, d], ∃ τ ∈ Icc (0 : ℝ) 1,
          x = G.chordCurve (G.turnLayout l) p (mate l p) τ := by
        rcases hxt with ⟨τ, hτ, rfl⟩ | ⟨τ, hτ, rfl⟩
        exacts [⟨a, by simp, τ, hτ, rfl⟩, ⟨b, by simp, τ, hτ, rfl⟩]
      beta_reduce
      rw [← hS.liftPoint_of_notMem_square hG hl hX hxsq]
      refine ⟨.inl (mem_iUnion₂.2
        ⟨p, hS.mem p hX, mem_image_of_mem _ (mem_image_of_mem _ hτ)⟩), fun ⟨q, hq, e⟩ => ?_⟩
      refine hxsq ⟨!₂[B.size * q 0, B.size * q 1], fun i => ?_,
        ((hS.mem_crossingModel hG hl (hS.mem p hX) hτ hq e).2.2).symm⟩
      fin_cases i <;> simp [abs_mul, abs_of_pos hδ] <;> nlinarith [hq 0, hq 1]

end Graph

end BandData.IsCrossingLift

end Canon.Skein.BandModel
