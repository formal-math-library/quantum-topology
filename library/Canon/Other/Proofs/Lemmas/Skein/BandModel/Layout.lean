import Canon.Other.Proofs.Lemmas.Skein.BandModel.ChordPath
import Canon.Other.Proofs.Lemmas.Skein.BandModel.PortGeometry
import Canon.Other.Proofs.Lemmas.Skein.ChordCalculus.Orientation

/-!
# Laying out a chord diagram in a band graph

A layout gives each strand of a chord diagram a place across its band and a height, each port a
small radius for its turn, and each chord a level above that height inside its circle. It determines a
curve in the chart of a square for every chord and a curve in the chart of a band for every strand.
When the layout is admissible these curves join smoothly and meet only where chords cross.
-/

noncomputable section

open Set Real Canon.ChordCalculus
open scoped RealInnerProductSpace ContDiff Manifold

namespace Canon.Skein.BandModel

/-- The numbers that determine the position of a chord diagram in a thickened band graph. -/
structure Layout (β : Type*) where
  /-- The place of a strand across its band, as a fraction of the half width. -/
  pos : β × ℕ → ℝ
  /-- The time needed by the turn at a port. -/
  radius : Port β → ℝ
  /-- The height of a strand. -/
  base : β × ℕ → ℝ
  /-- The level of the chord at a port above its strands. -/
  level : Port β → ℝ
  /-- The length of the vertical framing vector. -/
  scale : ℝ

/-- The share of its level that a chord has at a point of the square: none outside the circle of
radius `3/4`, a positive one inside. -/
def levelShare (x : Plane) : ℝ := smoothTransition (9 / 16 - ‖x‖ ^ 2)

/-- Outside the circle a chord has no share of its level. -/
lemma levelShare_of_le {x : Plane} (h : 3 / 4 ≤ ‖x‖) : levelShare x = 0 :=
  smoothTransition.zero_of_nonpos (by nlinarith)

/-- Inside the circle a chord has a positive share of its level. -/
lemma levelShare_pos {x : Plane} (h : ‖x‖ < 3 / 4) : 0 < levelShare x :=
  smoothTransition.pos_of_pos (by nlinarith [norm_nonneg x])

/-- The time of a piece stays near its interval on a neighbourhood of the unit interval. -/
lemma pieceTime_mem {A B σ ρ τ : ℝ} (hσ : 0 < σ) (hρ : 0 < ρ) (hlen : σ + ρ < B - A)
    (hτ : τ ∈ Ioo (-(1 / 3)) (4 / 3 : ℝ)) :
    A - σ < pieceTime A B σ ρ τ ∧ pieceTime A B σ ρ τ < B + ρ := by
  rcases le_or_gt τ (1 / 3) with h | h
  · rw [pieceTime_start _ _ _ _ h]
    constructor <;> nlinarith [hτ.1]
  rcases le_or_gt τ (2 / 3) with h' | h'
  · obtain ⟨h₁, h₂⟩ := (pieceTime_spec hσ hρ hlen).2.2 τ ⟨by linarith, by linarith⟩
    constructor <;> linarith
  · rw [pieceTime_end _ _ _ _ h'.le]
    constructor <;> nlinarith [hτ.2]

namespace BandData

variable {F : Type*} (G : BandData F)

/-- The square at a side of a band. -/
def sideSquare (s : Fin G.numEdges × Bool) : Fin G.numVertices :=
  bif s.2 then G.tgt s.1 else G.src s.1

/-- The side of the square by which a side of a band leaves it. -/
def sideDir (s : Fin G.numEdges × Bool) : Fin 4 := bif s.2 then G.tgtSide s.1 else G.srcSide s.1

/-- The place of a side of a band on the boundaries of the squares. -/
def sidePos (s : Fin G.numEdges × Bool) : ℕ := 4 * (G.sideSquare s : ℕ) + (G.sideDir s : ℕ)

variable (Λ : Layout (Fin G.numEdges)) (l : List (Port (Fin G.numEdges) × Port (Fin G.numEdges)))

/-- The height of a port across its side, in the chart of the square. -/
def portHeight (p : Port (Fin G.numEdges)) : ℝ :=
  (bif p.2 then -1 else 1) * (G.width * Λ.pos p.1)

/-- The point of a port on the circle of radius `3/4`. -/
def foot (p : Port (Fin G.numEdges)) : Plane := footPoint (G.sideDir (side p)) (G.portHeight Λ p)

/-- The outward direction at a port. -/
def outward (p : Port (Fin G.numEdges)) : Plane := sideVec (G.sideDir (side p))

/-- The curve of the chord from one port to another in the chart of the square. -/
def chordCurve (p q : Port (Fin G.numEdges)) (τ : ℝ) : Plane :=
  chordPath (G.foot Λ p) (G.foot Λ q) (G.outward p) (G.outward q) (Λ.radius p) (Λ.radius q)
    (pieceTime (-Λ.radius p) (1 + Λ.radius q) (Λ.radius p) (Λ.radius q) τ)

/-- The speed at which a diagram passes a port, also the length of the straight part beyond. -/
def speed (p : Port (Fin G.numEdges)) : ℝ :=
  Λ.radius p * ‖G.foot Λ (mate l p) - G.foot Λ p‖

/-- The curve of a strand in the chart of its band, between the ends of its turns. -/
def strandCurve (r : Fin G.numEdges × ℕ) (τ : ℝ) : Plane :=
  !₂[pieceTime (circleWidth (G.width * Λ.pos r) - 1 + G.speed Λ l (r, false))
      (G.length r.1 + 1 - circleWidth (G.width * Λ.pos r) - G.speed Λ l (r, true))
      (G.speed Λ l (r, false)) (G.speed Λ l (r, true)) τ, Λ.pos r]

/-- A layout is admissible for a diagram: the strands of a band are well separated in their order,
the heights lie in the thickening, and of two crossing chords the first is above. -/
structure IsAdmissible : Prop where
  pos_le : ∀ p ∈ ends l, |Λ.pos p.1| ≤ 1 / 2
  radius_pos : ∀ p ∈ ends l, 0 < Λ.radius p
  radius_le : ∀ p ∈ ends l, Λ.radius p ≤ 1 / 50
  separated : ∀ p ∈ ends l, ∀ q ∈ ends l, p.1.1 = q.1.1 → p.1.2 < q.1.2 →
    4 * (Λ.radius p + Λ.radius q) < G.width * (Λ.pos q.1 - Λ.pos p.1)
  base_eq : ∀ c ∈ l, Λ.base c.1.1 = Λ.base c.2.1
  level_eq : ∀ c ∈ l, Λ.level c.1 = Λ.level c.2
  base_mem : ∀ p ∈ ends l, Λ.base p.1 ∈ Ioo (0 : ℝ) 1
  top_mem : ∀ p ∈ ends l, Λ.base p.1 + Λ.level p ∈ Ioo (0 : ℝ) 1
  scale_pos : 0 < Λ.scale
  order : l.Pairwise fun x y => Cross G.sidePos x y →
    Λ.base y.1.1 ≤ Λ.base x.1.1 ∧ Λ.level y.1 < Λ.level x.1

variable {G Λ l}

/-- A port and the outward straight line from it, read in the turned frame of the side. -/
lemma foot_add_smul (p : Port (Fin G.numEdges)) (t : ℝ) :
    G.foot Λ p + t • G.outward p = quarterTurn (G.sideDir (side p))
      !₂[circleWidth (G.portHeight Λ p) + t, G.portHeight Λ p] := by
  rw [foot, outward, footPoint, sideVec, ← quarterTurn_add_smul]
  congr 1
  ext i; fin_cases i <;> simp [axisVec]

/-- Both ports of a strand have the same width. -/
lemma circleWidth_portHeight (p : Port (Fin G.numEdges)) :
    circleWidth (G.portHeight Λ p) = circleWidth (G.width * Λ.pos p.1) := by
  rcases p with ⟨r, _ | _⟩ <;> simp [portHeight, circleWidth]

/-- The place of a side determines its square and its direction. -/
lemma sidePos_eq_iff {s t : Fin G.numEdges × Bool} :
    G.sidePos s = G.sidePos t ↔ G.sideSquare s = G.sideSquare t ∧ G.sideDir s = G.sideDir t := by
  simp only [sidePos, Fin.ext_iff]
  omega

end BandData

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {F : Type*} [TopologicalSpace F] [ChartedSpace H F] [IsManifold I ∞ F]
  {o : ManifoldOrientation I F} {G : BandData F} {Λ : Layout (Fin G.numEdges)}
  {l : List (Port (Fin G.numEdges) × Port (Fin G.numEdges))}

open BandData

/-- Different sides of bands have different places. -/
theorem IsBandGraph.sidePos_injective (hG : IsBandGraph o G) :
    Function.Injective G.sidePos := by
  intro s t h
  obtain ⟨hv, hk⟩ := sidePos_eq_iff.1 h
  let z : Fin G.numEdges × Bool → Plane := fun s => !₂[bif s.2 then G.length s.1 else 0, 0]
  have hz : ∀ s, z s ∈ bandBox (G.length s.1) ∧
      G.band s.1 (z s) = G.disc (G.sideSquare s) (sideVec (G.sideDir s)) := by
    rintro ⟨e, b⟩
    have hl := hG.one_le_length e
    have hm : z (e, b) ∈ bandBox (G.length e) := by
      refine ⟨?_, ?_, by simp [z]⟩ <;> cases b <;> simp [z] <;> linarith
    refine ⟨hm, ?_⟩
    cases b
    · rw [hG.band_start e _ hm (by simp [z])]
      congr 1
      simp only [outPort, z, sideVec, BandData.sideDir, axisVec, cond_false]
      congr 1
      ext i; fin_cases i <;> simp
    · rw [hG.band_end e _ hm (by simp [z])]
      congr 1
      simp only [inPort, z, sideVec, BandData.sideDir, axisVec, cond_true]
      congr 1
      ext i; fin_cases i <;> simp
  have heq : G.band s.1 (z s) = G.band t.1 (z t) := by rw [(hz s).2, (hz t).2, hv, hk]
  obtain ⟨e, b⟩ := s
  obtain ⟨e', b'⟩ := t
  obtain rfl : e = e' := by
    by_contra hne
    exact (hG.band_disjoint hne).notMem_of_mem_left (mem_image_of_mem _ (hz (e, b)).1)
      (heq ▸ mem_image_of_mem _ (hz (e', b')).1)
  have h0 := congrArg (fun p : Plane => p 0)
    ((hG.band_patch e).injOn (hz (e, b)).1 (hz (e, b')).1 heq)
  have hl := hG.one_le_length e
  cases b <;> cases b' <;> simp [z] at h0 ⊢ <;> linarith

namespace BandData

variable (hl : IsState (fun s => (G.sideSquare s : ℕ)) l)
include hl

omit [TopologicalSpace F] in
/-- A chord stays in one square. -/
lemma sideSquare_mate {p : Port (Fin G.numEdges)} (hp : p ∈ ends l) :
    G.sideSquare (side (mate l p)) = G.sideSquare (side p) :=
  Fin.ext (hl.mate_spec hp).2.2.2

omit [TopologicalSpace F] in
/-- The chord from the mate runs backwards. -/
lemma chordCurve_mate {p : Port (Fin G.numEdges)} (hp : p ∈ ends l) (τ : ℝ) :
    G.chordCurve Λ (mate l p) (mate l (mate l p)) τ = G.chordCurve Λ p (mate l p) (1 - τ) := by
  rw [(hl.mate_spec hp).2.1]
  simp only [BandData.chordCurve]
  have h := pieceTime_reverse (-Λ.radius p) (1 + Λ.radius (mate l p)) 1 (Λ.radius p)
    (Λ.radius (mate l p)) τ
  rw [show (1 : ℝ) - (1 + Λ.radius (mate l p)) = -Λ.radius (mate l p) by ring,
    sub_neg_eq_add] at h
  rw [h, chordPath_reverse]

omit [TopologicalSpace F] in
/-- Both ends of a strand of a diagram are ports of it. -/
lemma mem_both {p : Port (Fin G.numEdges)} (hp : p ∈ ends l) (b : Bool) : (p.1, b) ∈ ends l := by

  rcases p with ⟨r, c⟩
  by_cases h : b = c
  · exact h ▸ hp
  · have : partner (r, c) = (r, b) := by cases b <;> cases c <;> simp_all [partner]
    exact this ▸ hl.partner_mem _ hp

end BandData

namespace BandData.IsAdmissible

variable (hΛ : G.IsAdmissible Λ l)
include hΛ

/-- Ports are within a quarter of the middle of their sides. -/
lemma abs_portHeight_le (hG : IsBandGraph o G) {p : Port (Fin G.numEdges)} (hp : p ∈ ends l) :
    |G.portHeight Λ p| ≤ 1 / 4 := by
  have h : |G.width * Λ.pos p.1| ≤ 1 / 4 := by
    rw [abs_mul, abs_of_pos hG.width_pos]
    nlinarith [hG.width_le, hΛ.pos_le p hp, abs_nonneg (Λ.pos p.1)]
  rcases p with ⟨r, _ | _⟩ <;> simpa [portHeight] using h

omit [TopologicalSpace F] in
/-- Two ports on one side are apart by more than four times their radii. -/
lemma lt_abs_sub_portHeight {p q : Port (Fin G.numEdges)} (hp : p ∈ ends l) (hq : q ∈ ends l)
    (hne : p ≠ q) (hs : side p = side q) :
    4 * (Λ.radius p + Λ.radius q) < |G.portHeight Λ q - G.portHeight Λ p| := by
  obtain ⟨⟨e, i⟩, b⟩ := p
  obtain ⟨⟨e', j⟩, b'⟩ := q
  obtain ⟨rfl, rfl⟩ : e = e' ∧ b = b' := Prod.mk.inj hs
  have habs : |G.portHeight Λ ((e, j), b) - G.portHeight Λ ((e, i), b)| =
      |G.width * (Λ.pos (e, j) - Λ.pos (e, i))| := by
    cases b <;> simp [portHeight, mul_sub]
    rw [← abs_neg]; ring_nf
  rw [habs]
  rcases lt_trichotomy i j with h | h | h
  · exact (hΛ.separated _ hp _ hq rfl h).trans_le (le_abs_self _)
  · exact absurd (by rw [h]) hne
  · rw [← abs_neg, ← mul_neg, neg_sub, add_comm]
    exact (hΛ.separated _ hq _ hp rfl h).trans_le (le_abs_self _)

/-- A port is far from every other port and its outward line in the same square. -/
lemma far (hG : IsBandGraph o G) {p q : Port (Fin G.numEdges)} (hp : p ∈ ends l) (hq : q ∈ ends l)
    (hne : p ≠ q) (hv : G.sideSquare (side p) = G.sideSquare (side q)) {t : ℝ} (ht : 0 ≤ t) :
    4 * (Λ.radius p + Λ.radius q) < ‖G.foot Λ q + t • G.outward q - G.foot Λ p‖ := by
  have hyq := hΛ.abs_portHeight_le hG hq
  have hyp := hΛ.abs_portHeight_le hG hp
  obtain ⟨hcp, hcp'⟩ := circleWidth_mem hyp
  have hcq := (circleWidth_mem hyq).1
  by_cases hk : G.sideDir (side p) = G.sideDir (side q)
  · refine (hΛ.lt_abs_sub_portHeight hp hq hne
      (hG.sidePos_injective (sidePos_eq_iff.2 ⟨hv, hk⟩))).trans_le ?_
    have hsub : ∀ k a b, quarterTurn k a - quarterTurn k b = quarterTurn k (a - b) := fun k a b =>
        by
      rw [sub_eq_add_neg a b, ← neg_one_smul ℝ b, quarterTurn_add_smul, neg_one_smul,
        ← sub_eq_add_neg]
    rw [foot_add_smul, foot, footPoint, hk, hsub, norm_quarterTurn]
    exact le_of_eq_of_le (by simp) (PiLp.norm_apply_le (p := 2) _ (1 : Fin 2))
  · have key : ∀ k k' : Fin 4, k' ≠ k → ∀ u v : ℝ, 0 ≤ u →
        ⟪sideVec k, quarterTurn k' !₂[u, v]⟫ ≤ |v| := by
      intro k k' h u v hu
      obtain ⟨v₁, v₂⟩ := abs_le.1 (le_refl |v|)
      fin_cases k <;> fin_cases k' <;>
        simp_all [sideVec, axisVec, quarterTurn, PiLp.inner_apply, Fin.sum_univ_two] <;> linarith
    have h1 := key _ _ hk (circleWidth (G.portHeight Λ p)) (G.portHeight Λ p) (by linarith)
    have h2 : ⟪G.outward q, G.foot Λ q + t • G.outward q⟫ =
        circleWidth (G.portHeight Λ q) + t := by
      rw [foot_add_smul, outward, sideVec, inner_quarterTurn]
      simp [axisVec, PiLp.inner_apply]
    have h3 := real_inner_le_norm (G.outward q) (G.foot Λ q + t • G.outward q - G.foot Λ p)
    rw [inner_sub_right, h2, foot, footPoint] at h3
    rw [outward, norm_sideVec, one_mul] at h3
    have := hΛ.radius_le p hp
    have := hΛ.radius_le q hq
    simp only [foot, footPoint, outward] at h3 ⊢
    linarith

variable (hl : IsState (fun s => (G.sideSquare s : ℕ)) l)
include hl

/-- A port and its mate are distinct points with outward directions. -/
lemma chordData (hG : IsBandGraph o G) {p : Port (Fin G.numEdges)} (hp : p ∈ ends l) :
    IsChordData (G.foot Λ p) (G.foot Λ (mate l p)) (G.outward p) (G.outward (mate l p)) := by
  obtain ⟨hq, -, hne, -⟩ := hl.mate_spec hp
  refine ⟨fun h => ?_, norm_footPoint (hΛ.abs_portHeight_le hG hp),
    norm_footPoint (hΛ.abs_portHeight_le hG hq), norm_sideVec _, norm_sideVec _,
    inner_footPoint_sideVec (hΛ.abs_portHeight_le hG hp),
    inner_footPoint_sideVec (hΛ.abs_portHeight_le hG hq)⟩
  have := hΛ.far hG hp hq hne.symm (sideSquare_mate hl hp).symm le_rfl
  rw [zero_smul, add_zero, h, sub_self, norm_zero] at this
  linarith [hΛ.radius_pos p hp, hΛ.radius_pos _ hq]

/-- The speed at a port is positive and at most one and a half radii. -/
lemma speed_mem (hG : IsBandGraph o G) {p : Port (Fin G.numEdges)} (hp : p ∈ ends l) :
    0 < G.speed Λ l p ∧ G.speed Λ l p ≤ 3 / 2 * Λ.radius p := by
  have h := hΛ.chordData hl hG hp
  have hr := hΛ.radius_pos p hp
  refine ⟨mul_pos hr (norm_pos_iff.2 (sub_ne_zero.2 h.ne.symm)), ?_⟩
  have := norm_sub_le (G.foot Λ (mate l p)) (G.foot Λ p)
  rw [h.norm_start, h.norm_finish] at this
  rw [speed]; nlinarith

/-- A chord stays well inside the unit disc. -/
lemma norm_chordCurve_lt (hG : IsBandGraph o G) {p : Port (Fin G.numEdges)} (hp : p ∈ ends l)
    {τ : ℝ} (hτ : τ ∈ Ioo (-(1 / 3)) (4 / 3 : ℝ)) :
    ‖G.chordCurve Λ p (mate l p) τ‖ < 1 := by
  obtain ⟨hq, -, -, -⟩ := hl.mate_spec hp
  have h := hΛ.chordData hl hG hp
  have hδ := hΛ.radius_pos p hp
  have hε := hΛ.radius_pos _ hq
  obtain ⟨t₁, t₂⟩ := pieceTime_mem (A := -Λ.radius p) (B := 1 + Λ.radius (mate l p)) hδ hε
    (by linarith) hτ
  have hD := norm_sub_le (G.foot Λ (mate l p)) (G.foot Λ p)
  rw [h.norm_start, h.norm_finish] at hD
  rw [BandData.chordCurve]
  set s := pieceTime (-Λ.radius p) (1 + Λ.radius (mate l p)) (Λ.radius p)
    (Λ.radius (mate l p)) τ
  have hr := hΛ.radius_le p hp
  have hr' := hΛ.radius_le _ hq
  have hD0 := norm_nonneg (G.foot Λ (mate l p) - G.foot Λ p)
  rcases lt_or_ge s 0 with hs | hs
  · have h1 := (h.norm_gt_of_neg (δ := Λ.radius p) hε hs).2
    have h2 := norm_le_norm_add_norm_sub' (chordPath (G.foot Λ p) (G.foot Λ (mate l p))
      (G.outward p) (G.outward (mate l p)) (Λ.radius p) (Λ.radius (mate l p)) s) (G.foot Λ p)
    rw [h.norm_start] at h2
    nlinarith
  rcases lt_or_ge 1 s with hs' | hs'
  · have h1 := (h.norm_gt_of_one_lt (ε := Λ.radius (mate l p)) hδ hs').2
    have h2 := norm_le_norm_add_norm_sub' (chordPath (G.foot Λ p) (G.foot Λ (mate l p))
      (G.outward p) (G.outward (mate l p)) (Λ.radius p) (Λ.radius (mate l p)) s)
      (G.foot Λ (mate l p))
    rw [h.norm_finish] at h2
    nlinarith
  · rw [chordPath_segment hδ hε ⟨hs, hs'⟩]
    rcases eq_or_lt_of_le hs with e | e
    · rw [← e, zero_smul, add_zero, h.norm_start]; norm_num
    rcases eq_or_lt_of_le hs' with e' | e'
    · rw [e', one_smul, add_sub_cancel, h.norm_finish]; norm_num
    exact (h.norm_segment_lt ⟨e, e'⟩).trans (by norm_num)

/-- A point of a chord on its half-open time interval lies either on the segment, or outside the
circle nearer to one of its ports than the speed there, or it is the initial point. -/
lemma chordCurve_cases (hG : IsBandGraph o G) {p : Port (Fin G.numEdges)} (hp : p ∈ ends l)
    {τ : ℝ} (hτ : τ ∈ Ico (0 : ℝ) 1) :
    (∃ s ∈ Icc (0 : ℝ) 1, G.chordCurve Λ p (mate l p) τ =
        G.foot Λ p + s • (G.foot Λ (mate l p) - G.foot Λ p)) ∨
      3 / 4 < ‖G.chordCurve Λ p (mate l p) τ‖ ∧ ∃ u, (u = p ∨ u = mate l p) ∧
        ‖G.chordCurve Λ p (mate l p) τ - G.foot Λ u‖ ≤ G.speed Λ l u ∧
        (G.speed Λ l u ≤ ‖G.chordCurve Λ p (mate l p) τ - G.foot Λ u‖ → u = p ∧ τ = 0) := by
  obtain ⟨hq, hinv, -, -⟩ := hl.mate_spec hp
  have h := hΛ.chordData hl hG hp
  have hδ := hΛ.radius_pos p hp
  have hε := hΛ.radius_pos _ hq
  set δ := Λ.radius p with hδd
  set ε := Λ.radius (mate l p) with hεd
  obtain ⟨-, hmono, hmem⟩ := pieceTime_spec (A := -δ) (B := 1 + ε) hδ hε (by linarith)
  obtain ⟨t₁, t₂⟩ := hmem τ hτ
  have hD : 0 < ‖G.foot Λ (mate l p) - G.foot Λ p‖ := norm_pos_iff.2 (sub_ne_zero.2 h.ne.symm)
  rw [BandData.chordCurve]
  set s := pieceTime (-δ) (1 + ε) δ ε τ with hs_def
  rcases lt_or_ge s 0 with hs | hs
  · obtain ⟨h1, h2⟩ := h.norm_gt_of_neg (δ := δ) hε hs
    refine .inr ⟨h1, p, .inl rfl, h2.trans ?_, fun hge => ⟨rfl, ?_⟩⟩
    · rw [speed]; exact mul_le_mul_of_nonneg_right (by linarith) hD.le
    · rw [speed] at hge
      have hle : δ ≤ -s := le_of_mul_le_mul_right (hge.trans h2) hD
      refine hmono.injOn (Ico_subset_Icc_self hτ) (left_mem_Icc.2 zero_le_one) ?_
      rw [← hs_def, pieceTime_start _ _ _ _ (by norm_num), mul_zero, add_zero]
      linarith
  rcases lt_or_ge 1 s with hs' | hs'
  · obtain ⟨h1, h2⟩ := h.norm_gt_of_one_lt (ε := ε) hδ hs'
    have hsp : G.speed Λ l (mate l p) = ε * ‖G.foot Λ (mate l p) - G.foot Λ p‖ := by
      rw [speed, hinv, norm_sub_rev]
    refine .inr ⟨h1, _, .inr rfl, h2.trans ?_, fun hge => ?_⟩
    · rw [hsp]; exact mul_le_mul_of_nonneg_right (by linarith) hD.le
    · rw [hsp] at hge
      have : ε ≤ s - 1 := le_of_mul_le_mul_right (hge.trans h2) hD
      linarith
  · exact .inl ⟨s, ⟨hs, hs'⟩, chordPath_segment hδ hε ⟨hs, hs'⟩⟩

omit [TopologicalSpace F] in
/-- Near its first end a chord is the outward straight line at the port. -/
lemma chordCurve_start {p : Port (Fin G.numEdges)} (hp : p ∈ ends l)
    {t : ℝ} (ht : t < 1 / 3) :
    G.chordCurve Λ p (mate l p) t = G.foot Λ p + (G.speed Λ l p * (1 - t)) • G.outward p := by
  have hδ := hΛ.radius_pos p hp
  rw [BandData.chordCurve, pieceTime_start _ _ _ _ ht.le,
    chordPath_start hδ (hΛ.radius_pos _ (hl.mate_spec hp).1) (by nlinarith), speed]
  ring_nf

/-- The turns at the ends of a strand are short and leave room between them. -/
lemma strand_bounds (hG : IsBandGraph o G) {p : Port (Fin G.numEdges)} (hp : p ∈ ends l) :
    (0 < G.speed Λ l (p.1, false) ∧ G.speed Λ l (p.1, false) ≤ 3 / 100) ∧
      (0 < G.speed Λ l (p.1, true) ∧ G.speed Λ l (p.1, true) ≤ 3 / 100) ∧
      7 / 10 ≤ circleWidth (G.width * Λ.pos p.1) ∧ circleWidth (G.width * Λ.pos p.1) ≤ 3 / 4 := by
  have h : ∀ b, 0 < G.speed Λ l (p.1, b) ∧ G.speed Λ l (p.1, b) ≤ 3 / 100 := fun b => by
    obtain ⟨h1, h2⟩ := hΛ.speed_mem hl hG (mem_both hl hp b)
    have := hΛ.radius_le _ (mem_both hl hp b)
    exact ⟨h1, by linarith⟩
  refine ⟨h false, h true, circleWidth_mem ?_⟩
  simpa [portHeight] using hΛ.abs_portHeight_le hG (mem_both hl hp false)

/-- A strand stays in the chart of its band. -/
lemma strandCurve_mem (hG : IsBandGraph o G) {p : Port (Fin G.numEdges)} (hp : p ∈ ends l)
    {τ : ℝ} (hτ : τ ∈ Ioo (-(1 / 3)) (4 / 3 : ℝ)) :
    G.strandCurve Λ l p.1 τ ∈ bandBox (G.length p.1.1) := by
  obtain ⟨⟨a₁, a₂⟩, ⟨b₁, b₂⟩, c₁, c₂⟩ := hΛ.strand_bounds hl hG hp
  have := hG.one_le_length p.1.1
  obtain ⟨t₁, t₂⟩ := pieceTime_mem
    (A := circleWidth (G.width * Λ.pos p.1) - 1 + G.speed Λ l (p.1, false))
    (B := G.length p.1.1 + 1 - circleWidth (G.width * Λ.pos p.1) - G.speed Λ l (p.1, true))
    a₁ b₁ (by linarith) hτ
  have := hΛ.pos_le p hp
  refine ⟨?_, ?_, ?_⟩ <;> simp [BandData.strandCurve] <;> linarith

/-- Near an end of a strand the band is the square, and the strand its outward straight line at
the port. -/
lemma band_strandCurve_near (hG : IsBandGraph o G) {u : Port (Fin G.numEdges)} (hu : u ∈ ends l)
    {t : ℝ} (ht : |t| < 1 / 3) :
    G.band u.1.1 (G.strandCurve Λ l u.1 (if u.2 then 1 - t else t)) =
      G.disc (G.sideSquare (side u))
        (G.foot Λ u + (G.speed Λ l u * (1 + t)) • G.outward u) := by
  obtain ⟨t₁, t₂⟩ := abs_lt.1 ht
  obtain ⟨⟨a₁, a₂⟩, ⟨b₁, b₂⟩, c₁, c₂⟩ := hΛ.strand_bounds hl hG hu
  have := hG.one_le_length u.1.1
  rw [foot_add_smul, circleWidth_portHeight]
  obtain ⟨r, b⟩ := u
  cases b
  · have hm := hΛ.strandCurve_mem hl hG hu (τ := t) ⟨t₁, by linarith⟩
    simp only [Bool.false_eq_true, if_false]
    rw [hG.band_start r.1 _ hm (by
      simp [BandData.strandCurve, pieceTime_start _ _ _ _ t₂.le]; nlinarith)]
    simp only [BandData.sideSquare, BandData.sideDir, side, cond_false, outPort,
      BandData.strandCurve, pieceTime_start _ _ _ _ t₂.le]
    congr 2
    ext i; fin_cases i <;> simp [portHeight]; ring
  · have hm := hΛ.strandCurve_mem hl hG hu (τ := 1 - t) ⟨by linarith, by linarith⟩
    simp only [if_true]
    rw [hG.band_end r.1 _ hm (by
      simp [BandData.strandCurve, pieceTime_end _ _ _ _ (show 2 / 3 ≤ 1 - t by linarith)]
      nlinarith)]
    simp only [BandData.sideSquare, BandData.sideDir, side, cond_true, inPort,
      BandData.strandCurve, pieceTime_end _ _ _ _ (show 2 / 3 ≤ 1 - t by linarith)]
    congr 2
    ext i; fin_cases i <;> simp [portHeight]; ring

/-- A strand enters a square only as the outward line at one of its ports, from the end of the
turn on. -/
lemma strand_in_square (hG : IsBandGraph o G) {p : Port (Fin G.numEdges)} (hp : p ∈ ends l)
    {τ : ℝ} (hτ : τ ∈ Icc (0 : ℝ) 1) {v : Fin G.numVertices}
    (h : G.band p.1.1 (G.strandCurve Λ l p.1 τ) ∈ G.disc v '' vertexSquare) :
    ∃ b, v = G.sideSquare (side (p.1, b)) ∧ ∃ t, G.speed Λ l (p.1, b) ≤ t ∧ t < 2 ∧
      G.band p.1.1 (G.strandCurve Λ l p.1 τ) =
        G.disc v (G.foot Λ (p.1, b) + t • G.outward (p.1, b)) ∧
      (t ≤ G.speed Λ l (p.1, b) → τ = if b then 1 else 0) := by
  obtain ⟨⟨a₁, a₂⟩, ⟨b₁, b₂⟩, c₁, c₂⟩ := hΛ.strand_bounds hl hG hp
  have hm := hΛ.strandCurve_mem hl hG hp (τ := τ) ⟨by linarith [hτ.1], by linarith [hτ.2]⟩
  have hlen := hG.one_le_length p.1.1
  obtain ⟨-, hmono, -⟩ := pieceTime_spec
    (A := circleWidth (G.width * Λ.pos p.1) - 1 + G.speed Λ l (p.1, false))
    (B := G.length p.1.1 + 1 - circleWidth (G.width * Λ.pos p.1) - G.speed Λ l (p.1, true))
    a₁ b₁ (by linarith)
  have h0 := hmono.monotoneOn (left_mem_Icc.2 zero_le_one) hτ hτ.1
  have h1 := hmono.monotoneOn hτ (right_mem_Icc.2 zero_le_one) hτ.2
  rw [pieceTime_start _ _ _ _ (by norm_num), mul_zero, add_zero] at h0
  rw [pieceTime_end _ _ _ _ (τ := 1) (by norm_num), sub_self, mul_zero, sub_zero] at h1
  have hx := hm.1
  have hy := hm.2.1
  simp [BandData.strandCurve] at hx hy
  rcases hG.band_square _ v _ hm h with ⟨hle, rfl⟩ | ⟨hle, rfl⟩ <;>
    simp [BandData.strandCurve] at hle
  · refine ⟨false, rfl, 1 + G.strandCurve Λ l p.1 τ 0 - circleWidth (G.width * Λ.pos p.1), ?_, ?_,
      ?_, fun ht => ?_⟩
    pick_goal 3
    · rw [hG.band_start _ _ hm (by simp [BandData.strandCurve]; linarith), foot_add_smul,
        circleWidth_portHeight]
      simp only [outPort, BandData.sideDir, side, cond_false, BandData.strandCurve]
      congr 2
      ext i; fin_cases i <;> simp [portHeight]
    · simp [BandData.strandCurve]; linarith
    · simp [BandData.strandCurve]; linarith
    · simp only [Bool.false_eq_true, if_false]
      refine hmono.injOn hτ (left_mem_Icc.2 zero_le_one) ?_
      rw [pieceTime_start _ _ _ _ (show (0 : ℝ) ≤ 1 / 3 by norm_num)]
      simp [BandData.strandCurve] at ht
      linarith
  · refine ⟨true, rfl, 1 + (G.length p.1.1 - G.strandCurve Λ l p.1 τ 0) -
      circleWidth (G.width * Λ.pos p.1), ?_, ?_, ?_, fun ht => ?_⟩
    pick_goal 3
    · rw [hG.band_end _ _ hm (by simp [BandData.strandCurve]; linarith), foot_add_smul,
        circleWidth_portHeight]
      simp only [inPort, BandData.sideDir, side, cond_true, BandData.strandCurve]
      congr 2
      ext i; fin_cases i <;> simp [portHeight]
    · simp [BandData.strandCurve]; linarith
    · simp [BandData.strandCurve]; linarith
    · simp only [if_true]
      refine hmono.injOn hτ (right_mem_Icc.2 zero_le_one) ?_
      rw [pieceTime_end _ _ _ _ (show (2 : ℝ) / 3 ≤ 1 by norm_num)]
      simp [BandData.strandCurve] at ht
      linarith

omit hl in
/-- The order of the ports on the boundary of a square is that of their angles. -/
lemma footAngle_lt_of_key_lt (hG : IsBandGraph o G) {p q : Port (Fin G.numEdges)}
    (hp : p ∈ ends l) (hq : q ∈ ends l) (hv : G.sideSquare (side p) = G.sideSquare (side q))
    (h : key G.sidePos p < key G.sidePos q) :
    footAngle (G.sideDir (side p)) (G.portHeight Λ p) <
        footAngle (G.sideDir (side q)) (G.portHeight Λ q) ∧
      footAngle (G.sideDir (side q)) (G.portHeight Λ q) <
        footAngle (G.sideDir (side p)) (G.portHeight Λ p) + 2 * π := by
  refine footAngle_lt (hΛ.abs_portHeight_le hG hp) (hΛ.abs_portHeight_le hG hq) ?_
  simp only [key, Prod.Lex.toLex_lt_toLex] at h
  rcases h with h | ⟨h, h'⟩
  · left
    simp only [sidePos, hv] at h
    exact Fin.lt_def.2 (by omega)
  · right
    have hs := hG.sidePos_injective h
    obtain ⟨⟨e, i⟩, b⟩ := p
    obtain ⟨⟨e', j⟩, b'⟩ := q
    obtain ⟨rfl, rfl⟩ : e = e' ∧ b = b' := Prod.mk.inj hs
    refine ⟨rfl, ?_⟩
    cases b
    · simp at h'
      have := hΛ.separated _ hp _ hq rfl (show i < j by omega)
      have := hΛ.radius_pos _ hp
      have := hΛ.radius_pos _ hq
      simp [portHeight]
      nlinarith [hG.width_pos]
    · simp at h'
      have := hΛ.separated _ hq _ hp rfl (show j < i by omega)
      have := hΛ.radius_pos _ hp
      have := hΛ.radius_pos _ hq
      simp [portHeight]
      nlinarith [hG.width_pos]

omit hl in
/-- The feet of ports of one square form positively oriented triangles in the order of their
keys. -/
lemma area_feet_pos (hG : IsBandGraph o G) {u v w : Port (Fin G.numEdges)} (hu : u ∈ ends l)
    (hv : v ∈ ends l) (hw : w ∈ ends l) (huv : G.sideSquare (side u) = G.sideSquare (side v))
    (hvw : G.sideSquare (side v) = G.sideSquare (side w))
    (h₁ : key G.sidePos u < key G.sidePos v) (h₂ : key G.sidePos v < key G.sidePos w) :
    0 < area (G.foot Λ v - G.foot Λ u) (G.foot Λ w - G.foot Λ u) := by
  rw [foot, foot, foot, footPoint_eq (hΛ.abs_portHeight_le hG hu),
    footPoint_eq (hΛ.abs_portHeight_le hG hv), footPoint_eq (hΛ.abs_portHeight_le hG hw)]
  exact area_circle_pos (by norm_num) (hΛ.footAngle_lt_of_key_lt hG hu hv huv h₁).1
    (hΛ.footAngle_lt_of_key_lt hG hv hw hvw h₂).1
    (hΛ.footAngle_lt_of_key_lt hG hu hw (huv.trans hvw) (h₁.trans h₂)).2

omit hl in
/-- Straight chords between ports of one square that meet inside cross. -/
lemma cross_of_segments_meet (hG : IsBandGraph o G) {a c b d : Port (Fin G.numEdges)}
    (hne : [a, c, b, d].Nodup) (hmem : ∀ u ∈ [a, c, b, d], u ∈ ends l)
    (hv : ∀ u ∈ [a, c, b, d], G.sideSquare (side u) = G.sideSquare (side a)) {s t : ℝ}
    (ht : t ∈ Ioo (0 : ℝ) 1)
    (h : G.foot Λ a + s • (G.foot Λ c - G.foot Λ a) =
      G.foot Λ b + t • (G.foot Λ d - G.foot Λ b)) :
    Cross G.sidePos (a, c) (b, d) := by
  have : Nonempty (Port (Fin G.numEdges)) := ⟨a⟩
  have hinj := key_injective hG.sidePos_injective
  let P := fun k => G.foot Λ (Function.invFun (key G.sidePos) k)
  have hP : ∀ u, P (key G.sidePos u) = G.foot Λ u := fun u => by
    simp only [P, Function.leftInverse_invFun hinj u]
  refine crosses_of_segments_meet (P := P) ?_ (s := s) (t := t) ?_ ht (by simpa only [hP] using h)
  · have hset : ∀ k ∈ ({key G.sidePos a, key G.sidePos b, key G.sidePos c, key G.sidePos d} :
        Set (ℕ ×ₗ ℤ)), ∃ u ∈ [a, c, b, d], key G.sidePos u = k := by
      rintro k (rfl | rfl | rfl | rfl) <;> [use a; use b; use c; use d] <;> simp
    intro x hx y hy z hz hxy hyz
    obtain ⟨u, hu, rfl⟩ := hset x hx
    obtain ⟨v, hv', rfl⟩ := hset y hy
    obtain ⟨w, hw, rfl⟩ := hset z hz
    rw [hP, hP, hP]
    exact hΛ.area_feet_pos hG (hmem u hu) (hmem v hv') (hmem w hw)
      ((hv u hu).trans (hv v hv').symm) ((hv v hv').trans (hv w hw).symm) hxy hyz
  · simpa using hne.map hinj

omit hl in
/-- Crossing chords are at different heights inside the circle. -/
lemma height_ne (hl : IsState (fun s => (G.sideSquare s : ℕ)) l) (hG : IsBandGraph o G)
    {p q : Port (Fin G.numEdges)} (hp : p ∈ ends l) (hq : q ∈ ends l)
    (hne : [p, mate l p, q, mate l q].Nodup)
    (hx : Cross G.sidePos (p, mate l p) (q, mate l q)) {χ : ℝ} (hχ : 0 < χ) :
    Λ.base p.1 + χ * Λ.level p ≠ Λ.base q.1 + χ * Λ.level q := by
  have hinj := key_injective hG.sidePos_injective
  have hx' : Cross G.sidePos (q, mate l q) (p, mate l p) :=
    (crosses_comm (by simpa using hne.map hinj)).1 hx
  -- a port has the height of the first port of its chord
  have key' : ∀ r ∈ ends l, ∃ c ∈ l, (r = c.1 ∨ r = c.2) ∧
      Λ.base r.1 + χ * Λ.level r = Λ.base c.1.1 + χ * Λ.level c.1 ∧
      ∀ y, (Cross G.sidePos (r, mate l r) y ↔ Cross G.sidePos c y) ∧
        (Cross G.sidePos y (r, mate l r) ↔ Cross G.sidePos y c) := by
    intro r hr
    obtain ⟨c, hc, rfl | rfl⟩ := exists_chord hl.nodup hr
    · exact ⟨_, hc, .inl rfl, rfl, fun _ => ⟨Iff.rfl, Iff.rfl⟩⟩
    · exact ⟨_, hc, .inr rfl, by rw [hΛ.base_eq _ hc, hΛ.level_eq _ hc],
        fun y => ⟨cross_flip_left _ _ _ _, cross_flip_right _ _ _ _⟩⟩
  obtain ⟨c, hc, hpc, hcp, hcx⟩ := key' p hp
  obtain ⟨c', hc', hqc, hcq, hcx'⟩ := key' q hq
  rw [hcp, hcq]
  have h1 : Cross G.sidePos c c' := (hcx' c).2.1 ((hcx _).1.1 hx)
  have h2 : Cross G.sidePos c' c := (hcx c').2.1 ((hcx' _).1.1 hx')
  let S : Port (Fin G.numEdges) × Port (Fin G.numEdges) →
      Port (Fin G.numEdges) × Port (Fin G.numEdges) → Prop := fun x y =>
    Cross G.sidePos x y → Cross G.sidePos y x →
      Λ.base x.1.1 + χ * Λ.level x.1 ≠ Λ.base y.1.1 + χ * Λ.level y.1
  have hcne : c ≠ c' := fun e => not_crosses_self _ (e ▸ h1 : Cross G.sidePos c c)
  have : Std.Symm S := ⟨fun x y h a b => (h b a).symm⟩
  refine List.Pairwise.forall (R := S) (hΛ.order.imp fun {x y} h a _ => ?_) hc hc' hcne h1 h2
  obtain ⟨e₁, e₂⟩ := h a
  nlinarith

end BandData.IsAdmissible

end Canon.Skein.BandModel
