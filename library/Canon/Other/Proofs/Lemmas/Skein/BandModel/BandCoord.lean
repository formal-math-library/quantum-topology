import Canon.Other.Proofs.Lemmas.Skein.BandModel.Layout

/-!
# Band coordinates of a square near a side

Near a side by which a band leaves it, a square is read in the coordinates of that band. A chord of
an admissible layout that returns to the side from which it starts stays there, in a short piece
of the band across the places of its two strands.
-/

noncomputable section

open Set Real Canon.ChordCalculus
open scoped ContDiff Manifold

namespace Canon.Skein.BandModel

/-- Turning back undoes a quarter turn. -/
lemma quarterTurn_neg_quarterTurn (k : Fin 4) (p : Plane) :
    quarterTurn (-k) (quarterTurn k p) = p := by
  ext i; fin_cases k <;> fin_cases i <;> simp [quarterTurn]

/-- Turning undoes a quarter turn back. -/
lemma quarterTurn_quarterTurn_neg (k : Fin 4) (p : Plane) :
    quarterTurn k (quarterTurn (-k) p) = p := by
  ext i; fin_cases k <;> fin_cases i <;> simp [quarterTurn]

/-- A quarter turn is continuous. -/
lemma continuous_quarterTurn (k : Fin 4) : Continuous (quarterTurn k) := by
  rw [funext (quarterTurn_eq k)]
  fun_prop

namespace BandData

variable {F : Type*} (G : BandData F)

/-- The coordinates in the band of a point of the chart of the square near the side `s`: the
inverse of the port map at that side. -/
def bandCoord (s : Fin G.numEdges × Bool) (x : Plane) : Plane :=
  let z := quarterTurn (-G.sideDir s) x
  bif s.2 then !₂[G.length s.1 + 1 - z 0, -(z 1) / G.width] else !₂[z 0 - 1, z 1 / G.width]

/-- The band coordinates depend continuously on the point. -/
lemma continuous_bandCoord (s : Fin G.numEdges × Bool) : Continuous (G.bandCoord s) := by
  have h := continuous_quarterTurn (-G.sideDir s)
  unfold bandCoord
  rcases s with ⟨e, _ | _⟩ <;> simp only [cond_false, cond_true] <;> fun_prop

end BandData

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {F : Type*} [TopologicalSpace F] [ChartedSpace H F] [IsManifold I ∞ F]
  {o : ManifoldOrientation I F} {G : BandData F} {Λ : Layout (Fin G.numEdges)}
  {l : List (Port (Fin G.numEdges) × Port (Fin G.numEdges))}

open BandData

/-- A point of the square chart near a side is the point of the band with its band coordinates. -/
lemma IsBandGraph.disc_eq_band_bandCoord (hG : IsBandGraph o G) (s : Fin G.numEdges × Bool)
    {x : Plane} (h₀ : |quarterTurn (-G.sideDir s) x 0 - 1| < 1 / 2)
    (h₁ : |quarterTurn (-G.sideDir s) x 1| < G.width) :
    G.bandCoord s x ∈ bandBox (G.length s.1) ∧
      G.disc (G.sideSquare s) x = G.band s.1 (G.bandCoord s x) := by
  have hw := hG.width_pos
  obtain ⟨a₁, a₂⟩ := abs_lt.1 h₀
  have hlen := hG.one_le_length s.1
  have hm : G.bandCoord s x ∈ bandBox (G.length s.1) := by
    have h₁' : |quarterTurn (-G.sideDir s) x 1 / G.width| < 1 := by
      rw [abs_div, abs_of_pos hw, div_lt_one hw]
      exact h₁
    rcases s with ⟨e, _ | _⟩ <;> simp only [bandCoord, cond_false, cond_true] at hlen ⊢ <;>
      refine ⟨?_, ?_, ?_⟩ <;>
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, neg_div, abs_neg] <;>
      linarith
  refine ⟨hm, ?_⟩
  rcases s with ⟨e, _ | _⟩
  · rw [hG.band_start e _ hm (by simp [bandCoord]; linarith)]
    congr 1
    rw [← quarterTurn_quarterTurn_neg (G.sideDir (e, false)) x]
    simp only [outPort, bandCoord, cond_false, quarterTurn_neg_quarterTurn, BandData.sideDir]
    congr 1
    ext i; fin_cases i <;> simp [mul_div_cancel₀ _ hw.ne']
  · rw [hG.band_end e _ hm (by simp [bandCoord]; linarith)]
    congr 1
    rw [← quarterTurn_quarterTurn_neg (G.sideDir (e, true)) x]
    simp only [inPort, bandCoord, cond_true, quarterTurn_neg_quarterTurn, BandData.sideDir]
    congr 1
    ext i; fin_cases i <;> simp [mul_div_cancel₀ _ hw.ne', ← sub_add]

namespace BandData.IsAdmissible

variable (hΛ : G.IsAdmissible Λ l) (hl : IsState (fun s => (G.sideSquare s : ℕ)) l)
include hΛ hl

/-- In the turned frame of the common side, a point of a chord between two ports of one side is on
the segment between them or as near to one of them as the speed there. -/
lemma quarterTurn_chordCurve_cases (hG : IsBandGraph o G) {p : Port (Fin G.numEdges)}
    (hp : p ∈ ends l) (hside : side (mate l p) = side p) {τ : ℝ} (hτ : τ ∈ Icc (0 : ℝ) 1) :
    let q := mate l p
    let z := quarterTurn (-G.sideDir (side p)) (G.chordCurve Λ p q τ)
    let c := fun u => circleWidth (G.portHeight Λ u)
    let y := fun u => G.portHeight Λ u
    (∃ s ∈ Icc (0 : ℝ) 1, z 0 = c p + s * (c q - c p) ∧ z 1 = y p + s * (y q - y p)) ∨
      ∃ u, (u = p ∨ u = q) ∧ |z 0 - c u| ≤ G.speed Λ l u ∧ |z 1 - y u| ≤ G.speed Λ l u := by
  intro q z c y
  obtain ⟨hq, -, -, -⟩ := hl.mate_spec hp
  set k := -G.sideDir (side p)
  have hturn : ∀ u, (u = p ∨ u = q) → quarterTurn k (G.foot Λ u) = !₂[c u, y u] := by
    rintro u (rfl | rfl)
    · simp only [k, foot, footPoint, quarterTurn_neg_quarterTurn, c, y]
    · simp only [k, ← hside, foot, footPoint, quarterTurn_neg_quarterTurn, c, y, q]
  have hball : ∀ x u, (u = p ∨ u = q) → ‖x - G.foot Λ u‖ ≤ G.speed Λ l u →
      |quarterTurn k x 0 - c u| ≤ G.speed Λ l u ∧ |quarterTurn k x 1 - y u| ≤ G.speed Λ l u := by
    intro x u hu hx
    have hv : ‖quarterTurn k x - !₂[c u, y u]‖ ≤ G.speed Λ l u := by
      rw [← hturn u hu, sub_eq_add_neg, ← neg_one_smul ℝ (quarterTurn k (G.foot Λ u)),
        ← quarterTurn_add_smul, norm_quarterTurn, neg_one_smul, ← sub_eq_add_neg]
      exact hx
    exact ⟨by simpa using (PiLp.norm_apply_le (p := 2) _ (0 : Fin 2)).trans hv,
      by simpa using (PiLp.norm_apply_le (p := 2) _ (1 : Fin 2)).trans hv⟩
  rcases hτ.2.lt_or_eq with h1 | rfl
  · rcases hΛ.chordCurve_cases hl hG hp ⟨hτ.1, h1⟩ with ⟨s, hs, h⟩ | ⟨-, u, hu, h, -⟩
    · refine .inl ⟨s, hs, ?_⟩
      have hz : z = quarterTurn k (G.foot Λ p + s • G.foot Λ q + (-s) • G.foot Λ p) := by
        simp only [z, q, k, h]
        congr 1
        module
      rw [hz, quarterTurn_add_smul, quarterTurn_add_smul, hturn p (.inl rfl), hturn q (.inr rfl)]
      constructor <;> simp <;> ring
    · exact .inr ⟨u, hu, hball _ u hu h⟩
  · refine .inr ⟨q, .inr rfl, hball _ q (.inr rfl) (le_of_eq ?_)⟩
    have h := chordCurve_start hΛ hl hq (t := 0) (by norm_num)
    rw [G.chordCurve_mate hl hp, sub_zero] at h
    show ‖G.chordCurve Λ p q 1 - _‖ = _
    rw [h, add_sub_cancel_left, norm_smul, outward, norm_sideVec, mul_one, mul_one,
      Real.norm_of_nonneg (hΛ.speed_mem hl hG hq).1.le]

/-- In the turned frame of the common side, a chord between two ports of one side stays in a short
box about them. -/
lemma quarterTurn_chordCurve_mem (hG : IsBandGraph o G) {p : Port (Fin G.numEdges)}
    (hp : p ∈ ends l) (hside : side (mate l p) = side p) {τ : ℝ} (hτ : τ ∈ Icc (0 : ℝ) 1) :
    let q := mate l p
    let z := quarterTurn (-G.sideDir (side p)) (G.chordCurve Λ p q τ)
    z 0 ∈ Icc (13 / 20) (4 / 5 : ℝ) ∧
      z 1 ∈ Icc (min (G.portHeight Λ p - 2 * Λ.radius p) (G.portHeight Λ q - 2 * Λ.radius q))
        (max (G.portHeight Λ p + 2 * Λ.radius p) (G.portHeight Λ q + 2 * Λ.radius q)) := by
  intro q z
  obtain ⟨hq, -, -, -⟩ := hl.mate_spec hp
  have hcp := circleWidth_mem (hΛ.abs_portHeight_le hG hp)
  have hcq := circleWidth_mem (hΛ.abs_portHeight_le hG hq)
  have := hΛ.radius_pos p hp
  have := hΛ.radius_pos q hq
  simp only [mem_Icc, min_le_iff, le_max_iff]
  rcases hΛ.quarterTurn_chordCurve_cases hl hG hp hside hτ with
    ⟨s, ⟨s₀, s₁⟩, e₀, e₁⟩ | ⟨u, hu, h₀, h₁⟩
  · refine ⟨⟨by nlinarith [hcp.1, hcq.1], by nlinarith [hcp.2, hcq.2]⟩, ?_, ?_⟩ <;>
      rcases le_total (G.portHeight Λ p) (G.portHeight Λ q) with h | h <;>
      first
        | (left; nlinarith)
        | (right; nlinarith)
  · have hum : u ∈ ends l := by rcases hu with rfl | rfl <;> assumption
    have := (hΛ.speed_mem hl hG hum).2
    have := hΛ.radius_le u hum
    have := hΛ.radius_pos u hum
    have h₀ := abs_le.1 h₀
    have h₁ := abs_le.1 h₁
    have hc := circleWidth_mem (hΛ.abs_portHeight_le hG hum)
    refine ⟨⟨by linarith [hc.1], by linarith [hc.2]⟩, ?_, ?_⟩ <;> rcases hu with rfl | rfl <;>
      first
        | (left; linarith)
        | (right; linarith)

/-- A chord between two ports of one side lies in their band: beyond the end of the band at that
side, and across it between the places of the two strands, up to twice the radii of the turns. -/
theorem bandCoord_chordCurve (hG : IsBandGraph o G) {p : Port (Fin G.numEdges)}
    (hp : p ∈ ends l) (hside : side (mate l p) = side p) {τ : ℝ} (hτ : τ ∈ Icc (0 : ℝ) 1) :
    let q := mate l p
    let x := G.bandCoord (side p) (G.chordCurve Λ p q τ)
    x ∈ bandBox (G.length p.1.1) ∧
      G.disc (G.sideSquare (side p)) (G.chordCurve Λ p q τ) = G.band p.1.1 x ∧
      (if p.2 then G.length p.1.1 + 1 / 5 ≤ x 0 else x 0 ≤ -(1 / 5)) ∧
      G.width * x 1 ∈ Icc (min (G.width * Λ.pos p.1 - 2 * Λ.radius p)
          (G.width * Λ.pos q.1 - 2 * Λ.radius q))
        (max (G.width * Λ.pos p.1 + 2 * Λ.radius p)
          (G.width * Λ.pos q.1 + 2 * Λ.radius q)) := by
  intro q x
  obtain ⟨hq, -, hne, -⟩ := hl.mate_spec hp
  obtain ⟨h0, h1⟩ := hΛ.quarterTurn_chordCurve_mem hl hG hp hside hτ
  have hsep := hΛ.lt_abs_sub_portHeight hp hq hne.symm hside.symm
  have hhalf : ∀ u ∈ ends l, |G.portHeight Λ u| ≤ G.width / 2 := fun u hu => by
    have : |G.width * Λ.pos u.1| ≤ G.width / 2 := by
      rw [abs_mul, abs_of_pos hG.width_pos]
      nlinarith [hG.width_pos, hΛ.pos_le u hu]
    rcases u with ⟨r, _ | _⟩ <;> simpa [portHeight] using this
  have hp2 := abs_le.1 (hhalf p hp)
  have hq2 := abs_le.1 (hhalf q hq)
  have hrp := hΛ.radius_pos p hp
  have hrq := hΛ.radius_pos q hq
  have hbound := hsep.trans_le (abs_sub _ _)
  rw [mem_Icc, min_le_iff, le_max_iff] at h1
  have hz1 : |quarterTurn (-G.sideDir (side p)) (G.chordCurve Λ p q τ) 1| < G.width := by
    have := hhalf p hp
    have := hhalf q hq
    rw [abs_lt]
    constructor
    · rcases h1.1 with h | h <;> linarith
    · rcases h1.2 with h | h <;> linarith
  obtain ⟨hm, he⟩ := hG.disc_eq_band_bandCoord (side p) (x := G.chordCurve Λ p q τ)
    (abs_lt.2 ⟨by linarith [h0.1], by linarith [h0.2]⟩) hz1
  refine ⟨hm, he, ?_, ?_⟩
  · obtain ⟨r, b⟩ := p
    cases b <;> simp [x, bandCoord, side] at h0 ⊢ <;> linarith [h0.1, h0.2]
  · have hw := hG.width_pos.ne'
    have hb : (mate l p).2 = p.2 := (Prod.mk.inj hside).2
    obtain ⟨r, b⟩ := p
    rw [mem_Icc, min_le_iff, le_max_iff]
    cases b <;> simp [x, bandCoord, side, portHeight, hb, mul_div_cancel₀ _ hw] at h1 ⊢ <;>
      obtain ⟨h1, h2⟩ := h1
    · exact ⟨h1, h2⟩
    · exact ⟨h2.imp (fun h => by linarith) fun h => by linarith,
        h1.imp (fun h => by linarith) fun h => by linarith⟩

end BandData.IsAdmissible

end Canon.Skein.BandModel
