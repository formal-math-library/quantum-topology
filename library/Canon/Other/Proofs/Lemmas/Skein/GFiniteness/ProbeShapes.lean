import Canon.Other.Proofs.Lemmas.Skein.GFiniteness.ProbePieces
import Canon.Other.Proofs.Lemmas.Skein.GFiniteness.StepLayoutParts

/-!
# The graphs of probes

In the charts of a graph the pieces of a mode of probes make up a closed ribbon graph: every end
lies at its place, in the coordinates of a port the sheet and the band agree.

## Main statements

* `Canon.Skein.ProbeBoxes.exists_flat`: the square at the place of an end is flat at the end in
  the chart of its strand.
-/

noncomputable section

open Set Function
open scoped Manifold ContDiff

namespace Canon.Skein

open RibbonExamples (Space)
open ProbeLayout

universe u v

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {N : Type*} [TopologicalSpace N] [ChartedSpace H N] [IsManifold I ∞ N]
  {o : ManifoldOrientation I N} {Vertex Edge : Type} {endPoint : Edge × Bool → Vertex}
  {low : Set N} {P : ProbeCharts o endPoint low}
  {κ : Type u} {Coupon : List (TangleEnd κ) → List (TangleEnd κ) → Type v}

namespace ProbeCharts

/-- Near a port the band of its edge is the sheet of its vertex. -/
lemma band_port (a : Edge × Bool) {u Y : ℝ} (hu : |u| ≤ 1 / 8) (hY : |Y| ≤ 1 / 5) :
    P.band a.1 !₂[u, portLevel a.2 + Y, 0] =
      P.sheet (endPoint a) !₂[(P.index a : ℕ) + u, (P.index a : ℕ) + Y, 0] := by
  have h := P.band_eq_sheet (endPoint a) (P.index a) u Y hu hY
  rwa [P.portAt_index a] at h

end ProbeCharts

namespace ProbeLayout

/-- A rectangle about the port at `(u, h)` is the same rectangle about any other point. -/
private lemma map_rectangle {l r b t w : ℝ} (a : CouponLabel κ Coupon) (hl : l < r) (hb : b < t)
    (p : ℝ × ℝ) :
    (rectangle l r b t w a hl hb).map p = !₂[l + (r - l) * p.1, b + (t - b) * p.2, w] := by
  ext i
  fin_cases i <;> simp [rectangle, FlatSquare.map, RibbonExamples.flatCoupon_apply]

/-- A rectangle carries its label. -/
private lemma label_rectangle {l r b t w : ℝ} (a : CouponLabel κ Coupon) (hl : l < r)
    (hb : b < t) : (rectangle l r b t w a hl hb).label = a := rfl

/-- A square between sides at given distances from the port. -/
private lemma exists_offset {a b c d : ℝ} {p : ℝ × ℝ} (hp : p ∈ Icc (0 : ℝ × ℝ) 1)
    (ha : |a| ≤ 1 / 16 := by norm_num [unit]) (hb : |b| ≤ 1 / 16 := by norm_num [unit])
    (hc : |c| ≤ 1 / 10 := by norm_num [unit]) (hd : |d| ≤ 1 / 10 := by norm_num [unit]) :
    |a + (b - a) * p.1| ≤ 1 / 16 ∧ |c + (d - c) * p.2| ≤ 1 / 10 := by
  obtain ⟨⟨h1, h2⟩, h3, h4⟩ := hp
  simp only [Prod.fst_zero, Prod.snd_zero, Prod.fst_one, Prod.snd_one] at h1 h2 h3 h4
  simp only [abs_le] at *
  refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> nlinarith

/-- The turn and the pass at a port, about any point. -/
lemma exists_map_port (s : Bool) (a : CouponLabel κ Coupon) {p : ℝ × ℝ}
    (hp : p ∈ Icc (0 : ℝ × ℝ) 1) :
    (∃ du dY : ℝ, |du| ≤ 1 / 16 ∧ |dY| ≤ 1 / 10 ∧
      ∀ u h, (turnSquare s u h a).map p = !₂[u + du, h + dY, 0]) ∧
    ∃ du dY : ℝ, |du| ≤ 1 / 16 ∧ |dY| ≤ 1 / 10 ∧
      ∀ u h, (passSquare s u h a).map p = !₂[u + du, h + dY, 0] := by
  cases s
  · constructor
    · obtain ⟨h₁, h₂⟩ := exists_offset (a := -4 * unit) (b := -unit) (c := -6 / 64)
        (d := -5 / 64) hp
      refine ⟨_, _, h₁, h₂, fun u h => ?_⟩
      simp only [turnSquare, cond_false, map_rectangle]
      ext i; fin_cases i <;> simp <;> ring
    · obtain ⟨h₁, h₂⟩ := exists_offset (a := unit) (b := 3 * unit) (c := -4 / 64)
        (d := -3 / 64) hp
      refine ⟨_, _, h₁, h₂, fun u h => ?_⟩
      simp only [passSquare, cond_false, map_rectangle]
      ext i; fin_cases i <;> simp <;> ring
  · constructor
    · obtain ⟨h₁, h₂⟩ := exists_offset (a := unit) (b := 4 * unit) (c := 5 / 64) (d := 6 / 64) hp
      refine ⟨_, _, h₁, h₂, fun u h => ?_⟩
      simp only [turnSquare, cond_true, map_rectangle]
      ext i; fin_cases i <;> simp <;> ring
    · obtain ⟨h₁, h₂⟩ := exists_offset (a := -3 * unit) (b := -unit) (c := 3 / 64)
        (d := 4 / 64) hp
      refine ⟨_, _, h₁, h₂, fun u h => ?_⟩
      simp only [passSquare, cond_true, map_rectangle]
      ext i; fin_cases i <;> simp <;> ring

/-- The ends of the arc of a low strand. -/
lemma point_lowArc {n : ℕ} (i : Fin n) (s : Bool) (x : κ) :
    (lowArc i s x).point ((lowArc i s x).endHeight true) = !₂[((i : ℕ) : ℝ), n + 2, 0] ∧
      (lowArc i s x).point ((lowArc i s x).endHeight false) =
        bif s then !₂[((i : ℕ) : ℝ) - 2 * unit, ((i : ℕ) : ℝ) + 4 / 64, 0]
        else !₂[((i : ℕ) : ℝ) - 3 * unit, ((i : ℕ) : ℝ) - 5 / 64, 0] := by
  have h : ((i : ℕ) : ℝ) + 1 ≤ n := by exact_mod_cast i.isLt
  cases s <;>
    simp [lowArc, StepStrand.point, StepStrand.endHeight, twoRamps] <;>
    refine ⟨?_, ?_⟩ <;>
    first
      | (rw [heightRamp_of_ge (by linarith) (by linarith),
          heightRamp_of_ge (by linarith) (by linarith)]; ring)
      | (rw [heightRamp_of_le (by linarith) (by linarith),
          heightRamp_of_le (by linarith) (by linarith)]; ring)

/-- The ends of the arc of a high strand. -/
lemma point_highArc {n : ℕ} (i : Fin n) (s : Bool) (y : κ) :
    (highArc i s y).point ((highArc i s y).endHeight false) = !₂[((i : ℕ) : ℝ), -2, 0] ∧
      (highArc i s y).point ((highArc i s y).endHeight true) =
        bif s then !₂[((i : ℕ) : ℝ) + 3 * unit, ((i : ℕ) : ℝ) + 5 / 64, 0]
        else !₂[((i : ℕ) : ℝ) + 2 * unit, ((i : ℕ) : ℝ) - 4 / 64, 0] := by
  have h : (0 : ℝ) ≤ (i : ℕ) := Nat.cast_nonneg _
  cases s <;>
    simp [highArc, StepStrand.point, StepStrand.endHeight, twoRamps] <;>
    refine ⟨?_, ?_⟩ <;>
    first
      | (rw [heightRamp_of_ge (by linarith) (by linarith),
          heightRamp_of_ge (by linarith) (by linarith)]; ring)
      | (rw [heightRamp_of_le (by linarith) (by linarith),
          heightRamp_of_le (by linarith) (by linarith)]; ring)

end ProbeLayout

namespace ProbeBoxes

variable (B : ProbeBoxes P κ Coupon)

/-- The square at the place of an end, in the chart of the strand of the end. -/
def flatSquare (q : ProbeStrand Edge × Bool) : FlatSquare κ Coupon :=
  match q.1, (B.place q).1 with
  | .arc _ _, .port a true =>
    turnSquare a.2 (P.index a : ℕ) (P.index a : ℕ) (B.portBox a).turnLabel
  | .arc _ _, .port a false =>
    passSquare a.2 (P.index a : ℕ) (P.index a : ℕ) (B.portBox a).passLabel
  | _, c => B.square c

/-- The ends of the strands of a band with a loop at their places. -/
private theorem point_loop (e : Edge) (k : Fin 9) (s : Bool) :
    (B.flatSquare (.loop e k, s)).map
        ((B.square (B.place (.loop e k, s)).1).label.portPoint (B.place (.loop e k, s)).2) =
      (B.strand (.loop e k)).point ((B.strand (.loop e k)).endHeight s) := by
  fin_cases k <;> cases s <;>
    simp [flatSquare, place, square, strand, portBox, PortBox.turnLabel, PortBox.passLabel,
      loopSquare, loopStrand, straight, backArc, frontArc, turnSquare, passSquare, map_rectangle,
          label_rectangle,
      StepStrand.vertical, portLevel, CouponLabel.portPoint, StepStrand.point,
      StepStrand.endHeight, twoRamps, unit] <;>
    norm_num [heightRamp_of_le, heightRamp_of_ge]

/-- The ends of the strands of a cut band at their places. -/
private theorem point_cut (a : Edge × Bool) (k : Fin 2) (s : Bool) :
    (B.flatSquare (.cut a k, s)).map
        ((B.square (B.place (.cut a k, s)).1).label.portPoint (B.place (.cut a k, s)).2) =
      (B.strand (.cut a k)).point ((B.strand (.cut a k)).endHeight s) := by
  obtain ⟨e, b⟩ := a
  fin_cases k <;> cases b <;> cases s <;>
    simp [flatSquare, place, square, strand, portBox, PortBox.turnLabel, PortBox.passLabel,
      PortBox.bandLabel, cutStrand, straight, turnSquare, passSquare, endSquare, map_rectangle,
          label_rectangle,
      StepStrand.vertical, portLevel, CouponLabel.portPoint, StepStrand.point,
      StepStrand.endHeight, unit] <;>
    norm_num

/-- The square at the place of an end is, in the chart of the strand, a flat square with the end at
that place. -/
theorem exists_flat (q : ProbeStrand Edge × Bool) :
    (∀ x ∈ Icc (0 : ℝ × ℝ) 1, P.squareChart (B.place q).1 ((B.square (B.place q).1).map x) =
      P.strandChart q.1 ((B.flatSquare q).map x)) ∧
    (B.flatSquare q).map ((B.square (B.place q).1).label.portPoint (B.place q).2) =
      (B.strand q.1).point ((B.strand q.1).endHeight q.2) := by
  have hport : ∀ (a : Edge × Bool) (l : CouponLabel κ Coupon), ∀ x ∈ Icc (0 : ℝ × ℝ) 1,
      P.band a.1 ((turnSquare a.2 0 (portLevel a.2) l).map x) =
        P.sheet (endPoint a) ((turnSquare a.2 (P.index a : ℕ) (P.index a : ℕ) l).map x) ∧
      P.band a.1 ((passSquare a.2 0 (portLevel a.2) l).map x) =
        P.sheet (endPoint a) ((passSquare a.2 (P.index a : ℕ) (P.index a : ℕ) l).map x) := by
    intro a l x hx
    obtain ⟨⟨du, dY, hu, hY, h⟩, du', dY', hu', hY', h'⟩ := exists_map_port a.2 l hx
    constructor
    · rw [h, h, zero_add]
      exact P.band_port a (hu.trans (by norm_num)) (hY.trans (by norm_num))
    · rw [h', h', zero_add]
      exact P.band_port a (hu'.trans (by norm_num)) (hY'.trans (by norm_num))
  rcases q with ⟨⟨a, l⟩ | ⟨e, k⟩ | ⟨a, k⟩, s⟩
  · have hcast : ∀ (f : Edge × Bool → TangleEnd κ),
        ((P.portLeg f a : ℕ) : ℝ) = (P.index a : ℕ) := fun f => by simp [ProbeCharts.portLeg]
    have hlen : (P.ends (endPoint a)).length = P.degree (endPoint a) := by
      simp [ProbeCharts.ends]
    have hi : ((P.index a : ℕ) : ℝ) + 1 ≤ P.degree (endPoint a) := by
      exact_mod_cast (P.index a).isLt
    have hi0 : (0 : ℝ) ≤ (P.index a : ℕ) := Nat.cast_nonneg _
    obtain ⟨e, b⟩ := a
    refine ⟨fun x hx => ?_, ?_⟩
    · cases l <;> cases b <;> cases s <;> first
        | rfl
        | exact (hport _ _ x hx).1
        | exact (hport _ _ x hx).2
    · obtain ⟨hl, hl'⟩ := point_lowArc (P.index (e, b)) b (B.lowColour e)
      obtain ⟨hh, hh'⟩ := point_highArc (P.index (e, b)) b (B.highColour e)
      cases l <;> cases b <;> cases s <;> simp only [cond_true, cond_false] at hl' hh' <;>
        simp [flatSquare, place, square, strand, hl, hl', hh, hh', portBox, PortBox.turnLabel,
          PortBox.passLabel, lowSquare, highSquare, turnSquare, passSquare, map_rectangle,
              label_rectangle,
          CouponLabel.portPoint, hcast, hlen, unit] <;>
        field_simp <;> ring
  · refine ⟨fun x _ => by fin_cases k <;> cases s <;> rfl, ?_⟩
    exact B.point_loop e k s
  · refine ⟨fun x _ => ?_, B.point_cut a k s⟩
    obtain ⟨e, b⟩ := a
    fin_cases k <;> cases b <;> cases s <;> rfl

end ProbeBoxes

end Canon.Skein

end
