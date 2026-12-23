import Canon.Other.Proofs.Lemmas.Skein.GFiniteness.ProbeGraphs
import Canon.Other.Proofs.Lemmas.Skein.GFiniteness.ScaledCube

/-!
# Probes in the box of a band

In a box around the middle of a band only the pieces of that band appear, those with the loop or
the two ends of the cut band. Outside it, the pictures with the edge cut and with the loop around
it agree: there the strands of the band are straight.

## Main definitions

* `Canon.Skein.bandBox`: the box.
* `Canon.Skein.ProbeBoxes.picture`: the picture of a mode.

## Main statements

* `Canon.Skein.ProbeBoxes.restrict_picture_loop`, `restrict_picture_cut`,
  `restrict_picture_compl`: the pictures inside and outside the box.
* `Canon.Skein.ProbeBoxes.graphAgreesWith_band`: graphs of modes in relations in the box.
-/

noncomputable section

open Set Function
open scoped Manifold ContDiff
open CategoryTheory

namespace Canon.Skein

open RibbonExamples (Space)
open ProbeLayout

universe u v

/-- The factors that take the cube to the box of a band. -/
def bandScale : Fin 3 → ℝ := ![1 / 16, 4 - 1 / 64, 2]

/-- The factors are positive. -/
lemma bandScale_pos (i : Fin 3) : 0 < bandScale i := by
  fin_cases i <;> norm_num [bandScale]

/-- The box of a band. -/
def bandBox : Set Space := {p | |p 0| ≤ 1 / 16 ∧ |p 1| ≤ 4 - 1 / 64 ∧ |p 2| ≤ 2}

/-- The box is the scaled closed cube. -/
lemma image_axisAffine_bandScale : axisAffine bandScale 0 '' closedBox = bandBox := by
  rw [image_axisAffine_closedBox bandScale_pos]
  ext p
  simp [bandBox, bandScale, Fin.forall_fin_succ]

/-- The box lies in the room of its band, near the middle line. -/
lemma mem_bandRoom_of_mem_bandBox {p : Space} (hp : p ∈ bandBox) :
    p ∈ bandRoom ∧ |p 0| ≤ 1 / 16 := by
  obtain ⟨h0, h1, h2⟩ := hp
  exact ⟨⟨by linarith, by linarith, h2⟩, h0⟩

variable {κ : Type u}

/-- A straight strand has a constant place and no slope. -/
private lemma slope_straight {S : StepStrand κ} {c : ℝ} (h : ∀ t, S.x t = c ∧ S.w t = 0) (t : ℝ) :
    S.point t = !₂[c, t, 0] ∧ S.slope t = !₂[0, 1, 0] := by
  have hx : S.x = fun _ => c := funext fun t => (h t).1
  have hw : S.w = fun _ => 0 := funext fun t => (h t).2
  simp [StepStrand.point, StepStrand.slope, hx, hw]

/-- A strand of a band with the loop is inside the box, or a straight end strand far from the
middle. -/
private lemma loopStrand_outside (x y w : κ) (k : Fin 9) {t : ℝ}
    (ht : t ∈ Icc (loopStrand x y w k).lo (loopStrand x y w k).hi)
    (hout : (loopStrand x y w k).point t ∉ bandBox) :
    (k = 0 ∧ t ≤ -4 + 1 / 64) ∨ (k = 2 ∧ 4 - 1 / 64 ≤ t) ∨ (k = 3 ∧ t ≤ -4 + 1 / 64) ∨
      (k = 5 ∧ 4 - 1 / 64 ≤ t) := by
  rw [loopStrand_lo, loopStrand_hi] at ht
  have hu : unit = 1 / 128 := rfl
  by_contra hk
  refine hout ?_
  show |(loopStrand x y w k).x t| ≤ 1 / 16 ∧ |t| ≤ 4 - 1 / 64 ∧ |(loopStrand x y w k).w t| ≤ 2
  by_cases h6 : k = 6
  · subst h6
    obtain ⟨⟨⟨a, b⟩, c, d⟩, -⟩ := backArc_facts w t
    obtain ⟨t1, t2⟩ := ht
    simp only [Matrix.cons_val] at t1 t2
    change |(backArc w).x t| ≤ _ ∧ _ ∧ |(backArc w).w t| ≤ _
    simp only [abs_le]
    exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩, by linarith, by linarith⟩
  by_cases h7 : k = 7
  · subst h7
    obtain ⟨⟨⟨a, b⟩, -, d⟩, -⟩ := frontArc_facts w t
    have c : -1 ≤ (frontArc w).w t := by
      obtain ⟨h1, h2⟩ := heightRamp_mem (7 / 100) (3 / 25) t
      obtain ⟨h3, h4⟩ := heightRamp_mem (3 / 5) (16 / 25) t
      simp only [frontArc, twoRamps]
      rcases le_or_gt t (3 / 5) with h | h
      · rw [heightRamp_of_le (by norm_num) h]; linarith
      · rw [heightRamp_of_ge (a := 7 / 100) (by norm_num) (by linarith)]; linarith
    obtain ⟨t1, t2⟩ := ht
    simp only [Matrix.cons_val] at t1 t2
    change |(frontArc w).x t| ≤ _ ∧ _ ∧ |(frontArc w).w t| ≤ _
    simp only [abs_le]
    exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩, by linarith, by linarith⟩
  obtain ⟨a, b⟩ := loopStrand_straight x y w h6 h7 t
  rw [a, b]
  obtain ⟨t1, t2⟩ := ht
  fin_cases k <;> simp [hu, abs_le] at t1 t2 h6 h7 hk ⊢ <;> norm_num at hk ⊢ <;> constructor <;>
    linarith

/-- The squares of a band with the loop are inside the box. -/
private lemma loopSquare_mem_bandBox {Coupon : List (TangleEnd κ) → List (TangleEnd κ) → Type v}
    {x y w : κ} (B : BandBoxes Coupon x y w) (k : Fin 7) (p : Icc (0 : ℝ × ℝ) 1) :
    (loopSquare B k).map p ∈ bandBox := by
  obtain ⟨⟨a, b⟩, ⟨c, d⟩, e⟩ := loopSquare_mem x y w B k p
  have hu : unit = 1 / 128 := rfl
  simp only [bandBox, mem_ofPred_eq, e, abs_le]
  fin_cases k <;> simp [hu] at a b c d ⊢ <;> norm_num at a b c d ⊢ <;>
    exact ⟨⟨by linarith, by linarith⟩, by linarith, by linarith⟩

/-- The ends of a cut band are inside the box. -/
private lemma endSquare_mem_bandBox {Coupon : List (TangleEnd κ) → List (TangleEnd κ) → Type v}
    (s : Bool) (a : CouponLabel κ Coupon) (p : Icc (0 : ℝ × ℝ) 1) :
    (endSquare s 0 (portLevel s) a).map p ∈ bandBox := by
  have h : endSquare s 0 (portLevel s) a = portSquare s 0 (portLevel s) 2 a := rfl
  obtain ⟨⟨a, b⟩, ⟨c, d⟩, e⟩ := portSquare_mem s 0 (portLevel s) 2 a p
  have hu : unit = 1 / 128 := rfl
  rw [h]
  simp only [bandBox, mem_ofPred_eq, e, abs_le]
  cases s <;> simp [hu, portLevel] at a b c d ⊢ <;> norm_num at a b c d ⊢ <;>
    exact ⟨⟨by linarith, by linarith⟩, by linarith, by linarith⟩

/-- The turns and the passes at the ports of a band are outside the box. -/
private lemma portSquare_notMem_bandBox {Coupon : List (TangleEnd κ) → List (TangleEnd κ) → Type v}
    (s : Bool) {k : Fin 3} (hk : k ≠ 2) (a : CouponLabel κ Coupon) (p : Icc (0 : ℝ × ℝ) 1) :
    (portSquare s 0 (portLevel s) k a).map p ∉ bandBox := by
  rintro ⟨-, h, -⟩
  obtain ⟨-, ⟨c, d⟩, -⟩ := portSquare_mem s 0 (portLevel s) k a p
  rw [abs_le] at h
  fin_cases k <;> cases s <;> simp [portLevel] at hk h c d <;> linarith [h.1, h.2]

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {N : Type*} [TopologicalSpace N] [ChartedSpace H N] [IsManifold I ∞ N]
  {o : ManifoldOrientation I N} {Vertex Edge : Type} {endPoint : Edge × Bool → Vertex}
  {low : Set N} {P : ProbeCharts o endPoint low}
  {Coupon : List (TangleEnd κ) → List (TangleEnd κ) → Type v}

/-- A strand drawn in the band of an edge. -/
def ProbeStrand.InBand (e : Edge) : ProbeStrand Edge → Prop
  | .arc _ _ => False
  | .loop e' _ => e' = e
  | .cut a _ => a.1 = e

/-- A square drawn in the box of the band of an edge. -/
def ProbeSquare.InBand (e : Edge) : ProbeSquare Vertex Edge → Prop
  | .loop e' _ => e' = e
  | .close a => a.1 = e
  | _ => False

namespace ProbeBoxes

variable (B : ProbeBoxes P κ Coupon)

/-- The picture of a mode. -/
def picture (m : ProbeMode endPoint) : RibbonPicture κ Coupon I N :=
  layoutPicture (fun i : {i // m.HasStrand i} => P.strandChart i.1) (fun i => B.strand i.1)
    (fun c : {c // m.HasSquare c} => P.squareChart c.1) fun c => B.square c.1

/-- An arc near its port in the coordinates of the band is outside the box. -/
private lemma zone_notMem_bandBox (a : Edge × Bool) (l : Bool) {y u Y : ℝ}
    (hy : y ∈ Icc (B.strand (.arc a l)).lo (B.strand (.arc a l)).hi) (hY : |Y| ≤ 1 / 5)
    (he : (B.strand (.arc a l)).point y = !₂[(P.index a : ℕ) + u, (P.index a : ℕ) + Y, 0]) :
    zonePoint a.2 u Y ∉ bandBox := by
  have hx : (B.strand (.arc a l)).x y = (P.index a : ℕ) + u := congrArg (fun z : Space => z 0) he
  have ht : y = (P.index a : ℕ) + Y := congrArg (fun z : Space => z 1) he
  have hu : unit = 1 / 128 := rfl
  obtain ⟨hY1, hY2⟩ := abs_le.1 hY
  rintro ⟨h0, h1, -⟩
  simp only [zonePoint, PiLp.toLp_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    abs_le] at h0 h1
  cases l
  · change (highArc _ _ _).x y = _ at hx
    change y ∈ Icc (highArc _ _ _).lo (highArc _ _ _).hi at hy
    have hi : (0 : ℝ) ≤ (P.index a : ℕ) := Nat.cast_nonneg _
    have h3 := (highArc_x (P.index a) a.2 (B.highColour a.1) y).2.2.1
    rw [(highArc_data (P.index a) a.2 (B.highColour a.1)).2.1] at hy
    rcases Bool.eq_false_or_eq_true a.2 with hs | hs <;>
      simp [hs, portLevel] at h1 h3 hy hx <;>
      linarith [h3 (by linarith) (by linarith)]
  · change (lowArc _ _ _).x y = _ at hx
    change y ∈ Icc (lowArc _ _ _).lo (lowArc _ _ _).hi at hy
    have hn := port_succ_le (P.index a)
    have h3 := (lowArc_x (P.index a) a.2 (B.lowColour a.1) y).2.2.1
    rw [(lowArc_data (P.index a) a.2 (B.lowColour a.1)).1] at hy
    rcases Bool.eq_false_or_eq_true a.2 with hs | hs <;>
      simp [hs, portLevel] at h1 h3 hy hx <;>
      linarith [h3 (by linarith) (by linarith)]

/-- Only the strands of a band meet its box. -/
theorem strand_notMem_band {e : Edge} {i : ProbeStrand Edge} (hi : ¬i.InBand e) {y : ℝ}
    (hy : y ∈ Icc (B.strand i).lo (B.strand i).hi) :
    P.strandChart i ((B.strand i).point y) ∉ P.band e '' bandBox := by
  rintro ⟨q, hq, he⟩
  rcases i with ⟨a, l⟩ | ⟨e', k⟩ | ⟨a, k⟩
  · exact B.arc_ne_band a l hy (mem_bandRoom_of_mem_bandBox hq)
      (fun _ u Y _ hY hp hqz => B.zone_notMem_bandBox a l hy hY hp (hqz ▸ hq)) he.symm
  all_goals exact hi (P.band_inj (mem_bandRoom_of_mem_bandBox hq).1
    (B.strand_mem_bandRoom (by simp) hy).1 he).1.symm

/-- Only the squares of the middle of a band meet its box. -/
theorem square_notMem_band {e : Edge} {c : ProbeSquare Vertex Edge} (hc : ¬c.InBand e) {p : ℝ × ℝ}
    (hp : p ∈ Icc (0 : ℝ × ℝ) 1) :
    P.squareChart c ((B.square c).map p) ∉ P.band e '' bandBox := by
  rintro ⟨q, hq, he⟩
  rcases c with ⟨v, l⟩ | ⟨a, t⟩ | ⟨e', k⟩ | a
  · exact B.frame_ne_band v l hp (mem_bandRoom_of_mem_bandBox hq) he
  · obtain ⟨-, h⟩ := P.band_inj (mem_bandRoom_of_mem_bandBox hq).1
      (B.square_mem_bandRoom (c := .port a t) (by simp) hp).1 he
    obtain ⟨k, L, hk, -, hL⟩ := (B.square_port_eq a).1 t
    rw [h, hL] at hq
    exact portSquare_notMem_bandBox a.2 hk L ⟨p, hp⟩ hq
  all_goals exact hc (P.band_inj (mem_bandRoom_of_mem_bandBox hq).1
    (B.square_mem_bandRoom (by simp) hp).1 he).1.symm

/-- Each square lies inside the box of a band or off it. -/
theorem square_mem_or_notMem_band (e : Edge) (c : ProbeSquare Vertex Edge) {p q : ℝ × ℝ}
    (hp : p ∈ Icc (0 : ℝ × ℝ) 1) (hq : q ∈ Icc (0 : ℝ × ℝ) 1)
    (h : P.squareChart c ((B.square c).map p) ∈ P.band e '' bandBox) :
    P.squareChart c ((B.square c).map q) ∈ P.band e '' bandBox := by
  by_cases hc : c.InBand e
  · rcases c with ⟨v, l⟩ | ⟨a, t⟩ | ⟨e', k⟩ | ⟨e', s⟩ <;> simp only [ProbeSquare.InBand] at hc
    · subst hc
      exact ⟨_, loopSquare_mem_bandBox (B.band e') k ⟨q, hq⟩, rfl⟩
    · subst hc
      exact ⟨_, endSquare_mem_bandBox s _ ⟨q, hq⟩, rfl⟩
  · exact absurd h (B.square_notMem_band hc hp)

variable {e : Edge} {m : ProbeMode endPoint}

/-- The picture with the loop inside the box of its band. -/
theorem restrict_picture_loop (he : e ∉ m.cut) :
    (B.picture m).restrict (P.band e '' bandBox) = ((stepPicture
      (loopStrand (B.lowColour e) (B.highColour e) (B.loopColour e))
      (loopSquare (B.band e))).restrict bandBox).map (P.band e) := by
  rw [← restrict_layoutPicture_image (P.isPositiveEmbedding_band e).1.injective bandBox]
  refine restrict_layoutPicture_eq ?_ ?_ ?_ ?_
  · rintro ⟨i, hi⟩ y hy hU
    have hb : i.InBand e := by_contra fun h => B.strand_notMem_band h hy hU
    rcases i with ⟨a, l⟩ | ⟨e', k⟩ | ⟨a, k⟩ <;> simp only [ProbeStrand.InBand] at hb
    · subst hb
      exact ⟨k, rfl, rfl, rfl, hy, rfl, rfl⟩
    · exact absurd hi.1 (hb ▸ he)
  · intro k y hy _
    exact ⟨⟨.loop e k, he⟩, rfl, rfl, rfl, hy, rfl, rfl⟩
  · rintro ⟨c, hc⟩ ⟨p, hU⟩
    have hb : c.InBand e := by_contra fun h => B.square_notMem_band h p.2 hU
    rcases c with ⟨v, l⟩ | ⟨a, t⟩ | ⟨e', k⟩ | a <;> simp only [ProbeSquare.InBand] at hb
    · subst hb
      exact ⟨k, rfl, fun _ => rfl⟩
    · exact absurd hc.1 (hb ▸ he)
  · rintro k -
    exact ⟨⟨.loop e k, he⟩, rfl, fun _ => rfl⟩

/-- The picture with the cut inside the box of its band. -/
theorem restrict_picture_cut (he : e ∈ m.cut) (hp : ∀ s, endPoint (e, s) ∈ m.present) :
    (B.picture m).restrict (P.band e '' bandBox) = ((stepPicture
      (fun i : Bool × Fin 2 => cutStrand i.1 0 (portLevel i.1) (B.lowColour e) (B.highColour e) i.2)
      (fun s => endSquare s 0 (portLevel s) (B.portBox (e, s)).bandLabel)).restrict bandBox).map
        (P.band e) := by
  rw [← restrict_layoutPicture_image (P.isPositiveEmbedding_band e).1.injective bandBox]
  refine restrict_layoutPicture_eq ?_ ?_ ?_ ?_
  · rintro ⟨i, hi⟩ y hy hU
    have hb : i.InBand e := by_contra fun h => B.strand_notMem_band h hy hU
    rcases i with ⟨a, l⟩ | ⟨e', k⟩ | ⟨⟨e', s⟩, k⟩ <;> simp only [ProbeStrand.InBand] at hb
    · exact absurd (hb ▸ he) hi
    · subst hb
      exact ⟨(s, k), rfl, rfl, rfl, hy, rfl, rfl⟩
  · rintro ⟨s, k⟩ y hy _
    exact ⟨⟨.cut (e, s) k, he, hp s⟩, rfl, rfl, rfl, hy, rfl, rfl⟩
  · rintro ⟨c, hc⟩ ⟨p, hU⟩
    have hb : c.InBand e := by_contra fun h => B.square_notMem_band h p.2 hU
    rcases c with ⟨v, l⟩ | ⟨a, t⟩ | ⟨e', k⟩ | ⟨e', s⟩ <;> simp only [ProbeSquare.InBand] at hb
    · exact absurd (hb ▸ he) hc
    · subst hb
      exact ⟨s, rfl, fun _ => rfl⟩
  · rintro s -
    exact ⟨⟨.close (e, s), he, hp s⟩, rfl, fun _ => rfl⟩

/-- Outside the box of a band the picture with the loop and that with the cut agree when the other
pieces do. -/
theorem restrict_picture_compl {B₀ : ProbeBoxes P κ Coupon} {m₀ : ProbeMode endPoint}
    (he : e ∉ m.cut) (he₀ : e ∈ m₀.cut) (hp : ∀ s, endPoint (e, s) ∈ m₀.present)
    (hcol : B₀.lowColour e = B.lowColour e ∧ B₀.highColour e = B.highColour e)
    (hmS : ∀ i : ProbeStrand Edge, ¬i.InBand e → (m.HasStrand i ↔ m₀.HasStrand i))
    (hmQ : ∀ c : ProbeSquare Vertex Edge, ¬c.InBand e → (m.HasSquare c ↔ m₀.HasSquare c))
    (hS : ∀ i : ProbeStrand Edge, ¬i.InBand e → m.HasStrand i → B.strand i = B₀.strand i)
    (hQ : ∀ c : ProbeSquare Vertex Edge, ¬c.InBand e → m.HasSquare c → B.square c = B₀.square c) :
    (B.picture m).restrict (P.band e '' bandBox)ᶜ =
      (B₀.picture m₀).restrict (P.band e '' bandBox)ᶜ := by
  have hinj := (P.isPositiveEmbedding_band e).1.injective
  have hloop : ∀ k : Fin 9, ∀ y ∈ Icc (B.strand (.loop e k)).lo (B.strand (.loop e k)).hi,
      P.band e ((B.strand (.loop e k)).point y) ∈ (P.band e '' bandBox)ᶜ →
      ∃ s k', (B₀.strand (.cut (e, s) k')).tip = (B.strand (.loop e k)).tip ∧
        (B₀.strand (.cut (e, s) k')).width = (B.strand (.loop e k)).width ∧
        y ∈ Icc (B₀.strand (.cut (e, s) k')).lo (B₀.strand (.cut (e, s) k')).hi ∧
        (B₀.strand (.cut (e, s) k')).point y = (B.strand (.loop e k)).point y ∧
        (B₀.strand (.cut (e, s) k')).slope y = (B.strand (.loop e k)).slope y := by
    intro k y hy hout
    have h := loopStrand_outside (B.lowColour e) (B.highColour e) (B.loopColour e) k hy
      fun h => hout ⟨_, h, rfl⟩
    simp only [strand] at hy ⊢
    rw [loopStrand_lo, loopStrand_hi, mem_Icc] at hy
    rcases h with ⟨rfl, h⟩ | ⟨rfl, h⟩ | ⟨rfl, h⟩ | ⟨rfl, h⟩
    · refine ⟨false, 0, ?_⟩
      simp [cutStrand, loopStrand, straight, StepStrand.vertical, StepStrand.tip, StepStrand.point,
        StepStrand.slope, portLevel, hcol.1, unit] at hy ⊢
      constructor <;> linarith
    · refine ⟨true, 0, ?_⟩
      simp [cutStrand, loopStrand, straight, StepStrand.vertical, StepStrand.tip, StepStrand.point,
        StepStrand.slope, portLevel, hcol.1, unit] at hy ⊢
      constructor <;> linarith
    · refine ⟨false, 1, ?_⟩
      simp [cutStrand, loopStrand, straight, StepStrand.vertical, StepStrand.tip, StepStrand.point,
        StepStrand.slope, portLevel, hcol.2, unit] at hy ⊢
      constructor <;> linarith
    · refine ⟨true, 1, ?_⟩
      simp [cutStrand, loopStrand, straight, StepStrand.vertical, StepStrand.tip, StepStrand.point,
        StepStrand.slope, portLevel, hcol.2, unit] at hy ⊢
      constructor <;> linarith
  have hcut : ∀ s k', ∀ y ∈ Icc (B₀.strand (.cut (e, s) k')).lo (B₀.strand (.cut (e, s) k')).hi,
      P.band e ((B₀.strand (.cut (e, s) k')).point y) ∈ (P.band e '' bandBox)ᶜ →
      ∃ k, (B.strand (.loop e k)).tip = (B₀.strand (.cut (e, s) k')).tip ∧
        (B.strand (.loop e k)).width = (B₀.strand (.cut (e, s) k')).width ∧
        y ∈ Icc (B.strand (.loop e k)).lo (B.strand (.loop e k)).hi ∧
        (B.strand (.loop e k)).point y = (B₀.strand (.cut (e, s) k')).point y ∧
        (B.strand (.loop e k)).slope y = (B₀.strand (.cut (e, s) k')).slope y := by
    intro s k' y hy hout
    have hx : (B₀.strand (.cut (e, s) k')).point y ∉ bandBox := fun h => hout ⟨_, h, rfl⟩
    obtain ⟨-, -, h3⟩ := cutStrand_data s 0 (portLevel s) (B₀.lowColour e) (B₀.highColour e) k'
    simp only [strand] at hy hx ⊢
    rw [(slope_straight h3 y).1] at hx
    refine ⟨bif s then ![2, 5] k' else ![0, 3] k', ?_⟩
    fin_cases k' <;> cases s <;>
      simp [cutStrand, loopStrand, straight, StepStrand.vertical, StepStrand.tip, StepStrand.point,
        StepStrand.slope, portLevel, hcol.1, hcol.2, unit, bandBox, abs_le] at hy hx ⊢ <;>
      norm_num at hy hx ⊢ <;> constructor <;>
      by_contra hc <;> linarith [hy.1, hy.2]
  refine restrict_layoutPicture_eq ?_ ?_ ?_ ?_
  · rintro ⟨i, hi⟩ y hy hU
    by_cases hb : i.InBand e
    · rcases i with ⟨a, l⟩ | ⟨e', k⟩ | ⟨a, k⟩ <;> simp only [ProbeStrand.InBand] at hb
      · subst hb
        obtain ⟨s, k', h⟩ := hloop k y hy hU
        exact ⟨⟨.cut (e', s) k', he₀, hp s⟩, rfl, h⟩
      · exact absurd hi.1 (hb ▸ he)
    · have h := hS i hb hi
      refine ⟨⟨i, (hmS i hb).1 hi⟩, rfl, ?_⟩
      show (B₀.strand i).tip = _ ∧ _
      rw [← h]
      exact ⟨rfl, rfl, hy, rfl, rfl⟩
  · rintro ⟨i, hi⟩ y hy hU
    by_cases hb : i.InBand e
    · rcases i with ⟨a, l⟩ | ⟨e', k⟩ | ⟨⟨e', s⟩, k⟩ <;> simp only [ProbeStrand.InBand] at hb
      · exact absurd (hb ▸ he₀) hi
      · subst hb
        obtain ⟨k', h⟩ := hcut s k y hy hU
        exact ⟨⟨.loop e' k', he⟩, rfl, h⟩
    · have h := hS i hb ((hmS i hb).2 hi)
      refine ⟨⟨i, (hmS i hb).2 hi⟩, rfl, ?_⟩
      show (B.strand i).tip = (B₀.strand i).tip ∧ _
      rw [h]
      exact ⟨rfl, rfl, hy, rfl, rfl⟩
  · rintro ⟨c, hc⟩ ⟨p, hU⟩
    by_cases hb : c.InBand e
    · rcases c with ⟨v, l⟩ | ⟨a, t⟩ | ⟨e', k⟩ | ⟨e', s⟩ <;> simp only [ProbeSquare.InBand] at hb
      · subst hb
        exact absurd ⟨_, loopSquare_mem_bandBox _ k p, rfl⟩ hU
      · exact absurd hc.1 (hb ▸ he)
    · refine ⟨⟨c, (hmQ c hb).1 hc⟩, ?_⟩
      show (B₀.square c).label = _ ∧ _
      rw [← hQ c hb hc]
      exact ⟨rfl, fun _ => rfl⟩
  · rintro ⟨c, hc⟩ ⟨p, hU⟩
    by_cases hb : c.InBand e
    · rcases c with ⟨v, l⟩ | ⟨a, t⟩ | ⟨e', k⟩ | ⟨e', s⟩ <;> simp only [ProbeSquare.InBand] at hb
      · exact absurd (hb ▸ he₀) hc
      · subst hb
        exact absurd ⟨_, endSquare_mem_bandBox s _ p, rfl⟩ hU
    · refine ⟨⟨c, (hmQ c hb).2 hc⟩, ?_⟩
      show (B.square c).label = _ ∧ _
      rw [hQ c hb ((hmQ c hb).2 hc)]
      exact ⟨rfl, fun _ => rfl⟩

end ProbeBoxes

section Agrees

variable [Finite Vertex] [Finite Edge] {R : Type*} [CommRing R] {V : Type u} [Category.{v} V]
  [MonoidalCategory V] [RightRigidCategory V] (B : ProbeBoxes P V (CouponColour V))
  {m : ProbeMode endPoint} {K : RibbonPicture V (CouponColour V) I N}
  {P' : SpacePicture V (CouponColour V)}

/-- The graph of a mode agrees with the two parts of its picture in a cube, if no square crosses
the boundary of the cube. -/
theorem ProbeBoxes.graphAgreesWith_of_restrict {φ : Space → N}
    (hQ : ∀ c : ProbeSquare Vertex Edge, ∀ p ∈ Icc (0 : ℝ × ℝ) 1, ∀ q ∈ Icc (0 : ℝ × ℝ) 1,
      P.squareChart c ((B.square c).map p) ∈ φ '' closedBox →
        P.squareChart c ((B.square c).map q) ∈ φ '' closedBox)
    (hK : (B.picture m).restrict (φ '' closedBox)ᶜ = K)
    (hP : (B.picture m).restrict (φ '' closedBox) = P'.map φ)
    (htr : ∀ d ∈ P'.ribbons, |d.framed.proj 1| = 1 → coord 1 d.direction ≠ 0) :
    GraphAgreesWith φ K P' (B.graph m) := by
  have h : (layoutPicture (m.layout B).strandChart (m.layout B).strand (m.layout B).squareChart
      (m.layout B).square : RibbonPicture V (CouponColour V) I N) = B.picture m :=
    StepLayout.layoutPicture_ofPlaces (m.bijective_place B)
  refine StepLayout.graphAgreesWith_graph (m.isLaidOut_layout B) (fun c p q => ?_)
    (by rw [h]; exact hK) (by rw [h]; exact hP) htr
  exact hQ _ _ p.2 _ q.2

/-- The graph of a mode in a relation in the box of a band. -/
theorem ProbeBoxes.graphAgreesWith_band (e : Edge)
    (hK : (B.picture m).restrict (P.band e '' bandBox)ᶜ = K)
    (hP : (B.picture m).restrict (P.band e '' bandBox) =
      P'.map (P.band e ∘ axisAffine bandScale 0))
    (htr : ∀ d ∈ P'.ribbons, |d.framed.proj 1| = 1 → coord 1 d.direction ≠ 0) :
    GraphAgreesWith (P.band e ∘ axisAffine bandScale 0) K P' (B.graph m) := by
  have h : P.band e ∘ axisAffine bandScale 0 '' closedBox = P.band e '' bandBox := by
    rw [image_comp, image_axisAffine_bandScale]
  refine B.graphAgreesWith_of_restrict (fun c p hp q hq => ?_) (by rw [h]; exact hK)
    (by rw [h]; exact hP) htr
  rw [h]
  exact B.square_mem_or_notMem_band e c hp hq

end Agrees

end Canon.Skein

end
