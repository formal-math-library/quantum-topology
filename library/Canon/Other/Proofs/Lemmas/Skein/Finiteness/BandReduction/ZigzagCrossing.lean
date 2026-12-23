import Canon.Other.Proofs.Lemmas.Skein.Finiteness.BandReduction.Zigzag

/-!
# The crossings of the zigzag

In the chart at one of its crossings the flat zigzag is the model crossing, and these charts take
the cube into disjoint small boxes inside the box.
-/

noncomputable section

open Set Function
open scoped Manifold ContDiff

namespace Canon.Skein.Encircling

open LineKink (Space)

variable {m : ℕ} {δ : ℝ} {x : Fin m → ℝ} {up : Bool}

lemma chartPush_verticalSet {ψ : Space → Space} (hv : ∀ p, fderiv ℝ ψ p vertical = vertical)
    (S : Set Space) : chartPush ψ (verticalSet S) =
      {q | q.1 ∈ ψ '' (S ∩ modelBox) ∧ q.2 = vertical} := by
  ext ⟨u, v⟩
  constructor
  · rintro ⟨_, ⟨⟨p, hp, rfl⟩, hb⟩, h⟩
    obtain ⟨rfl, rfl⟩ := Prod.ext_iff.1 h
    exact ⟨⟨p, ⟨hp, hb⟩, rfl⟩, hv p⟩
  · rintro ⟨⟨p, ⟨hp, hb⟩, rfl⟩, rfl⟩
    exact ⟨_, ⟨⟨p, hp, rfl⟩, hb⟩, Prod.ext rfl (hv p)⟩

namespace IsRow

variable (hx : IsRow δ x)
include hx

lemma zigChart_det (up : Bool) (p : Fin m × Bool) :
    0 < (if p.2 = up then 4 * δ * boolSign p.2 else 0) * (δ * boolSign up) -
      (if p.2 = up then 0 else 4 * δ * boolSign p.2 * boolSign up) * δ := by
  have h := mul_pos hx.pos hx.pos
  cases up <;> cases hb : p.2 <;> simp [boolSign] <;> nlinarith

lemma isPositiveEmbedding_zigChart (up : Bool) (p : Fin m × Bool) :
    IsPositiveEmbedding (standardOrientation 3) (zigChart up δ x p) :=
  isPositiveEmbedding_planeMap (hx.zigChart_det up p)

lemma fderiv_zigChart_vertical (up : Bool) (p : Fin m × Bool) (w : Space) :
    fderiv ℝ (zigChart up δ x p) w vertical = vertical :=
  fderiv_planeMap_vertical (hx.zigChart_det up p).ne' w

omit hx in
lemma zigChart_one (up : Bool) (p : Fin m × Bool) (w : Space) :
    zigChart up δ x p w 1 =
      boolSign p.2 * crossLevel (x p.1) + δ * (w 0 + boolSign up * w 1) := by
  simp [zigChart]; ring

omit hx in
lemma zigChart_zero (up : Bool) (p : Fin m × Bool) (w : Space) :
    zigChart up δ x p w 0 = x p.1 +
      4 * δ * boolSign p.2 * (if p.2 = up then w 0 else boolSign up * w 1) := by
  simp [zigChart]; split_ifs <;> ring

omit hx in
lemma zigChart_two (up : Bool) (p : Fin m × Bool) (w : Space) :
    zigChart up δ x p w 2 = w 2 := rfl

lemma near_of_mem_modelBox (up : Bool) (p : Fin m × Bool) {w : Space} (hw : w ∈ modelBox) :
    |zigChart up δ x p w 1 - boolSign p.2 * crossLevel (x p.1)| < 2 * δ ∧
      |zigChart up δ x p w 0 - x p.1| < 4 * δ := by
  rw [zigChart_one, zigChart_zero, add_sub_cancel_left, add_sub_cancel_left, abs_mul, abs_mul,
    abs_mul, abs_mul, abs_of_pos hx.pos, abs_boolSign, mul_comm 2 δ]
  constructor
  · refine mul_lt_mul_of_pos_left ((abs_add_le _ _).trans_lt ?_) hx.pos
    rw [abs_mul, abs_boolSign, one_mul]
    linarith [hw 0, hw 1]
  · rw [show (|(4 : ℝ)| : ℝ) = 4 by norm_num, mul_one]
    refine mul_lt_of_lt_one_right (by linarith [hx.pos]) ?_
    split_ifs
    · exact hw 0
    · rw [abs_mul, abs_boolSign, one_mul]; exact hw 1

lemma image_zigChart_subset (up : Bool) (p : Fin m × Bool) :
    zigChart up δ x p '' modelBox ⊆ modelBox := by
  rintro _ ⟨w, hw, rfl⟩ i
  obtain ⟨h1, h0⟩ := hx.near_of_mem_modelBox up p hw
  obtain ⟨a₁, a₂⟩ := hx.mem p.1
  obtain ⟨b₁, b₂⟩ := hx.crossLevel_mem p.1
  have hs := hx.small
  obtain ⟨h1l, h1r⟩ := abs_lt.1 h1
  obtain ⟨h0l, h0r⟩ := abs_lt.1 h0
  fin_cases i
  · exact abs_lt.2 ⟨by simp; linarith, by simp; linarith⟩
  · rcases boolSign_eq p.2 with e | e <;> rw [e] at h1l h1r <;>
      exact abs_lt.2 ⟨by simp; linarith, by simp; linarith⟩
  · exact hw 2

lemma disjoint_zigChart (up : Bool) :
    Pairwise fun p q => Disjoint (zigChart up δ x p '' modelBox)
      (zigChart up δ x q '' modelBox) := by
  intro p q hpq
  refine Set.disjoint_left.2 ?_
  rintro _ ⟨v, hv, rfl⟩ ⟨w, hw, e⟩
  have h := (hx.near_of_mem_modelBox up p hv).1
  have h' := (hx.near_of_mem_modelBox up q hw).1
  rw [e, abs_sub_comm] at h'
  have := abs_sub_le (boolSign p.2 * crossLevel (x p.1)) (zigChart up δ x p v 1)
    (boolSign q.2 * crossLevel (x q.1))
  rw [abs_sub_comm] at h
  linarith [hx.levels_apart hpq, abs_sub_comm (zigChart up δ x p v 1)
    (boolSign q.2 * crossLevel (x q.1))]

/-- In the chart of a crossing the zigzag and the straight strands are the model crossing. -/
lemma chartPush_crossingModel (up : Bool) (p : Fin m × Bool) :
    chartPush (zigChart up δ x p) (verticalSet crossingModel) =
      {q ∈ zigSet up δ x | q.1 ∈ zigChart up δ x p '' modelBox} := by
  rw [chartPush_verticalSet (hx.fderiv_zigChart_vertical up p)]
  have key : ∀ w ∈ modelBox,
      (zigChart up δ x p w, vertical) ∈ zigSet up δ x ↔ w ∈ crossingModel := by
    intro w hw
    obtain ⟨hy, hu⟩ := hx.near_of_mem_modelBox up p hw
    have hδ := hx.pos
    have hone := zigChart_one (δ := δ) (x := x) up p w
    have hbump : crossBump δ (boolSign p.2 * crossLevel (x p.1))
        (boolSign p.2 * crossLevel (x p.1) + δ * (w 0 + boolSign up * w 1)) =
        bend ((w 0 + boolSign up * w 1) ^ 2) := by
      rw [crossBump, add_sub_cancel_left, mul_div_cancel_left₀ _ hδ.ne']
    have hs : boolSign up ≠ 0 := by cases up <;> simp [boolSign]
    have hb : boolSign p.2 ≠ 0 := by cases p.2 <;> simp [boolSign]
    have hgraph : ∀ f : ℝ → ℝ × ℝ, (zigChart up δ x p w, vertical) ∈ graphSet f ↔
        zigChart up δ x p w 0 = (f (zigChart up δ x p w 1)).1 ∧
          w 2 = (f (zigChart up δ x p w 1)).2 := fun f =>
      ⟨fun h => ⟨h.1, h.2.1⟩, fun h => ⟨h.1, h.2, rfl⟩⟩
    have hcol : (zigChart up δ x p w, vertical) ∈ ⋃ j, graphSet (columnPath up δ x j) ↔
        zigChart up δ x p w 0 = x p.1 ∧
          w 2 = crossBump δ (boolSign (!up) * crossLevel (x p.1)) (zigChart up δ x p w 1) := by
      simp only [mem_iUnion, hgraph, columnPath]
      refine ⟨fun ⟨j, h0, h2⟩ => ?_, fun h => ⟨p.1, h⟩⟩
      obtain rfl : j = p.1 := by
        by_contra hj
        rw [h0] at hu
        linarith [hx.abs_sub_gap hj]
      exact ⟨h0, h2⟩
    simp only [zigSet, mem_union, hcol, hgraph, zigPath, hx.zigPos_near hy,
      hx.upperBumps_near hy, crossingModel, mem_ofPred_eq]
    rw [zigChart_zero, hone, add_sub_cancel_left]
    by_cases hov : p.2 = up
    · have hcol0 := hx.column_near hy hov
      rw [hone] at hcol0
      rw [hcol0, hbump]
      simp only [hov, if_true]
      refine or_congr ⟨fun ⟨h0, h2⟩ => ?_, fun ⟨h1, h2⟩ => ?_⟩
        ⟨fun ⟨h0, h2⟩ => ⟨?_, h2⟩, fun ⟨h0, h2⟩ => ⟨?_, h2⟩⟩
      · have h1 : w 1 = 0 := by
          have : (4 * δ * boolSign up) * (boolSign up * w 1) = 0 := by linear_combination -h0
          simpa [hδ.ne', hs] using this
        exact ⟨h1, by rw [h2, h1, mul_zero, add_zero]⟩
      · exact ⟨by rw [h1]; ring, by rw [h2, h1, mul_zero, add_zero]⟩
      · have : (4 * δ * boolSign up) * w 0 = 0 := by linear_combination h0
        simpa [hδ.ne', hs] using this
      · rw [h0]; ring
    · have hnot : p.2 = !up := by cases up <;> cases h : p.2 <;> simp_all
      rw [← hnot, hbump]
      simp only [hov, if_false]
      refine or_comm.trans (or_congr ⟨fun ⟨h0, h2⟩ => ?_, fun ⟨h1, h2⟩ => ?_⟩
        ⟨fun ⟨h0, h2⟩ => ⟨?_, h2⟩, fun ⟨h0, h2⟩ => ⟨?_, h2⟩⟩)
      · have h1 : w 1 = 0 := by simpa [hδ.ne', hs, hb] using h0
        exact ⟨h1, by rw [h2, h1, mul_zero, add_zero]⟩
      · exact ⟨by rw [h1]; ring, by rw [h2, h1, mul_zero, add_zero]⟩
      · have : (4 * δ * boolSign p.2) * w 0 = 0 := by linear_combination -h0
        simpa [hδ.ne', hb] using this
      · rw [h0]; ring
  ext ⟨u, v⟩
  constructor
  · rintro ⟨⟨w, ⟨hw, hb⟩, rfl⟩, rfl⟩
    exact ⟨(key w hb).2 hw, w, hb, rfl⟩
  · rintro ⟨hq, w, hb, rfl⟩
    obtain rfl : v = vertical := hq.elim (·.2.2) fun h => (mem_iUnion.1 h).elim fun _ h => h.2.2
    exact ⟨⟨w, ⟨(key w hb).1 hq, hb⟩, rfl⟩, rfl⟩

end IsRow

end Canon.Skein.Encircling

end
