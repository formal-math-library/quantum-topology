import Canon.Other.Proofs.Lemmas.TQFT.NonSemisimple.PantsNest.Slabs
import Canon.Other.Proofs.Lemmas.TQFT.NonSemisimple.PantsNest.UnitBands

/-!
# The branches of pants with a ball in the right hole

Each present branchlet of the outer pants gives a branch of the drawing; the two that enter the
right hole go on there along the halves of the arc of the ball and end at its lowest point.

## Main definitions

* `Canon.RoundPants.unitX`, `Canon.RoundPants.unitBranch`.

## Main results

* `Canon.RoundPants.unitX_lt`: the order of the branches.
-/

noncomputable section

open Set Function
open scoped Manifold ContDiff Topology

namespace Canon.RoundPants

open Skein (Branch)

variable (l : ℤ)

/-- Whether a branchlet of the outer pants enters the right hole from the side of the ball's arc. -/
def IsBallSide (j : Fin 7) : Prop := j = 4 ∨ j = 6

instance : DecidablePred IsBallSide := fun j ↦ inferInstanceAs (Decidable (j = 4 ∨ j = 6))

/-- The half of the arch over the half of the arc of the ball that continues a branchlet. -/
def ballHalf (j : Fin 7) : Fin 7 := if j = 4 then 2 else 4

theorem ballHalf_cases (j : Fin 7) : ballHalf j = 2 ∨ ballHalf j = 4 := by
  unfold ballHalf
  split_ifs <;> simp

/-- The abscissa of a branch over a height. -/
def unitX (j : Fin 7) (z : ℝ) : ℝ :=
  if IsBallSide j ∧ z < 3 / 5 then holeX (ballHalf j) z
  else chainX false (outerOffset false l 0 0) (innerOffset false l 0 0) (.inl j) z

/-- The least height of a branch. -/
def unitLo (j : Fin 7) : ℝ := if IsBallSide j then 3 / 10 else chainLo false (.inl j)

/-- The present branches. -/
abbrev UnitStrand : Type := {j : Fin 7 // strandDegree false l 0 0 (.inl j) ≠ 0}

theorem strandDegree_unit (j : Fin 7) :
    strandDegree false l 0 0 (.inl j) = ![1, l, 1, l, 1, 0, 1] j := by
  fin_cases j <;> simp [strandDegree, branchletDegree, outerDegrees, arcAt, legDegree]

theorem ne_five {l : ℤ} (s : UnitStrand l) : s.1 ≠ 5 := fun h ↦
  s.2 (by rw [h, strandDegree_unit]; rfl)

variable (r : ℕ) [r.AtLeastTwo]

/-- The branch of a present branchlet. -/
def unitBranch (s : UnitStrand l) : Branch (UnrolledWeightModule r) where
  tip := (strandColour false l 0 0 r (.inl s.1), !rises s.1)
  lo := max (-1) (viewY (chainHi (.inl s.1)))
  hi := min 1 (viewY (unitLo s.1))
  point y := !₂[viewX false (unitX l s.1 (preHeight y)) (preHeight y), y, 0]

variable {l r}

theorem nestBottom_le_unitLo (j : Fin 7) : chainLo false (.inl j) ≤ unitLo j := by
  unfold unitLo
  split_ifs with h
  · rcases h with rfl | rfl <;> simp [chainLo, under, nestBottom] <;> norm_num
  · exact le_rfl

theorem mem_unitBranch {s : UnitStrand l} {y : ℝ}
    (hy : y ∈ Icc (unitBranch l r s).lo (unitBranch l r s).hi) :
    preHeight y ∈ Icc (unitLo s.1) (chainHi (.inl s.1)) ∧
      preHeight y ∈ Icc (7 / 50 : ℝ) (29 / 10) := by
  obtain ⟨⟨h1, h2⟩, h3, h4⟩ :
      (-1 ≤ y ∧ viewY (chainHi (.inl s.1)) ≤ y) ∧ y ≤ 1 ∧ y ≤ viewY (unitLo s.1) :=
    ⟨max_le_iff.1 hy.1, le_min_iff.1 hy.2⟩
  refine ⟨⟨?_, ?_⟩, viewY_mem_iff.1 (by rw [viewY_preHeight]; exact ⟨h1, h3⟩)⟩ <;>
    (simp only [viewY, preHeight] at h2 h4 ⊢; linarith)

theorem mem_chain_of_mem_unit {j : Fin 7} {z : ℝ} (hz : z ∈ Icc (unitLo j) (chainHi (.inl j))) :
    z ∈ Icc (chainLo false (.inl j)) (chainHi (.inl j)) :=
  ⟨(nestBottom_le_unitLo j).trans hz.1, hz.2⟩

theorem unitX_eq_chainX {j : Fin 7} {z : ℝ} (h : IsBallSide j → 3 / 5 ≤ z) :
    unitX l j z = chainX false (outerOffset false l 0 0) (innerOffset false l 0 0) (.inl j) z :=
  if_neg fun h' ↦ (h h'.1).not_gt h'.2

theorem holeArc_zero_one (j : Fin 7) :
    holeX (ballHalf j) (3 / 5) = if j = 4 then 6 / 5 else 14 / 5 := by
  obtain ⟨e0, -, e1, -⟩ := holeArc_ends
  unfold ballHalf
  split_ifs
  · have h := holeX_of_param (i := 2) (.inl rfl) (t := 0) (by simp [span]; norm_num)
    rw [e0] at h
    simp [markDir, planePoint_add] at h
    norm_num at h ⊢
    exact h
  · have h := holeX_of_param (i := 4) (.inr rfl) (t := 1) (by simp [span]; norm_num)
    rw [e1] at h
    simp [markDir, planePoint_add] at h
    norm_num at h ⊢
    exact h

theorem chainX_seam_unit {j : Fin 7} (hj : IsBallSide j) :
    chainX false (outerOffset false l 0 0) (innerOffset false l 0 0) (.inl j) (3 / 5) =
      holeX (ballHalf j) (3 / 5) := by
  rw [holeArc_zero_one]
  rcases hj with rfl | rfl
  · have e : bandCurve false l 0 0 (.inl (false, 4)) 1 = planePoint (6 / 5) (3 / 5) := by
      simp [bandCurve, core, coreX, coreZ, arcAt, bend, planePoint_inj]
      norm_num
    simpa [bandStrand] using (chain_of_band_point (by simp [bandLo, bandHi]; norm_num) e
      (by simp [nestBottom, nestTop']; norm_num)).2
  · have e : bandCurve false l 0 0 (.inl (false, 6)) 0 = planePoint (14 / 5) (3 / 5) := by
      simp [bandCurve, core, coreX, coreZ, arcAt]
    simpa [bandStrand] using (chain_of_band_point (by simp [bandLo, bandHi]) e
      (by simp [nestBottom, nestTop']; norm_num)).2

theorem continuousOn_unitX (j : Fin 7) :
    ContinuousOn (unitX l j) (Icc (unitLo j) (chainHi (.inl j))) := by
  have hch := continuousOn_chainX (σ := false) (δ' := innerOffset false l 0 0)
    (offsets_mem false l 0 0).1 (.inl j)
  by_cases hj : IsBallSide j
  · have hlo : unitLo j = 3 / 10 := if_pos hj
    have hhi : (3 / 5 : ℝ) ≤ chainHi (.inl j) := by
      rcases hj with rfl | rfl <;> simp [chainHi, nestTop'] <;> norm_num
    rw [hlo, ← Icc_union_Icc_eq_Icc (show (3 / 10 : ℝ) ≤ 3 / 5 by norm_num) hhi]
    refine ContinuousOn.union_of_isClosed ?_ ?_ isClosed_Icc isClosed_Icc
    · refine (continuousOn_holeX (ballHalf_cases j)).congr fun z hz ↦ ?_
      rcases hz.2.lt_or_eq with h | rfl
      · exact if_pos ⟨hj, h⟩
      · rw [unitX_eq_chainX fun _ ↦ le_rfl, chainX_seam_unit hj]
    · refine (hch.mono fun z hz ↦ ⟨?_, hz.2⟩).congr fun z hz ↦ unitX_eq_chainX fun _ ↦ hz.1
      exact (nestBottom_le_unitLo j).trans (by rw [hlo]; linarith [hz.1])
  · rw [show unitLo j = chainLo false (.inl j) from if_neg hj]
    exact hch.congr fun z _ ↦ unitX_eq_chainX fun h ↦ absurd h hj

theorem continuousOn_unitBranch (s : UnitStrand l) :
    ContinuousOn (unitBranch l r s).point (Icc (unitBranch l r s).lo (unitBranch l r s).hi) := by
  have hp : Continuous preHeight := by unfold preHeight; fun_prop
  have h := (continuousOn_unitX (l := l) s.1).comp hp.continuousOn
    fun y (hy : y ∈ Icc (unitBranch l r s).lo (unitBranch l r s).hi) ↦ (mem_unitBranch hy).1
  have h2 := (continuous_viewX false).comp_continuousOn (h.prodMk hp.continuousOn)
  refine (PiLp.continuous_toLp 2 fun _ : Fin 3 ↦ ℝ).comp_continuousOn
    (continuousOn_pi.2 fun i ↦ ?_)
  fin_cases i
  exacts [h2, continuousOn_id, continuousOn_const]

theorem unitBranch_point_one (s : UnitStrand l) (y : ℝ) : (unitBranch l r s).point y 1 = y := by
  simp [unitBranch]

/-- The order from left to right. -/
def unitRank (j : Fin 7) : ℕ := rank false (.inl j)

theorem unitRank_eq (j : Fin 7) : unitRank j = ![0, 1, 2, 6, 10, 13, 16] j := rfl

/-- Over each height the branches are in the order of their ranks, save at the tops of the arch and
of the arc of the ball. -/
theorem unitX_lt {i j : Fin 7} (hi5 : i ≠ 5) (hj5 : j ≠ 5) {z : ℝ}
    (hi : z ∈ Icc (unitLo i) (chainHi (.inl i))) (hj : z ∈ Icc (unitLo j) (chainHi (.inl j)))
    (hr : unitRank i < unitRank j) (h24 : i = 2 → j = 4 → z < 3 / 2)
    (h46 : i = 4 → j = 6 → 3 / 10 < z) : unitX l i z < unitX l j z := by
  obtain ⟨hd, hd'⟩ := offsets_mem false l 0 0
  have hch : unitX l i z = chainX false (outerOffset false l 0 0) (innerOffset false l 0 0)
        (.inl i) z →
      unitX l j z = chainX false (outerOffset false l 0 0) (innerOffset false l 0 0) (.inl j) z →
      unitX l i z < unitX l j z := fun ei ej ↦ by
    rw [ei, ej]
    refine chainX_lt hd hd' (mem_chain_of_mem_unit hi) (mem_chain_of_mem_unit hj) hr
      (fun b _ e ↦ ?_) fun b e e' ↦ ?_
    · exfalso
      simp only [follow] at e
      split_ifs at e
      · obtain rfl | rfl | rfl | rfl | rfl | rfl | rfl := fin_seven j <;> cases b <;>
          simp [under] at e hj5
      · exact hj5 (congrArg Prod.snd e)
    · have h2 := eq_of_follow_arch (.inl rfl) e
      have h4 := eq_of_follow_arch (.inr rfl) e'
      cases b <;> simp at h2 h4
      exact (h24 h2 h4).ne
  by_cases hjb : IsBallSide j ∧ z < 3 / 5
  swap
  · refine hch (unitX_eq_chainX fun h ↦ le_of_not_gt fun h' ↦ ?_) (if_neg hjb)
    rcases h with rfl | rfl <;> obtain rfl | rfl | rfl | rfl | rfl | rfl | rfl := fin_seven j <;>
      simp [unitRank_eq, IsBallSide] at hr hjb hj5
    linarith
  obtain ⟨hj1, hz⟩ := hjb
  have hz0 : 3 / 10 ≤ z := by simpa [unitLo, hj1] using hj.1
  obtain ⟨s1, s2, -, s4⟩ := holeX_sides ⟨hz0, hz.le⟩
  have ej : unitX l j z = holeX (ballHalf j) z := if_pos ⟨hj1, hz⟩
  have hlow : 6 / 5 ≤ unitX l j z := by
    rcases hj1 with rfl | rfl <;> simp [ej, ballHalf] <;> linarith [s4.1]
  by_cases hib : IsBallSide i
  · rcases hib with rfl | rfl <;> rcases hj1 with rfl | rfl <;> simp [unitRank_eq] at hr
    rw [ej, show unitX l 4 z = holeX (ballHalf 4) z from if_pos ⟨.inl rfl, hz⟩]
    simpa [ballHalf] using s2 (h46 rfl rfl)
  · rw [unitX_eq_chainX fun h ↦ absurd h hib]
    have hi3 : i ≠ 3 := fun e ↦ by
      subst e
      simp [unitLo, IsBallSide, chainLo, squareHalf] at hi
      linarith [hi.1]
    refine lt_of_le_of_lt (b := 0) ?_ (lt_of_lt_of_le (by norm_num) hlow)
    obtain ⟨hs, -⟩ := (follow_spec false (mem_chain_of_mem_unit hi)).2 i
      (by obtain rfl | rfl | rfl | rfl | rfl | rfl | rfl := fin_seven i <;>
        simp [IsBallSide] at hib hi5 hi3 <;> simp [follow, under])
    obtain ⟨h0, -, h12, -⟩ := abscissaAt_sides hd hs
    obtain rfl | rfl | rfl | rfl | rfl | rfl | rfl := fin_seven i <;>
      simp [IsBallSide] at hib hi5 hi3 <;> simp [chainX, follow, under, branchX]
    exacts [by linarith [h0 rfl], h12 (.inl rfl), h12 (.inr rfl)]

/-- Where both pass a height the branches are in the order opposite to that of their ranks. -/
theorem unitBranch_lt {s s' : UnitStrand l} (hr : unitRank s'.1 < unitRank s.1) {y : ℝ}
    (hy : y ∈ Icc (unitBranch l r s).lo (unitBranch l r s).hi)
    (hy' : y ∈ Icc (unitBranch l r s').lo (unitBranch l r s').hi)
    (h24 : s'.1 = 2 → s.1 = 4 → preHeight y < 3 / 2)
    (h46 : s'.1 = 4 → s.1 = 6 → 3 / 10 < preHeight y) :
    (unitBranch l r s).point y 0 < (unitBranch l r s').point y 0 := by
  simpa [unitBranch] using strictAnti_viewX false (preHeight y)
    (unitX_lt (l := l) (ne_five s') (ne_five s) (mem_unitBranch hy').1 (mem_unitBranch hy).1 hr
      h24 h46)

end Canon.RoundPants

end
