import Canon.Other.Proofs.Lemmas.TQFT.NonSemisimple.PantsNest.Branchlets

/-!
# The strands of two nested round pants

In the middle plane the round pants shrunk four times lie in one hole of the round pants, and
where the outer arcs are prolonged straight into the other hole, eleven strands result: seven that
continue the branchlets of the outer pants, three of them into the inner ones, and four of the
inner pants alone. Over a height each is one point, and their order is fixed.

## Main definitions

* `Canon.RoundPants.NestStrand`, `Canon.RoundPants.chainX`: the strands and their abscissas.
* `Canon.RoundPants.chainLo`, `Canon.RoundPants.chainHi`: the heights that they pass.

## Main results

* `Canon.RoundPants.chainX_lt`: the order of the strands.
* `Canon.RoundPants.continuousOn_chainX`: their continuity.
-/

noncomputable section

open Set Function

namespace Canon.RoundPants

/-- The strands: those through the seven branchlets of the outer pants and, of the inner pants
alone, its two legs and the two halves of its arch. -/
abbrev NestStrand : Type := Fin 7 ⊕ Fin 4

/-- The branchlets of the inner pants alone. -/
def innerAt : Fin 4 → Fin 7 := ![1, 2, 4, 5]

variable (σ : Bool)

/-- The centre of the hole of the inner pants, the left one for `true`. -/
def holeCentre : ℝ := bif σ then -2 else 2

/-- The branchlet of the inner pants that continues one of the outer pants. -/
def under : Fin 7 → Option (Fin 7) :=
  bif σ then ![some 0, some 3, some 6, none, none, none, none]
  else ![none, none, none, none, some 0, some 3, some 6]

/-- Where a branchlet of the outer pants enters a hole. -/
def seam : Fin 7 → ℝ := ![3 / 5, 1, 3 / 5, 0, 3 / 5, 1, 3 / 5]

/-- The branchlet that a strand follows at a height, `true` for one of the inner pants. -/
def follow : NestStrand → ℝ → Bool × Fin 7
  | .inr q, _ => (true, innerAt q)
  | .inl j, z => if z ≤ seam j then ((under σ j).map (Prod.mk true)).getD (false, j) else (false, j)

/-- The abscissa on a branchlet of one of the two pants over a height. -/
def branchX (δ δ' : ℝ) : Bool × Fin 7 → ℝ → ℝ
  | (false, j), z => abscissaAt δ j z
  | (true, i), z => holeCentre σ + abscissaAt δ' i (4 * z) / 4

/-- The abscissa of a strand over a height, the outer pants having the offset `δ`. -/
def chainX (δ δ' : ℝ) (s : NestStrand) (z : ℝ) : ℝ := branchX σ δ δ' (follow σ s z) z

/-- The bottom of the heights in the drawing. -/
def nestBottom : ℝ := 27 / 200

/-- The top of the heights in the drawing. -/
def nestTop' : ℝ := 291 / 100

/-- The least height of a strand. -/
def chainLo : NestStrand → ℝ
  | .inr _ => nestBottom
  | .inl j => if j = 3 then 5 / 2 + squareHalf
      else if under σ j = some 3 then (5 / 2 + squareHalf) / 4 else nestBottom

/-- The greatest height of a strand. -/
def chainHi : NestStrand → ℝ
  | .inr q => (![5 / 2 - squareHalf, 3 / 2, 3 / 2, 5 / 2 - squareHalf] q) / 4
  | .inl j => ![nestTop', 5 / 2 - squareHalf, 3 / 2, nestTop', 3 / 2, 5 / 2 - squareHalf,
      nestTop'] j

/-- The heights of a branchlet. -/
def branchDom : Fin 7 → Set ℝ :=
  ![Icc (3 / 25) 3, Icc (1 / 8) (5 / 2 - squareHalf), Icc (33 / 250) (3 / 2),
    Icc (5 / 2 + squareHalf) 4, Icc (33 / 250) (3 / 2), Icc (1 / 8) (5 / 2 - squareHalf),
    Icc (3 / 25) 3]

theorem continuous_coreZ (i : Fin 6) : Continuous (coreZ i) := by
  have := contDiff_step.continuous
  have := contDiff_bend.continuous
  obtain rfl | rfl | rfl | rfl | rfl | rfl := fin_six i <;> simp [coreZ] <;> fun_prop

theorem branchDom_subset (j : Fin 7) : branchDom j ⊆ coreZ (arcAt j) '' span j := by
  have hc : ∀ (i : Fin 6) {s : Set ℝ}, ContinuousOn (coreZ i) s := fun i _ ↦
    (continuous_coreZ i).continuousOn
  have := squareHalf_le
  have h32 : coreZ 1 (1 / 2) = 3 / 2 := by simp [coreZ, bend]; norm_num
  have hb : bend (-(13 / 50)) = -(13 / 50) ∧ bend (63 / 50) = -(13 / 50) := by
    constructor
    · rw [bend_of_le (by norm_num)]
    · rw [bend_of_ge (by norm_num)]; norm_num
  have hs : step (13 / 5) = 1 ∧ step 3 = 1 ∧ step (-2) = 0 ∧ step (-(8 / 5)) = 0 :=
    ⟨step_of_ge (by norm_num), step_of_ge (by norm_num), step_of_le (by norm_num),
      step_of_le (by norm_num)⟩
  have hv : coreZ 0 (-2) = 3 ∧ coreZ 0 (13 / 5) = 3 / 25 ∧ coreZ 4 0 = 5 / 2 - squareHalf ∧
      coreZ 4 (17 / 10) ≤ 1 / 8 ∧ coreZ 5 0 = 5 / 2 - squareHalf ∧ coreZ 5 (17 / 10) ≤ 1 / 8 ∧
      coreZ 1 (-(13 / 50)) = 33 / 250 ∧ coreZ 1 (63 / 50) = 33 / 250 ∧ coreZ 3 0 = 4 ∧
      coreZ 3 1 = 5 / 2 + squareHalf ∧ coreZ 2 (-(8 / 5)) = 3 / 25 ∧ coreZ 2 3 = 3 := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> simp [coreZ, hb, hs] <;> linarith
  obtain ⟨v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12⟩ := hv
  obtain rfl | rfl | rfl | rfl | rfl | rfl | rfl := fin_seven j
  · exact Subset.trans (Icc_subset_Icc v2.le v1.ge) (intermediate_value_Icc' (by norm_num) (hc _))
  · exact Subset.trans (Icc_subset_Icc v4 v3.ge) (intermediate_value_Icc' (by norm_num) (hc _))
  · exact Subset.trans (Icc_subset_Icc (by rw [neg_div]; exact v7.le) h32.ge)
      (intermediate_value_Icc (by norm_num) (hc _))
  · exact Subset.trans (Icc_subset_Icc v10.le v9.ge) (intermediate_value_Icc' (by norm_num) (hc _))
  · exact Subset.trans (Icc_subset_Icc v8.le h32.ge)
      (intermediate_value_Icc' (by norm_num) (hc _))
  · exact Subset.trans (Icc_subset_Icc v6 v5.ge) (intermediate_value_Icc' (by norm_num) (hc _))
  · exact Subset.trans (Icc_subset_Icc (by rw [neg_div]; exact v11.le) v12.ge)
      (intermediate_value_Icc (by norm_num) (hc _))

/-- A height of a branchlet is passed at a parameter, with the abscissa of the branchlet. -/
theorem exists_param (δ : ℝ) {j : Fin 7} {z : ℝ} (hz : z ∈ branchDom j) :
    ∃ t ∈ span j, coreZ (arcAt j) t = z ∧ abscissaAt δ j z = coreX δ (arcAt j) t := by
  obtain ⟨t, ht, rfl⟩ := branchDom_subset j hz
  exact ⟨t, ht, rfl, abscissaAt_coreZ δ j ht⟩

theorem tenth_le_squareHalf : 1 / 10 ≤ squareHalf := by norm_num [squareHalf]

theorem fin_four (q : Fin 4) : q = 0 ∨ q = 1 ∨ q = 2 ∨ q = 3 := by
  revert q; decide

/-- The branchlet of a strand at a height passes it: the height is below the seam for one of the
inner pants that continues an outer one, and above it for an outer one that is continued. -/
theorem follow_spec {s : NestStrand} {z : ℝ} (hz : z ∈ Icc (chainLo σ s) (chainHi s)) :
    (∀ i, follow σ s z = (true, i) → 4 * z ∈ branchDom i ∧
        (i = 3 → z ≤ 1) ∧ (i ≠ 3 → z ≤ 3 / 5)) ∧
      ∀ j, follow σ s z = (false, j) → z ∈ branchDom j ∧ (under σ j ≠ none → seam j < z) := by
  have hq := squareHalf_le
  have hq' := squareHalf_pos
  have hq'' := tenth_le_squareHalf
  constructor <;> intro i hi <;> rcases s with j | q
  · simp only [follow] at hi
    split_ifs at hi with hle
    swap
    · simp at hi
    obtain rfl | rfl | rfl | rfl | rfl | rfl | rfl := fin_seven j <;> cases σ <;>
      simp [under] at hi <;> subst hi <;> simp [seam] at hle <;>
      simp [branchDom, chainLo, chainHi, under, nestBottom, nestTop'] at hz ⊢ <;>
      first
        | exact ⟨⟨by linarith, by linarith⟩, by linarith⟩
        | exact ⟨by linarith, by linarith⟩
  · simp only [follow] at hi
    obtain rfl | rfl | rfl | rfl := fin_four q <;> simp [innerAt] at hi <;> subst hi <;>
      simp [branchDom, chainLo, chainHi, nestBottom] at hz ⊢ <;>
      exact ⟨⟨by linarith, by linarith⟩, by linarith⟩
  · simp only [follow] at hi
    split_ifs at hi with hle
    · obtain rfl | rfl | rfl | rfl | rfl | rfl | rfl := fin_seven j <;> cases σ <;>
        simp [under] at hi <;> subst hi <;>
        simp [branchDom, chainLo, chainHi, under, nestBottom, nestTop', seam] at hz hle ⊢ <;>
        exact ⟨by linarith, by linarith⟩
    · obtain rfl : j = i := congrArg Prod.snd hi
      obtain rfl | rfl | rfl | rfl | rfl | rfl | rfl := fin_seven j <;> cases σ <;>
        simp [branchDom, chainLo, chainHi, under, nestBottom, nestTop', seam] at hz hle ⊢ <;>
        first
          | exact ⟨⟨by linarith, by linarith⟩, by linarith⟩
          | exact ⟨by linarith, by linarith⟩
          | linarith
  · simp [follow] at hi

/-- A place of a strand in the order from left to right, the inner branchlets keeping their order
between those that they continue. -/
def rank : NestStrand → ℕ
  | .inr q => (bif σ then 0 else 10) + (innerAt q).val
  | .inl j => (bif σ then ![0, 3, 6, 10, 14, 15, 16] else ![0, 1, 2, 6, 10, 13, 16]) j

theorem rank_follow {s : NestStrand} {z : ℝ} :
    (∀ i, follow σ s z = (true, i) → rank σ s = (bif σ then 0 else 10) + i.val) ∧
      ∀ j, follow σ s z = (false, j) →
        rank σ s = (bif σ then ![0, 3, 6, 10, 14, 15, 16] else ![0, 1, 2, 6, 10, 13, 16]) j := by
  constructor <;> intro i hi <;> rcases s with j | q
  · simp only [follow] at hi
    split_ifs at hi
    swap
    · simp at hi
    obtain rfl | rfl | rfl | rfl | rfl | rfl | rfl := fin_seven j <;> cases σ <;>
      simp [under] at hi <;> subst hi <;> rfl
  · obtain rfl : innerAt q = i := congrArg Prod.snd hi
    rfl
  · simp only [follow] at hi
    split_ifs at hi
    · obtain rfl | rfl | rfl | rfl | rfl | rfl | rfl := fin_seven j <;> cases σ <;>
        simp [under] at hi <;> subst hi <;> rfl
    · obtain rfl : j = i := congrArg Prod.snd hi
      rfl
  · simp [follow] at hi

variable {σ} {δ δ' z : ℝ}

/-- An outer branchlet above its seam and an inner one are on different sides. -/
theorem branchX_mixed (hδ : δ ∈ Icc 0 portOffset) (hδ' : δ' ∈ Icc 0 portOffset) {i j : Fin 7}
    (hi : 4 * z ∈ branchDom i) (hi' : (i = 3 → z ≤ 1) ∧ (i ≠ 3 → z ≤ 3 / 5))
    (hj : z ∈ branchDom j) (hj' : under σ j ≠ none → seam j < z) :
    ((bif σ then ![0, 3, 6, 10, 14, 15, 16] else ![0, 1, 2, 6, 10, 13, 16]) j <
        (bif σ then 0 else 10) + i.val →
      branchX σ δ δ' (false, j) z < branchX σ δ δ' (true, i) z) ∧
    ((bif σ then 0 else 10) + i.val <
        (bif σ then ![0, 3, 6, 10, 14, 15, 16] else ![0, 1, 2, 6, 10, 13, 16]) j →
      branchX σ δ δ' (true, i) z < branchX σ δ δ' (false, j) z) := by
  obtain ⟨u, hu, hu', ex⟩ := exists_param δ' hi
  obtain ⟨t, ht, ht', ey⟩ := exists_param δ hj
  have hq := squareHalf_pos
  have hd := hδ.1
  have hd' := hδ'.1
  -- the inner branchlet is near the centre of its hole
  have hin : |coreX δ' (arcAt i) u| ≤ 16 / 5 ∧ (i = 3 → coreX δ' (arcAt i) u = 0) ∧
      z ≤ 1 := by
    obtain rfl | rfl | rfl | rfl | rfl | rfl | rfl := fin_seven i <;>
      simp [arcAt] at hu' hi' ⊢
    · obtain ⟨⟨-, h⟩, -, -, h', -, -⟩ := side_bounds (δ := δ') hu
      have := h' (by linarith)
      exact ⟨abs_le.2 ⟨by linarith, by linarith⟩, by linarith⟩
    · obtain ⟨⟨h, h'⟩, -, -, -, -, -⟩ := branchlet_leg_bounds hδ' hu
      exact ⟨abs_le.2 ⟨by linarith, by linarith⟩, by linarith⟩
    · obtain ⟨⟨h, h'⟩, -, -, -, -⟩ := arch_bounds (δ := δ') hu
      exact ⟨abs_le.2 ⟨by linarith, by linarith⟩, by linarith⟩
    · obtain ⟨e, -⟩ := stem_bounds (δ := δ') hu
      exact ⟨by rw [e]; norm_num, e, hi'⟩
    · obtain ⟨e, -, m⟩ := arch_mirror δ' u
      obtain ⟨⟨h, h'⟩, -, -, -, -⟩ := arch_bounds (δ := δ') (m hu)
      exact ⟨abs_le.2 ⟨by linarith, by linarith⟩, by linarith⟩
    · obtain ⟨⟨h, h'⟩, -, -, -, e, -⟩ := branchlet_leg_bounds (t := u) hδ' hu
      exact ⟨abs_le.2 ⟨by linarith, by linarith⟩, by linarith⟩
    · obtain ⟨e, f, m⟩ := side_mirror δ' u
      obtain ⟨⟨-, h⟩, -, -, h', -, -⟩ := side_bounds (δ := δ') (m hu)
      have := h' (by linarith)
      exact ⟨abs_le.2 ⟨by linarith, by linarith⟩, by linarith⟩
  obtain ⟨hab, h3, hz1⟩ := hin
  obtain ⟨hab1, hab2⟩ := abs_le.1 hab
  -- the outer one is on the other side or, beside the stem, off the middle of its hole
  have hout : (j.val ≤ 2 → coreX δ (arcAt j) t ≤ 0) ∧ (4 ≤ j.val → 0 ≤ coreX δ (arcAt j) t) ∧
      (3 / 5 ≤ z → (j = 0 → coreX δ (arcAt j) t ≤ -14 / 5) ∧
        (j = 2 → -6 / 5 ≤ coreX δ (arcAt j) t) ∧ (j = 4 → coreX δ (arcAt j) t ≤ 6 / 5) ∧
        (j = 6 → 14 / 5 ≤ coreX δ (arcAt j) t)) := by
    obtain rfl | rfl | rfl | rfl | rfl | rfl | rfl := fin_seven j <;>
      simp [arcAt] at ht' ⊢
    · obtain ⟨⟨-, h⟩, -, h', -, -, -⟩ := side_bounds (δ := δ) ht
      exact ⟨by linarith, fun hz ↦ by linarith [h' (by linarith)]⟩
    · obtain ⟨⟨-, h⟩, -⟩ := branchlet_leg_bounds hδ ht
      linarith
    · obtain ⟨⟨-, h⟩, -, h', -, -⟩ := arch_bounds (δ := δ) ht
      exact ⟨h, fun hz ↦ by linarith [h' (by linarith)]⟩
    · obtain ⟨e, f, m⟩ := arch_mirror δ t
      obtain ⟨⟨-, h⟩, -, h', -, -⟩ := arch_bounds (δ := δ) (m ht)
      exact ⟨by linarith, fun hz ↦ by linarith [h' (by linarith)]⟩
    · obtain ⟨⟨-, h⟩, -, -, -, e, -⟩ := branchlet_leg_bounds (t := t) hδ ht
      linarith
    · obtain ⟨e, f, m⟩ := side_mirror δ t
      obtain ⟨⟨-, h⟩, -, h', -, -, -⟩ := side_bounds (δ := δ) (m ht)
      exact ⟨by linarith, fun hz ↦ by linarith [h' (by linarith)]⟩
  obtain ⟨hL, hR, hS⟩ := hout
  simp only [branchX, ex, ey]
  by_cases hjs : j = 3
  · subst hjs
    simp [branchDom] at hj
    exfalso
    linarith
  by_cases hu3 : under σ j = none
  · have := i.isLt
    obtain rfl | rfl | rfl | rfl | rfl | rfl | rfl := fin_seven j <;> cases σ <;>
      simp [under] at hu3 hjs <;> simp [holeCentre] at hL hR ⊢ <;>
      (repeat' constructor) <;> intros <;> first | linarith | omega
  · have hz35 : 3 / 5 < z := lt_of_le_of_lt (by
      obtain rfl | rfl | rfl | rfl | rfl | rfl | rfl := fin_seven j <;>
        simp [seam] at hjs ⊢ <;> norm_num) (hj' hu3)
    have hi3 : i = 3 := by
      by_contra h
      linarith [hi'.2 h]
    subst hi3
    obtain ⟨S0, S2, S4, S6⟩ := hS hz35.le
    have hseam := hj' hu3
    obtain rfl | rfl | rfl | rfl | rfl | rfl | rfl := fin_seven j <;> cases σ <;>
      simp [under] at hu3 hjs <;>
      simp [holeCentre, seam, h3] at hseam S0 S2 S4 S6 ⊢ <;> linarith

/-- Over every height that they both pass the strands are in the order of their ranks, the halves
of an arch meeting at its top. -/
theorem chainX_lt (hδ : δ ∈ Icc 0 portOffset) (hδ' : δ' ∈ Icc 0 portOffset) {s s' : NestStrand}
    (hs : z ∈ Icc (chainLo σ s) (chainHi s)) (hs' : z ∈ Icc (chainLo σ s') (chainHi s'))
    (hr : rank σ s < rank σ s')
    (h15 : ∀ b, follow σ s z = (b, 1) → follow σ s' z = (b, 5) →
      0 < bif b then δ' else δ)
    (htop : ∀ b, follow σ s z = (b, 2) → follow σ s' z = (b, 4) →
      (bif b then 4 * z else z) ≠ 3 / 2) :
    chainX σ δ δ' s z < chainX σ δ δ' s' z := by
  obtain ⟨hA, hB⟩ := follow_spec σ hs
  obtain ⟨hA', hB'⟩ := follow_spec σ hs'
  obtain ⟨hR, hQ⟩ := rank_follow σ (s := s) (z := z)
  obtain ⟨hR', hQ'⟩ := rank_follow σ (s := s') (z := z)
  simp only [chainX]
  rcases h : follow σ s z with ⟨b | b, i⟩ <;> rcases h' : follow σ s' z with ⟨b' | b', j⟩
  · obtain ⟨u, hu, hu', ex⟩ := exists_param δ (hB i h).1
    obtain ⟨t, ht, ht', ey⟩ := exists_param δ (hB' j h').1
    simp only [branchX, ex, ey]
    rw [hQ i h, hQ' j h'] at hr
    have hij : i < j := by
      revert hr
      cases σ <;> obtain rfl | rfl | rfl | rfl | rfl | rfl | rfl := fin_seven i <;>
        obtain rfl | rfl | rfl | rfl | rfl | rfl | rfl := fin_seven j <;> decide
    refine branchlet_lt hδ hij (fun e e' ↦ ?_) hu ht (hu'.trans ht'.symm) fun e e' hh ↦ ?_
    · subst e e'; simpa using h15 false h h'
    · subst e e'; exact htop false h h' (by simpa using hu'.symm.trans hh)
  · exact (branchX_mixed hδ hδ' (hA' j h').1 (hA' j h').2 (hB i h).1 (hB i h).2).1
      (by rw [← hQ i h, ← hR' j h']; exact hr)
  · exact (branchX_mixed hδ hδ' (hA i h).1 (hA i h).2 (hB' j h').1 (hB' j h').2).2
      (by rw [← hR i h, ← hQ' j h']; exact hr)
  · obtain ⟨u, hu, hu', ex⟩ := exists_param δ' (hA i h).1
    obtain ⟨t, ht, ht', ey⟩ := exists_param δ' (hA' j h').1
    simp only [branchX, ex, ey]
    rw [hR i h, hR' j h'] at hr
    have := branchlet_lt hδ' (show i < j from Fin.lt_def.2 (by omega))
      (fun e e' ↦ by subst e e'; simpa using h15 true h h') hu ht (hu'.trans ht'.symm)
      (fun e e' hh ↦ by subst e e'; exact htop true h h' (by simpa using hu'.symm.trans hh))
    linarith

/-! ### The straight parts -/

/-- The slope of the radius to a marked point, as abscissa by height. -/
def markSlope : Fin 3 → ℝ := ![-(4 / 3), 0, 4 / 3]

/-- The marked point towards which a branchlet runs at its lower end. -/
def lowMark : Fin 7 → Fin 3 := ![0, 1, 2, 1, 0, 1, 2]

/-- The marked point towards which a branchlet runs at its upper end. -/
def highMark : Fin 7 → Fin 3 := ![0, 1, 1, 1, 1, 1, 2]

/-- The abscissa of the centre of the hole under a branchlet. -/
def lowCentre : Fin 7 → ℝ := ![-2, -2, -2, 0, 2, 2, 2]

/-- Below its seam a branchlet is the radius to its marked point. -/
theorem abscissaAt_low (hδ : δ ∈ Icc 0 portOffset) {j : Fin 7} (hj : j ≠ 3)
    (hz : z ∈ branchDom j) (h : z ≤ seam j) :
    abscissaAt δ j z = lowCentre j + markSlope (lowMark j) * z := by
  obtain ⟨t, ht, rfl, e⟩ := exists_param δ hz
  rw [e]
  obtain rfl | rfl | rfl | rfl | rfl | rfl | rfl := fin_seven j <;>
    simp [arcAt, seam, lowCentre, lowMark, markSlope] at h hj ⊢
  · linarith [(side_bounds (δ := δ) ht).2.2.2.2.1 h]
  · exact (branchlet_leg_bounds hδ ht).2.2.2.1 h
  · linarith [(arch_bounds (δ := δ) ht).2.2.2.1 h]
  · obtain ⟨e, f, m⟩ := arch_mirror δ t
    linarith [(arch_bounds (δ := δ) (m ht)).2.2.2.1 (by linarith)]
  · obtain ⟨-, -, -, h', e, f⟩ := branchlet_leg_bounds (t := t) hδ ht
    linarith [h' (by linarith)]
  · obtain ⟨e, f, m⟩ := side_mirror δ t
    linarith [(side_bounds (δ := δ) (m ht)).2.2.2.2.1 (by linarith)]

/-- Near the large sphere a branchlet is the radius to its marked point. -/
theorem abscissaAt_high {j : Fin 7} (hj : j = 0 ∨ j = 3 ∨ j = 6) (hz : z ∈ branchDom j)
    (h : j ≠ 3 → 12 / 5 ≤ z) : abscissaAt δ j z = markSlope (highMark j) * z := by
  obtain ⟨t, ht, rfl, e⟩ := exists_param δ hz
  rw [e]
  rcases hj with rfl | rfl | rfl <;> simp [arcAt, highMark, markSlope] at h ⊢
  · linarith [(side_bounds (δ := δ) ht).2.2.2.2.2 h]
  · exact (stem_bounds (δ := δ) ht).1
  · obtain ⟨e, f, m⟩ := side_mirror δ t
    linarith [(side_bounds (δ := δ) (m ht)).2.2.2.2.2 (by linarith)]

theorem under_eq_some {j i : Fin 7} (h : under σ j = some i) :
    (i = 0 ∨ i = 3 ∨ i = 6) ∧ lowCentre j = holeCentre σ ∧ lowMark j = highMark i ∧ j ≠ 3 ∧
      (seam j = 1 ↔ i = 3) := by
  obtain rfl | rfl | rfl | rfl | rfl | rfl | rfl := fin_seven j <;> cases σ <;>
    simp [under] at h <;> subst h <;>
    simp [lowCentre, holeCentre, lowMark, highMark, seam] <;> norm_num

/-- Where an inner branchlet takes over an outer one the two have one abscissa. -/
theorem branchX_seam (hδ : δ ∈ Icc 0 portOffset) {j i : Fin 7} (h : under σ j = some i)
    (hj : z ∈ branchDom j) (hi : 4 * z ∈ branchDom i) (hz : z ≤ seam j)
    (hz' : i ≠ 3 → 3 / 5 ≤ z) :
    branchX σ δ δ' (true, i) z = branchX σ δ δ' (false, j) z := by
  obtain ⟨hi', hc, hm, hj3, -⟩ := under_eq_some h
  simp only [branchX]
  rw [abscissaAt_low hδ hj3 hj hz, hc, hm,
    abscissaAt_high hi' hi (fun e ↦ by linarith [hz' e])]
  ring

theorem continuousOn_branchX (f : Bool × Fin 7) :
    ContinuousOn (branchX σ δ δ' f) {z | (bif f.1 then 4 * z else z) ∈ branchDom f.2} := by
  obtain ⟨b, j⟩ := f
  cases b
  · exact (continuousOn_abscissaAt δ j).mono fun z hz ↦ branchDom_subset j hz
  · exact continuousOn_const.add (((continuousOn_abscissaAt δ' j).comp
      (continuous_const.mul continuous_id).continuousOn
      fun z hz ↦ branchDom_subset j hz).div_const 4)

/-- The abscissa of a strand is continuous. -/
theorem continuousOn_chainX (hδ : δ ∈ Icc 0 portOffset) (s : NestStrand) :
    ContinuousOn (chainX σ δ δ' s) (Icc (chainLo σ s) (chainHi s)) := by
  rcases s with j | q
  · rcases hu : under σ j with _ | i
    · refine ((continuousOn_branchX (σ := σ) (δ := δ) (δ' := δ') (false, j)).mono fun z hz ↦
      ?_).congr
        fun z hz ↦ by simp [chainX, follow, hu]
      exact ((follow_spec σ (s := .inl j) hz).2 j (by simp [follow, hu])).1
    · obtain ⟨hi', -, -, hj3, hs⟩ := under_eq_some hu
      have hw : chainLo σ (.inl j) ≤ seam j ∧ seam j < chainHi (.inl j) := by
        have := squareHalf_le
        have := squareHalf_pos
        obtain rfl | rfl | rfl | rfl | rfl | rfl | rfl := fin_seven j <;> cases σ <;>
          simp [under] at hu <;> subst hu <;>
          simp [chainLo, chainHi, seam, under, nestBottom, nestTop'] <;>
          constructor <;> linarith
      have hin : ∀ z ∈ Icc (chainLo σ (.inl j)) (seam j), 4 * z ∈ branchDom i := fun z hz ↦
        ((follow_spec σ (s := .inl j) ⟨hz.1, hz.2.trans hw.2.le⟩).1 i
          (by simp [follow, hu, hz.2])).1
      have hout : ∀ z ∈ Icc (seam j) (chainHi (.inl j)), z ∈ branchDom j := fun z hz ↦ by
        rcases hz.1.eq_or_lt with e | e
        · subst e
          obtain rfl | rfl | rfl | rfl | rfl | rfl | rfl := fin_seven j <;> cases σ <;>
            simp [under] at hu <;> simp [branchDom, seam] <;> norm_num <;>
            linarith [squareHalf_le]
        · exact ((follow_spec σ (s := .inl j) ⟨hw.1.trans hz.1, hz.2⟩).2 j
            (by simp [follow, not_le.2 e])).1
      rw [← Icc_union_Icc_eq_Icc hw.1 hw.2.le]
      refine ContinuousOn.union_of_isClosed ?_ ?_ isClosed_Icc isClosed_Icc
      · exact ((continuousOn_branchX (σ := σ) (δ := δ) (δ' := δ') (true, i)).mono hin).congr
          fun z hz ↦ by simp [chainX, follow, hu, hz.2]
      · refine ((continuousOn_branchX (σ := σ) (δ := δ) (δ' := δ') (false, j)).mono hout).congr
          fun z hz ↦ ?_
        rcases hz.1.eq_or_lt with e | e
        · subst e
          simp only [chainX, follow, hu, le_refl, if_true, Option.map_some, Option.getD_some]
          refine branchX_seam hδ hu (hout _ hz) (hin _ ⟨hw.1, le_rfl⟩) le_rfl fun _ ↦ ?_
          obtain rfl | rfl | rfl | rfl | rfl | rfl | rfl := fin_seven j <;>
            simp [seam] at hj3 ⊢ <;> norm_num
        · simp [chainX, follow, not_le.2 e]
  · refine ((continuousOn_branchX (σ := σ) (δ := δ) (δ' := δ') (true, innerAt q)).mono
      fun z hz ↦ ?_).congr fun z hz ↦ rfl
    exact ((follow_spec σ (s := .inr q) hz).1 _ rfl).1

end Canon.RoundPants
