import Canon.Other.Proofs.Lemmas.Skein.GFiniteness.SpanningBranches
import Canon.Other.Proofs.Lemmas.Skein.RibbonLevel.TurnSpans

/-!
# Spans of elementary tangles

In a strip of a slab between two walls, vertical strands, a crossing, a coupon with its legs, a
minimum and a maximum are spanned by arrangements that show them.

## Main definitions

* `Canon.Skein.RibbonLevel.slabStrip`: the part of a slab between two walls.

## Main results

* `Canon.Skein.RibbonLevel.exists_span_vertical`,
  `Canon.Skein.RibbonLevel.exists_span_elementary`.
-/

noncomputable section

open Set Filter Function Real
open scoped Manifold ContDiff Topology

namespace Canon.Skein.RibbonLevel

open RibbonExamples (Space framedPoint)

universe u v

variable {κ : Type u} {Coupon : List (TangleEnd κ) → List (TangleEnd κ) → Type v}

/-- The points between the walls from `α` to `β` and from `α'` to `β'`. -/
def slabStrip (a b α α' β β' : ℝ) : Set Space :=
  {z | wall a b α β (z 1) < z 0 ∧ z 0 < wall a b α' β' (z 1)}

variable {a b α α' β β' : ℝ}

/-- A wall between the walls of a strip runs in it. -/
lemma wall_mem_slabStrip {p r : ℝ} (hp : p ∈ Ioo α α') (hr : r ∈ Ioo β β') (y w : ℝ) :
    (!₂[wall a b p r y, y, w] : Space) ∈ slabStrip a b α α' β β' := by
  simp [slabStrip]
  exact ⟨wall_lt hp.1 hr.1, wall_lt hp.2 hr.2⟩

/-- Strands across a slab in one order at both faces, and no others, show vertical strands. -/
theorem exists_span_vertical (s : List (TangleEnd κ)) {P R : Fin s.length → ℝ} (hab : a < b)
    (hα : -1 ≤ α ∧ α' ≤ 1) (hβ : -1 ≤ β ∧ β' ≤ 1) (hP : StrictMono P) (hR : StrictMono R)
    (hPm : ∀ i, P i ∈ Ioo α α') (hRm : ∀ i, R i ∈ Ioo β β') :
    ∃ A : RibbonArrangement κ Coupon (𝓡 3) Space, IsSpan A s s P R a b ∧
      IsVertical A.picture s a b ∧ A.picture.points ⊆ slabStrip a b α α' β β' := by
  have hhi : a + 3 * (b - a) / 4 < b := by linarith
  let S : Fin s.length → StepStrand κ := fun i => slabStrand (s.get i) hab hhi (P i) (R i) 0
  let Q : Fin 0 → FlatSquare κ Coupon := Fin.elim0
  have hord : ∀ i j, i < j → ∀ y, (S i).x y < (S j).x y := fun i j hij y =>
    wall_lt (hP hij) (hR hij)
  have hne : ∀ i j, i ≠ j → ∀ y, (S i).point y ≠ (S j).point y := fun i j hij y he => by
    have e := congrArg (fun z : Space => z 0) he
    rcases lt_or_gt_of_ne hij with h | h
    exacts [(hord i j h y).ne e, (hord j i h y).ne e.symm]
  have hJ : (stepArrangement S Q).IsJoinable :=
    isJoinable_stepArrangement (fun i j hij y _ _ => hne i j hij y) (fun j => j.elim0)
      (fun _ _ _ j => j.elim0) (fun _ _ j => j.elim0) (fun x => x.1.elim0) fun _ _ c => c.elim0
  refine ⟨stepArrangement S Q, isSpan_stepArrangement hJ (fun i => ⟨le_rfl, le_rfl, fun y _ => ?_⟩)
    (fun c => c.elim0) id (fun j => isLineEnd_slabStrand_bottom) (fun i _ => ⟨i, rfl⟩) id
    (fun j => isLineEnd_slabStrand_top) (fun i _ => ⟨i, rfl⟩) fun i => ?_, ?_, ?_⟩
  · refine ⟨abs_wall_lt (abs_lt.2 ⟨hα.1.trans_lt (hPm i).1, (hPm i).2.trans_le hα.2⟩)
      (abs_lt.2 ⟨hβ.1.trans_lt (hRm i).1, (hRm i).2.trans_le hβ.2⟩), ?_⟩
    show |0 * slabBump a b y| < 1
    simp
  · have hend : ∀ d : Fin 2, (stepArrangement S Q).endPoint (i, d) ∉ {z | z 1 ∈ Ioo a b} := by
      intro d hm
      have hm' : (S i).height ((d : ℕ) : ℝ) ∈ Ioo a b := hm
      obtain ⟨e0, e1⟩ := (S i).height_zero_one
      cases hup : (S i).up <;> fin_cases d <;> simp [e0, e1, hup] at hm' <;>
        simp [S, slabStrand] at hm'
    exact ⟨fun _ h => absurd h (hend 1), fun _ h => absurd h (hend 0)⟩
  · rw [picture_stepArrangement,
      ← RibbonPicture.restrict_eq_self (P := stepPicture S Q) (U := univ) (subset_univ _)]
    exact isVertical_stepPicture ⟨fun i => ⟨rfl, le_rfl, le_rfl⟩, fun i j hij y _ => hord i j hij y⟩
      (fun _ _ _ => trivial) (fun i y hy _ => ⟨mem_range_self (f := id) i, hy⟩) fun j => j.elim0
  · rw [picture_stepArrangement]
    intro z hz
    rcases (mem_points_stepPicture S Q).1 hz with ⟨i, y, -, rfl⟩ | ⟨j, -⟩
    exacts [wall_mem_slabStrip (hPm i) (hRm i) y _, j.elim0]

/-- A wall takes each height once in the middle half. -/
lemma exists_crossing_height {p₀ p₁ r₀ r₁ : ℝ} (hab : a < b) (hp : p₀ < p₁) (hr : r₀ < r₁) :
    ∃ m ∈ Ioo a b, wall a b p₀ r₁ m = wall a b p₁ r₀ m ∧ 0 < slabBump a b m ∧
      (∀ y < m, wall a b p₀ r₁ y < wall a b p₁ r₀ y) ∧
      ∀ y, m < y → wall a b p₁ r₀ y < wall a b p₀ r₁ y := by
  set D : ℝ := (p₁ - p₀) + (r₁ - r₀) with hD
  have hD0 : 0 < D := by linarith
  set σ : ℝ := (p₁ - p₀) / D with hσ
  have hσ0 : 0 < σ := div_pos (by linarith) hD0
  have hσ1 : σ < 1 := by rw [hσ, div_lt_one hD0]; linarith
  obtain ⟨u, hu, hus⟩ : σ ∈ turnStep '' Ioo (1 / 4) (3 / 4) :=
    intermediate_value_Ioo (by norm_num) contDiff_turnStep.continuous.continuousOn
      ⟨by rw [turnStep_of_le le_rfl]; exact hσ0, by rw [turnStep_of_ge le_rfl]; exact hσ1⟩
  have hlo : ∀ v < u, turnStep v < σ := fun v hv => by
    rcases le_or_gt v (1 / 4) with h | h
    · rwa [turnStep_of_le h]
    · exact hus ▸ smoothTransition_strictMonoOn ⟨by linarith, by linarith [hu.2]⟩
        ⟨by linarith [hu.1], by linarith [hu.2]⟩ (by linarith)
  have hhi : ∀ v, u < v → σ < turnStep v := fun v hv => by
    rcases le_or_gt (3 / 4) v with h | h
    · rwa [turnStep_of_ge h]
    · exact hus ▸ smoothTransition_strictMonoOn ⟨by linarith [hu.1], by linarith [hu.2]⟩
        ⟨by linarith [hu.1], by linarith⟩ (by linarith)
  have hL : (0 : ℝ) < b - a := by linarith
  have hdiff : ∀ y, wall a b p₁ r₀ y - wall a b p₀ r₁ y =
      D * (σ - turnStep ((y - a) / (b - a))) := fun y => by
    simp only [wall]
    rw [mul_sub, hσ, mul_div_cancel₀ _ hD0.ne', hD]
    ring
  have hm : (a + u * (b - a) - a) / (b - a) = u := by field_simp; ring
  refine ⟨a + u * (b - a), ⟨by nlinarith [hu.1], by nlinarith [hu.2]⟩, ?_, ?_, fun y hy => ?_,
    fun y hy => ?_⟩
  · have := hdiff (a + u * (b - a))
    rw [hm, hus] at this
    linarith
  · simp only [slabBump, hm]
    exact mul_pos (smoothTransition.pos_of_pos (by linarith [hu.1]))
      (smoothTransition.pos_of_pos (by linarith [hu.2]))
  · have := mul_pos hD0 (sub_pos.2 (hlo ((y - a) / (b - a))
      (by rw [div_lt_iff₀ hL]; linarith)))
    linarith [hdiff y]
  · have := mul_pos hD0 (sub_pos.2 (hhi ((y - a) / (b - a))
      (by rw [lt_div_iff₀ hL]; linarith)))
    nlinarith [hdiff y]

/-- Two strands that change places in a strip show a crossing. -/
theorem exists_span_crossing (e₀ e₁ : TangleEnd κ) (o : Bool) {P : Fin [e₀, e₁].length → ℝ}
    {R : Fin [e₁, e₀].length → ℝ} (hab : a < b) (hα : -1 ≤ α ∧ α' ≤ 1) (hβ : -1 ≤ β ∧ β' ≤ 1)
    (hP : StrictMono P) (hR : StrictMono R) (hPm : ∀ i, P i ∈ Ioo α α')
    (hRm : ∀ i, R i ∈ Ioo β β') :
    ∃ A : RibbonArrangement κ Coupon (𝓡 3) Space, IsSpan A [e₀, e₁] [e₁, e₀] P R a b ∧
      IsElementary A.picture a b (.crossing e₀ e₁ o) ∧
      A.picture.points ⊆ slabStrip a b α α' β β' := by
  have hhi : a + 3 * (b - a) / 4 < b := by linarith
  let P₀ := P ⟨0, by simp⟩
  let P₁ := P ⟨1, by simp⟩
  let R₀ := R ⟨0, by simp⟩
  let R₁ := R ⟨1, by simp⟩
  obtain ⟨m, hm, hmeq, hbump, hlt, hgt⟩ := exists_crossing_height (p₀ := P₀) (p₁ := P₁) (r₀ := R₀)
    (r₁ := R₁) hab (hP (show (⟨0, by simp⟩ : Fin [e₀, e₁].length) < ⟨1, by simp⟩ from Nat.one_pos))
      (hR (show (⟨0, by simp⟩ : Fin [e₁, e₀].length) < ⟨1, by simp⟩ from Nat.one_pos))
  let δ : ℝ := bif o then 1 / 2 else -(1 / 2)
  let S : Fin 2 → StepStrand κ :=
    ![slabStrand e₀ hab hhi P₀ R₁ δ, slabStrand e₁ hab hhi P₁ R₀ 0]
  let Q : Fin 0 → FlatSquare κ Coupon := Fin.elim0
  have hS : ∀ i, (S i).lo = a ∧ (S i).hi = b := Fin.forall_fin_two.2 ⟨⟨rfl, rfl⟩, rfl, rfl⟩
  have hdepth : bif o then (S 1).w m < (S 0).w m else (S 0).w m < (S 1).w m := by
    show bif o then 0 * slabBump a b m < δ * slabBump a b m else
      δ * slabBump a b m < 0 * slabBump a b m
    cases o <;> simp [δ, hbump]
  have hne : ∀ y, (S 0).point y ≠ (S 1).point y := fun y he => by
    have e : wall a b P₀ R₁ y = wall a b P₁ R₀ y := congrArg (fun z : Space => z 0) he
    have ew : (S 0).w y = (S 1).w y := congrArg (fun z : Space => z 2) he
    rcases lt_trichotomy y m with h | rfl | h
    · exact (hlt y h).ne e
    · cases o <;> simp at hdepth <;> linarith
    · exact (hgt y h).ne e.symm
  have hJ : (stepArrangement S Q).IsJoinable :=
    isJoinable_stepArrangement (fun i j hij y _ _ => by
      fin_cases i <;> fin_cases j <;>
        first | exact absurd rfl hij | exact hne y | exact (hne y).symm)
      (fun j => j.elim0) (fun _ _ _ j => j.elim0) (fun _ _ j => j.elim0) (fun x => x.1.elim0)
      fun _ _ c => c.elim0
  have hmem : ∀ i, ∀ y, (S i).point y ∈ slabStrip a b α α' β β' :=
    Fin.forall_fin_two.2 ⟨fun y => wall_mem_slabStrip (hPm _) (hRm _) y _,
      fun y => wall_mem_slabStrip (hPm _) (hRm _) y _⟩
  refine ⟨stepArrangement S Q, isSpan_stepArrangement hJ (fun i => ⟨(hS i).1.ge, (hS i).2.le,
      fun y _ => ?_⟩) (fun c => c.elim0) (fun j => ⟨j, j.2⟩) ?_
      (fun i _ => ⟨⟨i, i.2⟩, rfl⟩) (fun j => (⟨j, j.2⟩ : Fin 2).rev) ?_
      (fun i _ => ⟨⟨i.rev, i.rev.2⟩, Fin.rev_rev i⟩) fun i => ?_, ?_, ?_⟩
  · fin_cases i
    · refine ⟨abs_wall_lt (abs_lt.2 ⟨hα.1.trans_lt (hPm _).1, (hPm _).2.trans_le hα.2⟩)
        (abs_lt.2 ⟨hβ.1.trans_lt (hRm _).1, (hRm _).2.trans_le hβ.2⟩), ?_⟩
      show |δ * slabBump a b y| < 1
      obtain ⟨h0, h1⟩ := slabBump_mem a b y
      cases o <;> simp [δ, abs_mul, abs_of_nonneg h0] <;> linarith
    · refine ⟨abs_wall_lt (abs_lt.2 ⟨hα.1.trans_lt (hPm _).1, (hPm _).2.trans_le hα.2⟩)
        (abs_lt.2 ⟨hβ.1.trans_lt (hRm _).1, (hRm _).2.trans_le hβ.2⟩), ?_⟩
      show |0 * slabBump a b y| < 1
      simp
  · rintro ⟨_ | _ | j, hj⟩
    exacts [isLineEnd_slabStrand_bottom (hab := hab) (hhi := hhi),
      isLineEnd_slabStrand_bottom (hab := hab) (hhi := hhi), absurd hj (by simp)]
  · rintro ⟨_ | _ | j, hj⟩
    exacts [isLineEnd_slabStrand_top (hab := hab) (hhi := hhi),
      isLineEnd_slabStrand_top (hab := hab) (hhi := hhi), absurd hj (by simp)]
  · have hend : ∀ d : Fin 2, (stepArrangement S Q).endPoint (i, d) ∉ {z | z 1 ∈ Ioo a b} := by
      intro d hm'
      have hm'' : (S i).height ((d : ℕ) : ℝ) ∈ Ioo a b := hm'
      obtain ⟨e0, e1⟩ := (S i).height_zero_one
      cases hup : (S i).up <;> fin_cases d <;> simp [e0, e1, hup, (hS i).1, (hS i).2] at hm''
    exact ⟨fun _ h => absurd h (hend 1), fun _ h => absurd h (hend 0)⟩
  · rw [picture_stepArrangement,
      ← RibbonPicture.restrict_eq_self (P := stepPicture S Q) (U := univ) (subset_univ _)]
    refine ⟨eq_empty_iff_forall_notMem.2 fun c hc => hc.1.elim fun j _ => j.elim0,
      fun i => (S i).point, m, hm, isStrands_stepPicture (k := id) (Fin.forall_fin_two.2
        ⟨⟨rfl, le_rfl, le_rfl⟩, rfl, le_rfl, le_rfl⟩) (fun _ _ _ => trivial)
        (fun i y hy _ => ⟨i, rfl, by rwa [(hS i).1, (hS i).2] at hy⟩) (fun i j y _ _ he => ?_),
      fun y hy => hlt y hy.2, fun y hy => hgt y hy.1, hmeq, hdepth⟩
    fin_cases i <;> fin_cases j <;>
      first | rfl | exact absurd he (hne y) | exact absurd he.symm (hne y)
  · rw [picture_stepArrangement]
    intro z hz
    rcases (mem_points_stepPicture S Q).1 hz with ⟨i, y, -, rfl⟩ | ⟨j, -⟩
    exacts [hmem i y, j.elim0]

/-- The legs of a coupon, one for each place. -/
def couponLeg {s t : List (TangleEnd κ)} {c₁ c₂ : ℝ} (hab : a < b)
    (hc₁ : a + 3 * (b - a) / 4 < c₁) (hc₂ : c₂ < b) (P : Fin s.length → ℝ) (R : Fin t.length → ℝ)
    (u : Fin s.length → ℝ) (v : Fin t.length → ℝ) : Fin (s.length + t.length) → StepStrand κ :=
  Fin.append (fun i => slabStrand (s.get i) hab hc₁ (P i) (u i) 0)
    fun j => slabStrand (t.get j) (a := c₂) (b := b) (hi := b) hc₂ (by linarith) (v j) (R j) 0

/-- A coupon with legs to the two faces in a strip shows a coupon. -/
theorem exists_span_coupon {s t : List (TangleEnd κ)} (box : Coupon s t) {P : Fin s.length → ℝ}
    {R : Fin t.length → ℝ} (hab : a < b) (hα : -1 ≤ α ∧ α' ≤ 1) (hβ : -1 ≤ β ∧ β' ≤ 1)
    (hββ' : β < β') (hP : StrictMono P) (hR : StrictMono R) (hPm : ∀ i, P i ∈ Ioo α α')
    (hRm : ∀ i, R i ∈ Ioo β β') :
    ∃ A : RibbonArrangement κ Coupon (𝓡 3) Space, IsSpan A s t P R a b ∧
      IsElementary A.picture a b (.coupon box) ∧ A.picture.points ⊆ slabStrip a b α α' β β' := by
  set lab : CouponLabel κ Coupon := ⟨s, t, box⟩ with hlab
  set c₁ : ℝ := a + 13 * (b - a) / 16 with hc₁
  set c₂ : ℝ := a + 15 * (b - a) / 16 with hc₂
  have hc1 : a + 3 * (b - a) / 4 < c₁ := by rw [hc₁]; linarith
  have hc12 : c₁ < c₂ := by rw [hc₁, hc₂]; linarith
  have hc2b : c₂ < b := by rw [hc₂]; linarith
  have hac : a < c₁ := by linarith
  let Q₀ : FlatSquare κ Coupon :=
    { corner := !₂[β + (β' - β) / 3, c₁, 0], width := (β' - β) / 3, height := c₂ - c₁, label := lab
      width_pos := by linarith, height_pos := by linarith }
  let Q : Fin 1 → FlatSquare κ Coupon := fun _ => Q₀
  let px : lab.Port → ℝ := fun p => β + (β' - β) / 3 + (β' - β) / 3 * (lab.portPoint p).1
  have hport : ∀ p : lab.Port, Q₀.map (lab.portPoint p) =
      !₂[px p, Sum.elim (fun _ => c₁) (fun _ => c₂) p, 0] := fun p => by
    ext k
    rcases p with p | p <;> fin_cases k <;>
      simp [FlatSquare.map, RibbonExamples.flatCoupon_apply, Q₀, px, CouponLabel.portPoint]
  have hpx : ∀ p, px p ∈ Ioo β β' := fun p => by
    obtain ⟨⟨h0, -⟩, h1, -⟩ := lab.portPoint_mem p
    simp at h0 h1
    constructor <;> simp only [px] <;> nlinarith
  have hu : StrictMono fun i : Fin s.length => px (.inl i) := fun i j hij => by
    have : ((i : ℕ) : ℝ) < (j : ℕ) := by exact_mod_cast hij
    have hw : 0 < (β' - β) / 3 := by linarith
    simp only [px, lab, CouponLabel.portPoint, Sum.elim_inl]
    gcongr
  have hv : StrictMono fun j : Fin t.length => px (.inr j) := fun i j hij => by
    have : ((i : ℕ) : ℝ) < (j : ℕ) := by exact_mod_cast hij
    have hw : 0 < (β' - β) / 3 := by linarith
    simp only [px, lab, CouponLabel.portPoint, Sum.elim_inr]
    gcongr
  let S := couponLeg hab hc1 hc2b P R (fun i => px (.inl i)) fun j => px (.inr j)
  have hSl : ∀ i, S (Fin.castAdd _ i) = slabStrand (s.get i) hab hc1 (P i) (px (.inl i)) 0 :=
    fun i => Fin.append_left _ _ i
  have hSr : ∀ j, S (Fin.natAdd _ j) = slabStrand (t.get j) (a := c₂) (b := b) (hi := b) hc2b
      (by linarith) (px (.inr j)) (R j) 0 := fun j => Fin.append_right _ _ j
  have hbd : ∀ i, a ≤ (S i).lo ∧ (S i).hi ≤ b ∧ ∀ y ∈ Icc (S i).lo (S i).hi,
      (S i).point y ∈ slabStrip a b α α' β β' ∧ |(S i).x y| < 1 ∧ (S i).w y = 0 := by
    refine Fin.addCases (fun i => ?_) fun j => ?_
    · rw [hSl]
      refine ⟨le_rfl, by show c₁ ≤ b; linarith, fun y _ => ⟨wall_mem_slabStrip (hPm i) (hpx _) y _,
        abs_wall_lt (abs_lt.2 ⟨hα.1.trans_lt (hPm i).1, (hPm i).2.trans_le hα.2⟩)
          (abs_lt.2 ⟨hβ.1.trans_lt (hpx _).1, (hpx _).2.trans_le hβ.2⟩), zero_mul _⟩⟩
    · rw [hSr]
      refine ⟨by show a ≤ c₂; linarith, le_rfl, fun y hy => ⟨?_,
        abs_wall_lt (abs_lt.2 ⟨hβ.1.trans_lt (hpx _).1, (hpx _).2.trans_le hβ.2⟩)
          (abs_lt.2 ⟨hβ.1.trans_lt (hRm j).1, (hRm j).2.trans_le hβ.2⟩), zero_mul _⟩⟩
      have hy' : a + 3 * (b - a) / 4 ≤ y := by
        have h1 : c₂ ≤ y := hy.1
        linarith
      simp [slabStrip, StepStrand.point, slabStrand, wall_of_ge hab hy']
      have hc : ∀ c : ℝ, wall c₂ b c c y = c := fun c => by simp [wall]
      exact ⟨(hc β).symm.trans_lt (wall_lt (hpx _).1 (hRm j).1),
        (wall_lt (hpx _).2 (hRm j).2).trans_eq (hc β')⟩
  have hsb : ∀ i y, y ∈ Icc (S (Fin.castAdd t.length i)).lo (S (Fin.castAdd t.length i)).hi →
      y ∈ Icc a c₁ := fun i y hy => by rwa [hSl] at hy
  have htb : ∀ j y, y ∈ Icc (S (Fin.natAdd s.length j)).lo (S (Fin.natAdd s.length j)).hi →
      y ∈ Icc c₂ b := fun j y hy => by rwa [hSr] at hy
  have hxs : ∀ i i', i < i' → ∀ y, (S (Fin.castAdd t.length i)).x y <
      (S (Fin.castAdd t.length i')).x y := fun i i' h y => by
    rw [hSl, hSl]
    exact wall_lt (hP h) (hu h)
  have hxt : ∀ j j', j < j' → ∀ y, (S (Fin.natAdd s.length j)).x y <
      (S (Fin.natAdd s.length j')).x y := fun j j' h y => by
    rw [hSr, hSr]
    exact wall_lt (hv h) (hR h)
  have hne : ∀ i j, i ≠ j → ∀ y ∈ Icc (S i).lo (S i).hi, y ∈ Icc (S j).lo (S j).hi →
      (S i).point y ≠ (S j).point y := by
    intro i j
    refine Fin.addCases (fun i => ?_) (fun i => ?_) i <;>
      refine Fin.addCases (fun j => ?_) (fun j => ?_) j <;> intro hij y hy hy' he
    · have e := congrArg (fun z : Space => z 0) he
      rcases lt_or_gt_of_ne (fun e' : i = j => hij (congrArg _ e')) with h | h
      exacts [(hxs i j h y).ne e, (hxs j i h y).ne e.symm]
    · linarith [(hsb i y hy).2, (htb j y hy').1]
    · linarith [(hsb j y hy').2, (htb i y hy).1]
    · have e := congrArg (fun z : Space => z 0) he
      rcases lt_or_gt_of_ne (fun e' : i = j => hij (congrArg _ e')) with h | h
      exacts [(hxt i j h y).ne e, (hxt j i h y).ne e.symm]
  have hsqy : ∀ q ∈ Icc (0 : ℝ × ℝ) 1, Q₀.map q 0 ∈ Icc (β + (β' - β) / 3)
      (β + (β' - β) / 3 + (β' - β) / 3) ∧ Q₀.map q 1 ∈ Icc c₁ c₂ ∧ Q₀.map q 2 = 0 := fun q hq => by
    obtain ⟨h0, h1, h2⟩ := Q₀.map_mem ⟨q, hq⟩
    simp only [Q₀] at h0 h1 h2 ⊢
    simp at h0 h1 h2
    exact ⟨h0, h1, h2⟩
  -- the ends of the legs at the places
  have hptl : ∀ i, (stepArrangement S Q).endPoint (Fin.castAdd _ i, topEnd (s.get i)) =
      (stepArrangement S Q).portAt ⟨(0 : Fin 1), .inl i⟩ := fun i => by
    show ((S (Fin.castAdd _ i)).band _).proj = Q₀.map (lab.portPoint (.inl i))
    rw [hSl, isLineEnd_slabStrand_top.proj_eq, hport]
    rfl
  have hptr : ∀ j, (stepArrangement S Q).endPoint (Fin.natAdd _ j, bottomEnd (t.get j)) =
      (stepArrangement S Q).portAt ⟨(0 : Fin 1), .inr j⟩ := fun j => by
    show ((S (Fin.natAdd _ j)).band _).proj = Q₀.map (lab.portPoint (.inr j))
    rw [hSr, isLineEnd_slabStrand_bottom.proj_eq, hport]
    rfl
  have hface : ∀ i (d : Fin 2), ((S i).height ((d : ℕ) : ℝ) ∈ Icc c₁ c₂ ∨
      (S i).height ((d : ℕ) : ℝ) ∈ Ioo a b) → (∃ k, i = Fin.castAdd _ k ∧ d = topEnd (s.get k)) ∨
      ∃ k, i = Fin.natAdd _ k ∧ d = bottomEnd (t.get k) := by
    intro i d
    refine Fin.addCases (fun k => ?_) (fun k => ?_) i <;> intro h
    · refine .inl ⟨k, rfl, ?_⟩
      obtain ⟨e0, e1⟩ := (S (Fin.castAdd t.length k)).height_zero_one
      rw [hSl] at h e0 e1
      cases hup : (s.get k).2 <;> fin_cases d <;>
        simp only [slabStrand, hup, topEnd, cond_true, cond_false, Fin.zero_eta, Fin.mk_one,
          Nat.cast_zero, Nat.cast_one] at e0 e1 h ⊢ <;>
        rcases h with h | h <;> linarith [h.1, e0, e1]
    · refine .inr ⟨k, rfl, ?_⟩
      obtain ⟨e0, e1⟩ := (S (Fin.natAdd s.length k)).height_zero_one
      rw [hSr] at h e0 e1
      cases hup : (t.get k).2 <;> fin_cases d <;>
        simp only [slabStrand, hup, bottomEnd, cond_true, cond_false, Fin.zero_eta, Fin.mk_one,
          Nat.cast_zero, Nat.cast_one] at e0 e1 h ⊢ <;>
        rcases h with h | h <;> linarith [h.2, e0, e1]
  have hint : ∀ i (d : Fin 2), ((S i).height ((d : ℕ) : ℝ) ∈ Icc c₁ c₂ ∨
      (S i).height ((d : ℕ) : ℝ) ∈ Ioo a b) → (stepArrangement S Q).IsAttached (i, d) := by
    intro i d h
    rcases hface i d h with ⟨k, rfl, rfl⟩ | ⟨k, rfl, rfl⟩
    exacts [⟨_, hptl k⟩, ⟨_, hptr k⟩]
  have hinner : ∀ i, ∀ u ∈ Ioo (0 : ℝ) 1, ((S i).band u).proj 1 ∉ Icc c₁ c₂ := by
    intro i u hu' hm
    have hm' : (S i).height u ∈ Icc c₁ c₂ := hm
    rw [StepStrand.height_eq] at hm'
    revert hm'
    refine Fin.addCases (fun k => ?_) (fun k => ?_) i
    · rw [hSl]
      cases hup : (s.get k).2 <;> simp only [StepStrand.rate, slabStrand, hup, cond_true,
        cond_false] <;> intro h <;> nlinarith [h.1, hu'.1, hu'.2]
    · rw [hSr]
      cases hup : (t.get k).2 <;> simp only [StepStrand.rate, slabStrand, hup, cond_true,
        cond_false] <;> intro h <;> nlinarith [h.2, hu'.1, hu'.2]
  have hJ : (stepArrangement S Q).IsJoinable := by
    refine isJoinable_stepArrangement hne (fun j j' => Subsingleton.elim j j') ?_ ?_ ?_ ?_
    · rintro i u hu' j ⟨q, hq, e⟩
      exact hinner i u hu' (congrArg (fun z : Space => z 1) e ▸ (hsqy q hq).2.1)
    · rintro ⟨i, d⟩ hn j ⟨q, hq, e⟩
      exact hn (hint i d (.inl ((show Q₀.map q 1 = (S i).height ((d : ℕ) : ℝ) from
        congrArg (fun z : Space => z 1) e) ▸ (hsqy q hq).2.1)))
    · rintro ⟨c, p⟩
      obtain rfl : c = (0 : Fin 1) := Subsingleton.elim (α := Fin 1) _ _
      rcases p with k | k
      exacts [⟨_, hptl k⟩, ⟨_, hptr k⟩]
    · intro i d c p he
      obtain rfl : c = 0 := Subsingleton.elim _ _
      have hh : (S i).height ((d : ℕ) : ℝ) ∈ Icc c₁ c₂ := by
        have h := congrArg (fun z : Space => z 1) he
        exact (show (S i).height ((d : ℕ) : ℝ) = Q₀.map (lab.portPoint p) 1 from h) ▸
          (hsqy _ (lab.portPoint_mem p)).2.1
      have hvel : ∀ (T : StepStrand κ) (d : Fin 2), (velocityIn T.band (Icc 0 1)
          ((d : ℕ) : ℝ) : Space) = T.rate • T.slope (T.height ((d : ℕ) : ℝ)) := fun T d =>
        T.velocity_band (arcEnd_mem_Icc d)
      have hd : ∀ w : ℝ × ℝ, differential 𝓘(ℝ, ℝ × ℝ) (𝓡 3) Q₀.map (lab.portPoint p) w =
          ((β' - β) / 3 * w.1) • EuclideanSpace.single 0 1 +
            ((c₂ - c₁) * w.2) • EuclideanSpace.single 1 1 := fun w =>
        RibbonExamples.differential_flatCoupon _ _ _ _ w
      have hw3 : (0 : ℝ) < (β' - β) / 3 := by linarith
      have hh3 : (0 : ℝ) < c₂ - c₁ := by linarith
      have fin : ∀ (T : StepStrand κ), T.width = 1 →
          T.slope (T.height ((d : ℕ) : ℝ)) = EuclideanSpace.single 1 1 →
          T.colour = (lab.portEnd p).1 → T.up = (lab.portEnd p).2 →
          decide (d = 1) = lab.arrives p →
          AttachesAt T.band T.colour d Q₀.map lab p := by
        intro T hT hsl hcol hup harr
        have hr := T.rate_pos
        refine ⟨hcol, harr, T.rate / (c₂ - c₁),
          (bif T.up then -1 else 1) / ((β' - β) / 3), ?_, ?_, ?_, ?_⟩
        · cases h : T.up <;> simp [h] at hr <;> simp [← hup, h] <;>
            [exact div_neg_of_neg_of_pos hr hh3; exact div_pos hr hh3]
        · cases h : T.up <;> simp [h] at hr ⊢
          · exact mul_neg_of_neg_of_pos (div_neg_of_neg_of_pos hr hh3) (by positivity)
          · exact mul_neg_of_pos_of_neg (div_pos hr hh3) (div_neg_of_neg_of_pos (by norm_num) hw3)
        · show (velocityIn T.band (Icc 0 1) ((d : ℕ) : ℝ) : Space) = _
          rw [hvel T d, hsl, hd]
          simp [smul_smul, div_mul_cancel₀ _ hh3.ne']
        · show (T.framing : Space) = _
          rw [hd]
          cases h : T.up <;> simp [StepStrand.framing, h, hT, smul_smul, (sub_pos.2 hββ').ne']
      rcases hface i d (.inl hh) with ⟨k, rfl, rfl⟩ | ⟨k, rfl, rfl⟩
      · obtain rfl : p = .inl k := by
          have e := (he.symm.trans (hptl k))
          change Q₀.map (lab.portPoint p) = Q₀.map (lab.portPoint (.inl k)) at e
          exact lab.portPoint_injective (RibbonExamples.flatCoupon_injective _ hw3.ne' hh3.ne' e)
        have hT := hSl k
        refine hT ▸ fin _ rfl ?_ rfl rfl ?_
        · rw [show (slabStrand (s.get k) hab hc1 (P k) (px (.inl k)) 0).height
              ((topEnd (s.get k) : ℕ) : ℝ) = c₁ by
            simpa [StepStrand.band] using congrArg (fun z : Space => z 1)
              (isLineEnd_slabStrand_top (e := s.get k) (hab := hab) (hhi := hc1) (x₀ := P k)
                (x₁ := px (.inl k)) (δ := 0)).proj_eq]
          ext n
          have hf := (slabStrand (s.get k) hab hc1 (P k) (px (.inl k)) 0).flat_hi
          fin_cases n <;> simp [StepStrand.slope] <;> first | exact hf.1 | exact hf.2
        · show decide ((bif (s.get k).2 then (1 : Fin 2) else 0) = 1) = (s.get k).2
          cases (s.get k).2 <;> rfl
      · obtain rfl : p = .inr k := by
          have e := (he.symm.trans (hptr k))
          change Q₀.map (lab.portPoint p) = Q₀.map (lab.portPoint (.inr k)) at e
          exact lab.portPoint_injective (RibbonExamples.flatCoupon_injective _ hw3.ne' hh3.ne' e)
        have hT := hSr k
        refine hT ▸ fin _ rfl ?_ rfl rfl ?_
        · rw [show (slabStrand (t.get k) (a := c₂) (b := b) (hi := b) hc2b (by linarith)
              (px (.inr k)) (R k) 0).height ((bottomEnd (t.get k) : ℕ) : ℝ) = c₂ by
            simpa [StepStrand.band] using congrArg (fun z : Space => z 1)
              (isLineEnd_slabStrand_bottom (e := t.get k) (hab := hc2b) (hi := b)
                (hhi := by linarith) (x₀ := px (.inr k)) (x₁ := R k) (δ := 0)).proj_eq]
          ext n
          have hf := (slabStrand (t.get k) (a := c₂) (b := b) (hi := b) hc2b (by linarith)
              (px (.inr k)) (R k) 0).flat_lo
          fin_cases n <;> simp [StepStrand.slope] <;> first | exact hf.1 | exact hf.2
        · show decide ((bif (t.get k).2 then (0 : Fin 2) else 1) = 1) = !(t.get k).2
          cases (t.get k).2 <;> rfl
  refine ⟨stepArrangement S Q, isSpan_stepArrangement hJ (fun i => ⟨(hbd i).1, (hbd i).2.1,
      fun y hy => ⟨((hbd i).2.2 y hy).2.1, by rw [((hbd i).2.2 y hy).2.2]; simp⟩⟩) ?_
      (Fin.castAdd _) (fun i => ?_) ?_ (Fin.natAdd _) (fun j => ?_) ?_ fun i => ?_, ?_, ?_⟩
  · intro c q hq
    obtain ⟨h0, h1, h2⟩ := hsqy q hq
    show |Q₀.map q 0| < 1 ∧ Q₀.map q 1 ∈ Ioo a b ∧ |Q₀.map q 2| < 1
    exact ⟨abs_lt.2 ⟨by linarith [h0.1], by linarith [h0.2]⟩,
      ⟨by linarith [h1.1], by linarith [h1.2]⟩, by simp [h2]⟩
  · rw [hSl]
    exact isLineEnd_slabStrand_bottom
  · refine Fin.addCases (fun k _ => ⟨k, rfl⟩) fun k hk => ?_
    rw [hSr] at hk
    change c₂ = a at hk
    linarith
  · rw [hSr]
    exact isLineEnd_slabStrand_top
  · refine Fin.addCases (fun k hk => ?_) fun k _ => ⟨k, rfl⟩
    rw [hSl] at hk
    change c₁ = b at hk
    linarith
  · exact ⟨fun hn h => absurd (hint i 1 (.inr h)) hn, fun hn h => absurd (hint i 0 (.inr h)) hn⟩
  · have hun : (stepArrangement S Q).picture = (stepPicture S Q).restrict univ := by
      rw [picture_stepArrangement, RibbonPicture.restrict_eq_self (subset_univ _)]
    rw [hun]
    refine ⟨Q₀.corner, Q₀.width, Q₀.height, fun i => (S i).point, Q₀.width_pos, Q₀.height_pos,
      by simpa [Q₀] using hac, by simp [Q₀]; linarith, ?_, isStrands_stepPicture (k := id) ?_
        (fun _ _ _ => trivial) (fun i y hy _ => ⟨i, rfl, ?_⟩) (fun i j y hy hy' he => ?_),
      fun i => ?_, fun j => ?_, fun i i' hii y _ => hxs i i' hii y,
      fun j j' hjj y _ => hxt j j' hjj y⟩
    · refine eq_singleton_iff_unique_mem.2 ⟨⟨⟨(0 : Fin 1), rfl⟩, ⟨0, by simp⟩, trivial⟩, ?_⟩
      rintro _ ⟨⟨j, rfl⟩, -⟩
      rfl
    · refine Fin.addCases (fun k => ?_) fun k => ?_
      · simp [hSl, slabStrand, Q₀]
      · simp [hSr, slabStrand, Q₀]
    · revert hy
      refine Fin.addCases (fun k => ?_) (fun k => ?_) i
      · simp [hSl, slabStrand, Q₀]
      · simp [hSr, slabStrand, Q₀]
    · by_cases hij : i = j
      · rw [hij]
      refine absurd he (hne i j hij y ?_ ?_)
      · revert hy
        refine Fin.addCases (fun k => ?_) (fun k => ?_) i <;> simp [hSl, hSr, slabStrand, Q₀] <;>
          intro h1 h2 <;> constructor <;> linarith
      · revert hy'
        refine Fin.addCases (fun k => ?_) (fun k => ?_) j <;> simp [hSl, hSr, slabStrand, Q₀]
    · show (S (Fin.castAdd _ i)).point c₁ = _
      rw [hSl]
      refine Eq.trans ?_ (hport (.inl i)).symm
      simp [StepStrand.point, slabStrand, wall_of_ge hab hc1.le]
    · show (S (Fin.natAdd _ j)).point (c₁ + (c₂ - c₁)) = _
      rw [hSr, add_sub_cancel]
      refine Eq.trans ?_ (hport (.inr j)).symm
      simp [StepStrand.point, slabStrand,
        wall_of_le hc2b (show c₂ ≤ c₂ + (b - c₂) / 4 by linarith)]
  · rw [picture_stepArrangement]
    intro z hz
    rcases (mem_points_stepPicture S Q).1 hz with ⟨i, y, hy, rfl⟩ | ⟨j, q, rfl⟩
    · exact ((hbd i).2.2 y hy).1
    · obtain ⟨h0, h1, -⟩ := hsqy q q.2
      show wall a b α β (Q₀.map q 1) < Q₀.map q 0 ∧ Q₀.map q 0 < wall a b α' β' (Q₀.map q 1)
      rw [wall_of_ge hab (by linarith [h1.1]), wall_of_ge hab (by linarith [h1.1])]
      constructor <;> linarith [h0.1, h0.2]

/-- Every elementary tangle is shown by a span in a strip. -/
theorem exists_span_elementary (g : SlicedTangle.Generator κ Coupon) {P : Fin g.src.length → ℝ}
    {R : Fin g.tgt.length → ℝ} (hab : a < b) (hα : -1 ≤ α ∧ α' ≤ 1) (hβ : -1 ≤ β ∧ β' ≤ 1)
    (hββ' : β < β') (hP : StrictMono P) (hR : StrictMono R) (hPm : ∀ i, P i ∈ Ioo α α')
    (hRm : ∀ i, R i ∈ Ioo β β') :
    ∃ A : RibbonArrangement κ Coupon (𝓡 3) Space, IsSpan A g.src g.tgt P R a b ∧
      IsElementary A.picture a b g ∧ A.picture.points ⊆ slabStrip a b α α' β β' := by
  cases g with
  | crossing e₀ e₁ o => exact exists_span_crossing e₀ e₁ o hab hα hβ hP hR hPm hRm
  | cup e =>
    obtain ⟨A, h1, h2, h3⟩ := exists_span_cup (Coupon := Coupon) e (R := R) (P := P) hab
      (hR Nat.one_pos) fun i =>
        abs_lt.2 ⟨hβ.1.trans_lt (hRm i).1, (hRm i).2.trans_le hβ.2⟩
    refine ⟨A, h1, h2, fun z hz => ?_⟩
    obtain ⟨hz0, hz1⟩ := h3 z hz
    show wall a b α β (z 1) < z 0 ∧ z 0 < wall a b α' β' (z 1)
    rw [wall_of_ge hab (by linarith), wall_of_ge hab (by linarith)]
    exact ⟨(hRm _).1.trans_le hz0.1, hz0.2.trans_lt (hRm _).2⟩
  | cap e =>
    obtain ⟨A, h1, h2, h3⟩ := exists_span_cap (Coupon := Coupon) e (P := P) (R := R) hab
      (hP Nat.one_pos) fun i =>
        abs_lt.2 ⟨hα.1.trans_lt (hPm i).1, (hPm i).2.trans_le hα.2⟩
    refine ⟨A, h1, h2, fun z hz => ?_⟩
    obtain ⟨hz0, hz1⟩ := h3 z hz
    show wall a b α β (z 1) < z 0 ∧ z 0 < wall a b α' β' (z 1)
    rw [wall_of_le hab (by linarith), wall_of_le hab (by linarith)]
    exact ⟨(hPm _).1.trans_le hz0.1, hz0.2.trans_lt (hPm _).2⟩
  | coupon box => exact exists_span_coupon box hab hα hβ hββ' hP hR hPm hRm

end Canon.Skein.RibbonLevel
