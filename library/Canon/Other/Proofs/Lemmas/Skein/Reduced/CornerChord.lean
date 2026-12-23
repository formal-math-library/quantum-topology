import Canon.Other.Proofs.Lemmas.Skein.Bigon.Chords
import Canon.Other.Proofs.Lemmas.Skein.Reduced.WedgeTangle
import Canon.Other.Proofs.Lemmas.Skein.TangleSupport

/-!
# Corner arcs as chords in strip coordinates

A chord about a corner runs along a half circle, from the part of the edge before the marked
point to the part after it. Chords whose ends have heights in one order are isotopic, the corner
arc is one of them and a product of two of them is a pair of chords.

## Main definitions

* `Canon.Skein.IsCornerChart.chordArc`

## Main results

* `Canon.Skein.IsCornerChart.isIsotopic_cornerArc_chordArc`
* `Canon.Skein.IsCornerChart.stack_chordArc_isIsotopic`
-/

noncomputable section

open Set Real
open scoped Manifold ContDiff

namespace Canon.Skein

open Bigon (StripCurve chordCurve IsProfile IsChordData lateRamp isProfile_lateRamp coordSet endSet)

/-- Chords of which all ends differ in height form a tangle about a corner. -/
lemma isWedgeTangle_chords {m : ℕ} {ρ : ℝ → ℝ} (hρ : IsProfile ρ) {y a b : Fin m → ℝ}
    (h : IsChordData y a b) (hab : ∀ i j, a i ≠ b j) :
    IsWedgeTangle fun i => chordCurve ρ (y i) (a i) (b i) where
  isStripTangle := Bigon.isStripTangle_chords hρ h
  heights_ne := by
    rintro ⟨i, c⟩ ⟨j, c'⟩ hne
    cases c <;> cases c' <;> simp [chordCurve, endTime, hρ.zero, hρ.one]
    · exact h.left_inj.ne fun e => hne (by rw [e])
    · exact hab i j
    · exact (hab j i).symm
    · exact h.right_inj.ne fun e => hne (by rw [e])

/-- The data of one chord. -/
lemma isChordData_single {y a b : ℝ} (ha : a ∈ Ioo (0 : ℝ) 1) (hb : b ∈ Ioo (0 : ℝ) 1) :
    IsChordData (fun _ : Fin 1 => y) (fun _ => a) fun _ => b :=
  ⟨fun _ => ha, fun _ => hb, Function.injective_of_subsingleton _,
    Function.injective_of_subsingleton _, fun i j h => absurd (Subsingleton.elim i j) h⟩

/-- One chord whose ends differ in height forms a tangle about a corner. -/
lemma isWedgeTangle_chord {ρ : ℝ → ℝ} (hρ : IsProfile ρ) (y : ℝ) {a b : ℝ}
    (ha : a ∈ Ioo (0 : ℝ) 1) (hb : b ∈ Ioo (0 : ℝ) 1) (hab : a ≠ b) :
    IsWedgeTangle fun _ : Fin 1 => chordCurve ρ y a b :=
  isWedgeTangle_chords hρ (isChordData_single ha hb) fun _ _ => hab

/-- The height profile of the half circle with height rising with the second coordinate. -/
lemma isProfile_cosRamp : IsProfile fun t => (1 - cos (π * t)) / 2 :=
  ⟨by fun_prop, by simp, by simp, fun t _ => ⟨by linarith [cos_le_one (π * t)],
    by linarith [neg_one_le_cos (π * t)]⟩⟩

namespace IsCornerChart

variable {S : MarkedSurface} {p : S.carrier} {ψ : EuclideanHalfSpace 2 → S.carrier}
  (hψ : IsCornerChart S p ψ)

/-- Chords with the same orders of the heights of their ends are isotopic, provided that two
chords in the same order on both edges stay so and others keep different positions. -/
lemma isIsotopic_chords {m : ℕ} {ρ : ℝ → ℝ} (hρ : IsProfile ρ) {y a b y' a' b' : Fin m → ℝ}
    (h : IsWedgeTangle fun i => chordCurve ρ (y i) (a i) (b i))
    (h' : IsWedgeTangle fun i => chordCurve ρ (y' i) (a' i) (b' i)) {r r' : ℝ} (hr : 0 < r)
    (hr' : 0 < r') (ν μ : Fin m → ℤˣ) (hd : IsChordData y a b) (hd' : IsChordData y' a' b')
    (hsep : ∀ i j, a i < a j → a' i < a' j ∧ b i < b j ∧ b' i < b' j)
    (hab : ∀ i j, (a i < b j ∧ a' i < b' j) ∨ (b j < a i ∧ b' j < a' i)) :
    (hψ.wedgeStated h hr ν μ).IsIsotopic (hψ.wedgeStated h' hr' ν μ) := by
  refine hψ.isIsotopic_wedgeStated h h' hr hr' ν μ fun s hs => ?_
  simp only [Bigon.mix_chordCurve]
  refine isWedgeTangle_chords hρ ⟨fun i => Bigon.convex_mem hs (hd.left_mem i) (hd'.left_mem i),
    fun i => Bigon.convex_mem hs (hd.right_mem i) (hd'.right_mem i),
    Bigon.convex_injective hs hd.left_inj fun i j e => (hsep i j e).1,
    Bigon.convex_injective hs hd.right_inj fun i j e => ?_, fun i j hij => .inr ?_⟩ fun i j => ?_
  · rcases lt_trichotomy (a i) (a j) with h1 | h1 | h1
    · exact (hsep i j h1).2.2
    · exact absurd e (by rw [hd.left_inj h1]; exact lt_irrefl _)
    · exact absurd e (hsep j i h1).2.1.le.not_gt
  · rcases lt_or_gt_of_ne (hd.left_inj.ne hij) with h1 | h1
    · exact .inl ⟨Bigon.convex_lt hs h1 (hsep i j h1).1,
        Bigon.convex_lt hs (hsep i j h1).2.1 (hsep i j h1).2.2⟩
    · exact .inr ⟨Bigon.convex_lt hs h1 (hsep j i h1).1,
        Bigon.convex_lt hs (hsep j i h1).2.1 (hsep j i h1).2.2⟩
  · rcases hab i j with ⟨h1, h2⟩ | ⟨h1, h2⟩
    exacts [(Bigon.convex_lt hs h1 h2).ne, (Bigon.convex_lt hs h1 h2).ne']

/-- The half circle of radius `e^y` about the marked point with height `hb` at the end on the edge
before it and `ha` at the end on the edge after it, signed `ε'` and `ε`. -/
@[reducible] def chordArc (y : ℝ) {hb ha : ℝ} (hhb : hb ∈ Ioo (0 : ℝ) 1) (hha : ha ∈ Ioo (0 : ℝ) 1)
    (hne : hb ≠ ha) (ε ε' : ℤˣ) : StatedTangle S.punctured :=
  hψ.wedgeStated (isWedgeTangle_chord isProfile_lateRamp y hhb hha hne) one_pos (fun _ => ε')
    fun _ => ε

/-- Chords with the same order of the heights of their ends are isotopic. -/
lemma isIsotopic_chordArc {y y' hb ha hb' ha' : ℝ} (hhb : hb ∈ Ioo (0 : ℝ) 1)
    (hha : ha ∈ Ioo (0 : ℝ) 1) (hne : hb ≠ ha) (hhb' : hb' ∈ Ioo (0 : ℝ) 1)
    (hha' : ha' ∈ Ioo (0 : ℝ) 1) (hne' : hb' ≠ ha') (hord : hb < ha ↔ hb' < ha') (ε ε' : ℤˣ) :
    (hψ.chordArc y hhb hha hne ε ε').IsIsotopic (hψ.chordArc y' hhb' hha' hne' ε ε') := by
  refine hψ.isIsotopic_chords isProfile_lateRamp _ _ _ _ _ _ (isChordData_single hhb hha)
    (isChordData_single hhb' hha') (fun _ _ h => absurd h (lt_irrefl _)) fun _ _ => ?_
  rcases lt_or_gt_of_ne hne with h | h
  · exact .inl ⟨h, hord.1 h⟩
  · exact .inr ⟨h, (lt_or_gt_of_ne hne').resolve_left fun h' => (hord.2 h').not_gt h⟩

/-- The corner arc is a chord. -/
theorem isIsotopic_cornerArc_chordArc (y : ℝ) {hb ha : ℝ} (hhb : hb ∈ Ioo (0 : ℝ) 1)
    (hha : ha ∈ Ioo (0 : ℝ) 1) (hlt : ha < hb) (ε ε' : ℤˣ) :
    (hψ.cornerArc ε ε').IsIsotopic (hψ.chordArc y hhb hha hlt.ne' ε ε') := by
  have h34 : (3 / 4 : ℝ) ∈ Ioo (0 : ℝ) 1 := by norm_num
  have h14 : (1 / 4 : ℝ) ∈ Ioo (0 : ℝ) 1 := by norm_num
  have hne : (3 / 4 : ℝ) ≠ 1 / 4 := by norm_num
  let γ := hψ.wedgeStated (isWedgeTangle_chord isProfile_cosRamp (-log 2) h34 h14 hne) one_pos
    (fun _ => ε') (fun _ => ε)
  have e : ∀ t ∈ Icc (0 : ℝ) 1, (hψ.cornerArc ε ε').arc (0 : Fin 1) (1 - t) = γ.arc 0 t := by
    intro t ht
    have ht' : 1 - t ∈ Icc (0 : ℝ) 1 := ⟨by linarith [ht.2], by linarith [ht.1]⟩
    have hb' : cornerBand (1 - t) = verticalPoint (wedgeX t (-log 2)) (wedgeY t (-log 2))
        (3 / 4 + (1 - cos (π * t)) / 2 * (1 / 4 - 3 / 4)) 1 := by
      simp only [cornerBand, wedgeX, wedgeY, exp_neg, exp_log two_pos,
        show π * (1 - t) = π - π * t by ring, sin_pi_sub, cos_pi_sub]
      congr 1 <;> ring
    refine framedPoint_ext (Prod.ext (Subtype.ext ?_) ?_) ?_
    · show (insertPoint ψ (1 / 2) (1 / 2)
        (cornerBand (projIcc 0 1 zero_le_one (1 - t)))).proj.1 =
            (hψ.wedgePoint t (-log 2) : S.carrier)
      rw [projIcc_of_mem _ ht', hb', hψ.insertPoint_verticalPoint, hψ.val_wedgePoint ht]
      rfl
    · show (insertPoint ψ (1 / 2) (1 / 2) (cornerBand (projIcc 0 1 zero_le_one (1 - t)))).proj.2 = _
      rw [projIcc_of_mem _ ht', hb', hψ.insertPoint_verticalPoint]
      rfl
    · show (insertPoint ψ (1 / 2) (1 / 2) (cornerBand (projIcc 0 1 zero_le_one (1 - t)))).vector = _
      rw [projIcc_of_mem _ ht', hb', hψ.insertPoint_verticalPoint]
      rfl
  have hsupp : (hψ.cornerArc ε ε').support = γ.support := by
    simp only [Tangle.support, iUnion_of_empty, empty_union]
    refine iUnion_congr fun i => ?_
    obtain rfl : i = (0 : Fin 1) := Subsingleton.elim (α := Fin 1) _ _
    refine Subset.antisymm (image_subset_iff.2 fun t ht => ⟨1 - t, ?_, ?_⟩)
      (image_subset_iff.2 fun t ht => ⟨1 - t, ?_, e t ht⟩)
    · exact ⟨by linarith [ht.2], by linarith [ht.1]⟩
    · rw [← e (1 - t) ⟨by linarith [ht.2], by linarith [ht.1]⟩, sub_sub_cancel]
    · exact ⟨by linarith [ht.2], by linarith [ht.1]⟩
  have hi : (hψ.cornerArc ε ε').IsIsotopic γ := by
    refine StatedTangle.isIsotopic_of_support_eq hsupp fun q q' he => ?_
    obtain ⟨i, c⟩ := q
    obtain ⟨i', c'⟩ := q'
    have hz := congrArg Prod.snd he
    cases c <;> cases c' <;>
      first
      | rfl
      | (exfalso; simp [Tangle.endPoint, FramedPoint.restrictOpens, insertPoint, insertMap,
          cornerBand, verticalPoint, tangentMap, endTime, γ, wedgeFrame, StripCurve.coord,
          chordCurve] at hz; norm_num at hz)
  refine hi.trans _ _ _ (.trans _ (hψ.chordArc (-log 2) h34 h14 hne ε ε') _ ?_
    (hψ.isIsotopic_chordArc h34 h14 hne hhb hha hlt.ne'
    (iff_of_false (by norm_num) hlt.not_gt) ε ε'))
  refine hψ.isIsotopic_wedgeStated _ _ one_pos one_pos _ _ (fun s hs => ?_)
  simp only [Bigon.mix_chordCurve_profile]
  exact isWedgeTangle_chord (isProfile_cosRamp.mix isProfile_lateRamp hs) _ h34 h14 hne

/-- Stacking halves the heights and the lengths of the vectors. -/
lemma heightMap_wedgeFrame (q : ℝ × ℝ × ℝ) (r b : ℝ) :
    heightMap (1 / 2) b (hψ.wedgeFrame q r) =
      hψ.wedgeFrame (q.1, q.2.1, 1 / 2 * q.2.2 + b) (1 / 2 * r) :=
  framedPoint_ext rfl rfl

/-- The product of two chords is a pair of chords. -/
theorem stack_chordArc_isIsotopic {y y' hb ha hb' ha' : ℝ} (hhb : hb ∈ Ioo (0 : ℝ) 1)
    (hha : ha ∈ Ioo (0 : ℝ) 1) (hne : hb ≠ ha) (hhb' : hb' ∈ Ioo (0 : ℝ) 1)
    (hha' : ha' ∈ Ioo (0 : ℝ) 1) (hne' : hb' ≠ ha') (ε ε' δ δ' : ℤˣ)
    (h : IsWedgeTangle fun i : Fin 2 => chordCurve lateRamp (![y, y'] i)
      (![hb / 2 + 1 / 2, hb' / 2] i) (![ha / 2 + 1 / 2, ha' / 2] i)) :
    ((hψ.chordArc y hhb hha hne ε ε').stack (hψ.chordArc y' hhb' hha' hne' δ δ')).IsIsotopic
      (hψ.wedgeStated h one_half_pos ![ε', δ'] ![ε, δ]) := by
  have e : ∀ t i, Fin.append
      (fun (_ : Fin 1) (t : ℝ) => heightMap (1 / 2) (1 / 2)
        (hψ.wedgeFrame ((chordCurve lateRamp y hb ha).coord t) 1))
      (fun (_ : Fin 1) (t : ℝ) => heightMap (1 / 2) 0
        (hψ.wedgeFrame ((chordCurve lateRamp y' hb' ha').coord t) 1)) i t =
      hψ.wedgeFrame ((chordCurve lateRamp (![y, y'] i) (![hb / 2 + 1 / 2, hb' / 2] i)
        (![ha / 2 + 1 / 2, ha' / 2] i)).coord t) (1 / 2) := by
    intro t i
    induction i using Fin.addCases <;>
      simp only [Fin.append_left, Fin.append_right, hψ.heightMap_wedgeFrame] <;>
      rename_i i <;> fin_cases i <;>
      refine framedPoint_ext (Prod.ext ?_ ?_) ?_ <;>
      simp [wedgeFrame, StripCurve.coord, chordCurve] <;> ring
  exact StatedTangle.isIsotopic_of_arcs (e := Equiv.refl (Fin 2)) rfl rfl
    (fun i t _ => (e t i).symm) fun i b => by fin_cases i <;> cases b <;> rfl

end IsCornerChart

end Canon.Skein

end
