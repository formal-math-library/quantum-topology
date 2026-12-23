import Canon.Other.Proofs.Lemmas.Skein.RibbonLevel.StackedWord
import Canon.Other.Proofs.Lemmas.Skein.RibbonTangle.SweepBottom

/-!
# Straight rows of strands

Between two heights of the column over the square a picture may consist of straight vertical
strands in the middle plane. It then shows vertical strands there and their ends on every level,
and a word of slices inside the cube is prolonged by such rows below and above it.

## Main definitions

* `Canon.Skein.columnBox`
* `Canon.Skein.IsStraightRow`

## Main results

* `Canon.Skein.IsStraightRow.isVertical`
* `Canon.Skein.isWordPicture_prolonged`
-/

noncomputable section

open Set
open scoped Manifold ContDiff

namespace Canon.Skein

open RibbonExamples (Space)
open RibbonTangle (IsEnd HasEnds restrict_ribbonSet hasEnds_of_list isVertical_of_list)

universe u v

variable {κ : Type u} {Coupon : List (TangleEnd κ) → List (TangleEnd κ) → Type v}

/-- The column over the square `|x₀| ≤ 1`, `|x₂| ≤ 1` between the heights `a` and `b`. -/
def columnBox (a b : ℝ) : Set Space := {z | |z 0| ≤ 1 ∧ |z 2| ≤ 1 ∧ z 1 ∈ Icc a b}

/-- A shorter column lies in a longer one. -/
lemma columnBox_subset {a b a' b' : ℝ} (ha : a ≤ a') (hb : b' ≤ b) :
    columnBox a' b' ⊆ columnBox a b :=
  fun _ h => ⟨h.1, h.2.1, ha.trans h.2.2.1, h.2.2.2.trans hb⟩

/-- Between the heights `a` and `b` of the column the picture consists of vertical segments at the
places `x` of the middle line, with the ends `s` and framed to the left. -/
structure IsStraightRow (P : SpacePicture κ Coupon) (s : List (TangleEnd κ))
    (x : Fin s.length → ℝ) (a b : ℝ) : Prop where
  strictMono : StrictMono x
  abs_lt : ∀ j, |x j| < 1
  coupons : (P.restrict (columnBox a b)).coupons = ∅
  covered : ∀ j, ∀ y ∈ Icc a b, !₂[x j, y, 0] ∈ P.ribbonSet
  straight : ∀ d ∈ P.ribbons, d.framed.proj ∈ columnBox a b → ∃ j,
    d.framed.proj 0 = x j ∧ d.framed.proj 2 = 0 ∧ IsFramedLeft d ∧ IsEnd d (s.get j) ∧
      coord 0 d.direction = 0 ∧ coord 2 d.direction = 0

namespace IsStraightRow

variable {P : SpacePicture κ Coupon} {s : List (TangleEnd κ)} {x : Fin s.length → ℝ}
  {a b a' b' y : ℝ}

/-- The segment at a place lies in the column. -/
lemma mem_columnBox (h : IsStraightRow P s x a b) (j : Fin s.length) (hy : y ∈ Icc a b) :
    !₂[x j, y, 0] ∈ columnBox a b :=
  ⟨by simpa using (h.abs_lt j).le, by simp, by simpa using hy⟩

/-- A point of the picture in the column is the point at its height of one of the segments. -/
lemma exists_place (h : IsStraightRow P s x a b) {z : Space} (hz : z ∈ P.ribbonSet)
    (hU : z ∈ columnBox a b) : ∃ j, z = !₂[x j, z 1, 0] := by
  obtain ⟨d, hd, rfl⟩ := hz
  obtain ⟨j, h0, h2, -⟩ := h.straight d hd hU
  refine ⟨j, ?_⟩
  ext k
  fin_cases k
  exacts [h0.trans (by simp), by simp, h2.trans (by simp)]

/-- A decorated point on a segment has the end of the segment. -/
lemma isEnd (h : IsStraightRow P s x a b) {j : Fin s.length} (hy : y ∈ Icc a b)
    {d : RibbonPoint κ (𝓡 3) Space} (hd : d ∈ P.ribbons)
    (he : d.framed.proj = !₂[x j, y, 0]) : IsEnd d (s.get j) := by
  obtain ⟨i, h0, -, -, hend, -⟩ := h.straight d hd (he ▸ h.mem_columnBox j hy)
  obtain rfl : j = i := h.strictMono.injective (by simpa [he] using h0)
  exact hend

/-- A straight row is seen in every picture with the same part in the column. -/
lemma congr {Q : SpacePicture κ Coupon} (h : IsStraightRow P s x a b)
    (e : Q.restrict (columnBox a b) = P.restrict (columnBox a b)) : IsStraightRow Q s x a b := by
  refine ⟨h.strictMono, h.abs_lt, e ▸ h.coupons, fun j y hy => ?_, fun d hd hm => ?_⟩
  · obtain ⟨d, hd, he⟩ := h.covered j y hy
    have hm : d.framed.proj ∈ columnBox a b := by
      rw [show d.framed.proj = _ from he]
      exact h.mem_columnBox j hy
    exact ⟨d, ((Set.ext_iff.1 (congrArg Prod.fst e) d).2 ⟨hd, hm⟩).1, he⟩
  · exact h.straight d ((Set.ext_iff.1 (congrArg Prod.fst e) d).1 ⟨hd, hm⟩).1 hm

/-- In a part of the column the picture shows vertical strands. -/
theorem isVertical (h : IsStraightRow P s x a b) (ha : a ≤ a') (hb : b' ≤ b) :
    IsVertical (P.restrict (columnBox a' b')) s a' b' := by
  have hI : Icc a' b' ⊆ Icc a b := Icc_subset_Icc ha hb
  set l := List.ofFn fun j => (s.get j, fun y : ℝ => (!₂[x j, y, 0] : Space)) with hl
  have hs : l.map Prod.fst = s := by simp [hl, List.map_ofFn, Function.comp_def]
  refine hs ▸ isVertical_of_list l
    (subset_empty_iff.1 fun c hc => h.coupons ▸
      ⟨hc.1, hc.2.imp fun _ hp => columnBox_subset ha hb hp⟩)
    (fun f hf => ?_) (fun f hf y _ => ?_) (Set.ext fun z => ?_)
    (fun d hd => (h.straight d hd.1 (columnBox_subset ha hb hd.2)).elim fun _ hj => hj.2.2.1)
    (fun f hf d hd y hy he => ?_) ?_
  · obtain ⟨j, rfl⟩ := List.mem_ofFn.1 hf
    fun_prop
  · obtain ⟨j, rfl⟩ := List.mem_ofFn.1 hf
    simp
  · rw [restrict_ribbonSet]
    simp only [mem_iUnion, l, List.mem_ofFn, exists_prop]
    constructor
    · rintro ⟨hz, hU⟩
      obtain ⟨j, hj⟩ := h.exists_place hz (columnBox_subset ha hb hU)
      exact ⟨_, ⟨j, rfl⟩, z 1, hU.2.2, hj.symm⟩
    · rintro ⟨_, ⟨j, rfl⟩, y, hy, rfl⟩
      exact ⟨h.covered j y (hI hy), by simpa using (h.abs_lt j).le, by simp, by simpa using hy⟩
  · obtain ⟨j, rfl⟩ := List.mem_ofFn.1 hf
    exact h.isEnd (hI (Ioo_subset_Icc_self hy)) hd.1 he
  · exact List.pairwise_ofFn.2 fun i j hij y _ => by simpa using h.strictMono hij

/-- On a level inside the row a part of the picture shows the ends of the row. -/
theorem hasEnds (h : IsStraightRow P s x a b) (hy : y ∈ Icc a b) {U : Set Space}
    (hU : ∀ z : Space, z 1 = y → (z ∈ U ↔ |z 0| ≤ 1 ∧ |z 2| ≤ 1)) :
    HasEnds (P.restrict U) {z ∈ (P.restrict U).ribbonSet | z 1 = y} s := by
  set l := List.ofFn fun j => (s.get j, fun y : ℝ => (!₂[x j, y, 0] : Space)) with hl
  have hs : l.map Prod.fst = s := by simp [hl, List.map_ofFn, Function.comp_def]
  refine hs ▸ hasEnds_of_list (y := y) l (fun z => ?_) (fun z hz => hz.1) (fun f hf d hd he => ?_)
    (List.pairwise_ofFn.2 fun i j hij => by simpa using h.strictMono hij)
  · simp only [l, List.mem_ofFn, restrict_ribbonSet]
    constructor
    · rintro ⟨⟨hz, hzU⟩, rfl⟩
      obtain ⟨h0, h2⟩ := (hU z rfl).1 hzU
      obtain ⟨j, hj⟩ := h.exists_place hz ⟨h0, h2, hy⟩
      exact ⟨_, ⟨j, rfl⟩, hj.symm⟩
    · rintro ⟨_, ⟨j, rfl⟩, rfl⟩
      refine ⟨⟨h.covered j y hy, (hU _ (by simp)).2 ⟨?_, by simp⟩⟩, by simp⟩
      simpa using (h.abs_lt j).le
  · obtain ⟨j, rfl⟩ := List.mem_ofFn.1 hf
    exact h.isEnd hy hd.1 he

end IsStraightRow

/-- A word of slices in the cube with straight rows below and above it is shown between the outer
heights of the rows. -/
theorem isWordPicture_prolonged {P : SpacePicture κ Coupon} {s t : List (TangleEnd κ)}
    {d : SlicedTangle κ Coupon s t} {x : Fin s.length → ℝ} {x' : Fin t.length → ℝ} {η δ : ℝ}
    (hη : 0 < η) (hηδ : η ≤ δ) (hd : IsDrawing (P.restrict {z | ∀ k, |z k| ≤ 1}) d)
    (hs : IsStraightRow P s x (-(1 + δ)) (-1)) (ht : IsStraightRow P t x' 1 (1 + δ)) :
    IsWordPicture (P.restrict (columnBox (-(1 + η)) (1 + η))) d.slices s (-(1 + η)) (1 + η) := by
  set U := columnBox (-(1 + η)) (1 + η)
  have hU : ∀ y ∈ Icc (-(1 + η)) (1 + η), ∀ z : Space, z 1 = y →
      (z ∈ U ↔ |z 0| ≤ 1 ∧ |z 2| ≤ 1) := fun y hy z hz =>
    ⟨fun h => ⟨h.1, h.2.1⟩, fun h => ⟨h.1, h.2, hz ▸ hy⟩⟩
  have hcut : ∀ {a b : ℝ}, -(1 + η) ≤ a → b ≤ 1 + η →
      (P.restrict U).restrict {z | z 1 ∈ Icc a b} = P.restrict (columnBox a b) := by
    intro a b ha hb
    refine Prod.ext (Set.ext fun e => ⟨fun h => ⟨h.1.1, h.1.2.1, h.1.2.2.1, h.2⟩,
      fun h => ⟨⟨h.1, columnBox_subset ha hb h.2⟩, h.2.2.2⟩⟩) (Set.ext fun c => ?_)
    refine ⟨fun ⟨⟨hc, p, hp⟩, q, hq⟩ => ⟨hc, ?_⟩,
      fun ⟨hc, p, hp⟩ => ⟨⟨hc, p, columnBox_subset ha hb hp⟩, p, hp.2.2⟩⟩
    by_cases hqU : c.1 q ∈ U
    · exact ⟨q, hqU.1, hqU.2.1, hq⟩
    rcases lt_or_ge 1 |c.1 p 1| with h1 | h1
    · rcases lt_abs.1 h1 with h1 | h1
      · refine absurd (show c ∈ (P.restrict (columnBox 1 (1 + δ))).coupons from
          ⟨hc, p, hp.1, hp.2.1, h1.le, hp.2.2.2.trans (by linarith)⟩) ?_
        exact ht.coupons ▸ notMem_empty c
      · refine absurd (show c ∈ (P.restrict (columnBox (-(1 + δ)) (-1))).coupons from
          ⟨hc, p, hp.1, hp.2.1, le_trans (by linarith) hp.2.2.1, by linarith⟩) ?_
        exact hs.coupons ▸ notMem_empty c
    · have hC : c ∈ (P.restrict {z | ∀ k, |z k| ≤ 1}).coupons := ⟨hc, p, fun k => by
        fin_cases k
        exacts [hp.1, h1, hp.2.1]⟩
      obtain ⟨h0, hy, h2⟩ := hd.1 (c.1 q) (.inr (mem_iUnion₂.2 ⟨c, hC, q, rfl⟩))
      exact absurd ⟨h0.le, h2.le, abs_le.1 (hy.trans (le_add_of_nonneg_right hη.le))⟩ hqU
  have hmid : IsWordPicture (P.restrict U) d.slices s (-1) 1 := by
    rw [← isWordPicture_restrict_iff le_rfl le_rfl, hcut (by linarith) (by linarith)]
    refine (congrArg (IsWordPicture · d.slices s (-1) 1) ?_).mpr hd.2.1
    refine congrArg P.restrict (Set.ext fun z => ⟨fun h k => ?_, fun h => ?_⟩)
    · fin_cases k
      exacts [h.1, abs_le.2 h.2.2, h.2.1]
    · exact ⟨h 0, h 2, abs_le.1 (h 1)⟩
  have hlow : IsWordPicture (P.restrict U) [] s (-(1 + η)) (-1) := by
    show IsVertical _ _ _ _
    rw [hcut le_rfl (by linarith)]
    exact hs.isVertical (by linarith) le_rfl
  have hhigh : IsWordPicture (P.restrict U) [] t 1 (1 + η) := by
    show IsVertical _ _ _ _
    rw [hcut (by linarith) le_rfl]
    exact ht.isVertical le_rfl (by linarith)
  have hbot : HasEnds (P.restrict U) {z ∈ (P.restrict U).ribbonSet | z 1 = -1} s :=
    hs.hasEnds ⟨by linarith, le_rfl⟩ (hU _ ⟨by linarith, by linarith⟩)
  have htop : HasEnds (P.restrict U) {z ∈ (P.restrict U).ribbonSet | z 1 = 1} t :=
    ht.hasEnds ⟨le_rfl, by linarith⟩ (hU _ ⟨by linarith, by linarith⟩)
  simpa using (hlow.append (w' := d.slices) rfl hmid d.isPath (by linarith) (by norm_num)
    hbot).append d.isPath hhigh (rfl : SlicedTangle.IsPath t [] t) (by linarith) (by linarith) htop

end Canon.Skein

end
