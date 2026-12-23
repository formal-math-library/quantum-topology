import Canon.Other.Proofs.Lemmas.Skein.RibbonGraph.ArcsPicture
import Canon.Other.Proofs.Lemmas.Skein.RibbonLevel.SpanArrangement
import Canon.Other.Proofs.Lemmas.Skein.RibbonTangle.StraightArcs
import Canon.Other.Proofs.Lemmas.Manifold.RibbonGraph.Examples

/-!
# The picture of straight lines over given places

Vertical segments of the middle line over given places, with the colours and directions of a row
of ends and framed as in a drawing, form straight rows and draw the identity of the row.

## Main definitions

* `Canon.Skein.straightLines`

## Main results

* `Canon.Skein.isStraightRow_straightLines`
* `Canon.Skein.isDrawing_straightLines`
-/

noncomputable section

open Set
open scoped Manifold ContDiff

namespace Canon.Skein

open RibbonExamples (Space framedPoint)
open RibbonLevel (lineFraming)
open RibbonTangle (IsEnd)

universe u v

variable {κ : Type u} {Coupon : List (TangleEnd κ) → List (TangleEnd κ) → Type v}
  {s : List (TangleEnd κ)} {x : Fin s.length → ℝ}

/-- The decorated point at the height `y` of the line of the end `j`, its direction of length
`l`. -/
def straightPoint (s : List (TangleEnd κ)) (x : Fin s.length → ℝ) (j : Fin s.length) (y l : ℝ) :
    RibbonPoint κ (𝓡 3) Space :=
  (framedPoint !₂[x j, y, 0] (lineFraming (s.get j).2),
    framedPoint !₂[x j, y, 0] ((l * rowSign (s.get j)) • EuclideanSpace.single 1 1), (s.get j).1)

/-- The vertical segments over the places at the heights in `S`. -/
def straightLines (s : List (TangleEnd κ)) (x : Fin s.length → ℝ) (S : Set ℝ) :
    SpacePicture κ Coupon :=
  ({d | ∃ j, ∃ y ∈ S, ∃ l : ℝ, 0 < l ∧ d = straightPoint s x j y l}, ∅)

/-- A point of a line is an end of the row, framed to the left and directed vertically. -/
lemma straightPoint_spec (j : Fin s.length) (y : ℝ) {l : ℝ} (hl : 0 < l) :
    IsFramedLeft (straightPoint s x j y l) ∧ IsEnd (straightPoint s x j y l) (s.get j) ∧
      coord 0 (straightPoint s x j y l).direction = 0 ∧
        coord 2 (straightPoint s x j y l).direction = 0 := by
  rcases h : s.get j with ⟨k, _ | _⟩ <;>
    simp [straightPoint, IsFramedLeft, IsEnd, coord, framedPoint, RibbonPoint.framed,
      RibbonPoint.direction, RibbonPoint.colour, lineFraming, rowSign, h, hl, -List.get_eq_getElem]

/-- Between heights that they cover the segments are a straight row. -/
theorem isStraightRow_straightLines (hx : StrictMono x) (hlt : ∀ j, |x j| < 1) {S : Set ℝ}
    {a b : ℝ} (h : Icc a b ⊆ S) :
    IsStraightRow (straightLines s x S : SpacePicture κ Coupon) s x a b where
  strictMono := hx
  abs_lt := hlt
  coupons := eq_empty_of_forall_notMem fun c hc => hc.1.elim
  covered j y hy := ⟨_, ⟨j, y, h hy, 1, one_pos, rfl⟩, rfl⟩
  straight d hd _ := by
    obtain ⟨j, y, -, l, hl, rfl⟩ := hd
    obtain ⟨h1, h2, h3, h4⟩ := straightPoint_spec (x := x) j y hl
    exact ⟨j, by simp [straightPoint, framedPoint, RibbonPoint.framed],
      by simp [straightPoint, framedPoint, RibbonPoint.framed], h1, h2, h3, h4⟩

/-- In the cube the segments at the heights in `S` are those at the heights in `[-1, 1]`. -/
theorem restrict_straightLines (hlt : ∀ j, |x j| < 1) {S : Set ℝ} (h : Icc (-1) 1 ⊆ S) :
    (straightLines s x S : SpacePicture κ Coupon).restrict closedBox =
      straightLines s x (Icc (-1) 1) := by
  refine Prod.ext (Set.ext fun d => ⟨?_, ?_⟩) (eq_empty_of_forall_notMem fun c hc => hc.1.elim)
  · rintro ⟨⟨j, y, -, l, hl, rfl⟩, hd⟩
    exact ⟨j, y, abs_le.1
        (by simpa [straightPoint, framedPoint, RibbonPoint.framed] using hd 1), l, hl,
      rfl⟩
  · rintro ⟨j, y, hy, l, hl, rfl⟩
    refine ⟨⟨j, y, h hy, l, hl, rfl⟩, fun k => ?_⟩
    fin_cases k <;>
      simp [straightPoint, framedPoint, RibbonPoint.framed, (hlt j).le, abs_le.2 hy]

/-- In the cube the segments draw the identity of the row. -/
theorem isDrawing_straightLines (hx : StrictMono x) (hlt : ∀ j, |x j| < 1) :
    IsDrawing (straightLines s x (Icc (-1) 1) : SpacePicture κ Coupon) (SlicedTangle.id s) := by
  refine ⟨?_, ?_, ?_⟩
  · rintro z (⟨_, ⟨j, y, hy, l, -, rfl⟩, rfl⟩ | hz)
    · exact ⟨by simpa [straightPoint, framedPoint, RibbonPoint.framed] using hlt j,
        by simpa [straightPoint, framedPoint, RibbonPoint.framed] using abs_le.2 hy,
        by simp [straightPoint, framedPoint, RibbonPoint.framed]⟩
    · exact (mem_iUnion₂.1 hz).choose_spec.choose.elim
  · show IsVertical _ _ _ _
    have h := (isStraightRow_straightLines (Coupon := Coupon) hx hlt
      (S := Icc (-1) 1) subset_rfl).isVertical le_rfl le_rfl
    convert h using 1
    refine Prod.ext (Set.ext fun d => ⟨fun hd => ⟨hd.1, ?_⟩, fun hd => ⟨hd.1, hd.2.2.2⟩⟩)
      (Set.ext fun c => ⟨fun hc => hc.1.elim, fun hc => hc.1.elim⟩)
    obtain ⟨⟨j, y, hy, l, -, rfl⟩, -⟩ := hd
    exact ⟨by simpa [straightPoint, framedPoint, RibbonPoint.framed] using (hlt j).le,
      by simp [straightPoint, framedPoint, RibbonPoint.framed],
      by simpa [straightPoint, framedPoint, RibbonPoint.framed] using hy⟩
  · let c : Fin s.length → ℝ → Space := fun j t => !₂[x j, rowSign (s.get j) * (2 * t - 1), 0]
    have hc : ∀ j t, HasDerivAt (c j) ((2 * rowSign (s.get j)) • EuclideanSpace.single 1 1) t :=
      fun j t => by
        have h : DifferentiableAt ℝ (c j) t :=
          differentiableAt_euclidean.2 fun k => by fin_cases k <;> (simp [c]; try fun_prop)
        refine h.hasDerivAt.congr_deriv ?_
        rw [show deriv (c j) t = _ from RibbonGraphExamples.deriv_vec (hasDerivAt_const t (x j))
          ((((hasDerivAt_id' t).const_mul 2).sub_const 1).const_mul (rowSign (s.get j)))
          (hasDerivAt_const t (0 : ℝ))]
        ext k
        fin_cases k <;> simp [mul_comm]
    have hv : ∀ j, ∀ t ∈ Icc (0 : ℝ) 1,
        (mfderivWithin 𝓘(ℝ) (𝓡 3) (c j) (Icc (0 : ℝ) 1) t (1 : ℝ) : Space) =
          (2 * rowSign (s.get j)) • EuclideanSpace.single 1 1 := fun j t ht => by
      rw [mfderivWithin_eq_fderivWithin]
      exact (fderivWithin_derivWithin (𝕜 := ℝ) (f := c j)).trans
        ((hc j t).hasDerivWithinAt.derivWithin (uniqueDiffOn_Icc zero_lt_one t ht))
    refine RibbonPicture.isOfArcs_of_finite
      (b := fun j t => framedPoint (c j t) (lineFraming (s.get j).2))
      (x := fun j => (s.get j).1)
      (fun j => (RibbonExamples.contMDiff_framedPoint (contDiff_euclidean.2 fun k => by
        fin_cases k <;> simp [c] <;> fun_prop) contDiff_const).contMDiffOn)
      (fun i j t _ t' _ e => ?_) (Set.ext fun d => ?_)
    · obtain rfl : i = j := hx.injective (by
        simpa [c, framedPoint] using congrArg (fun p : Space => p 0) e)
      exact Bundle.TotalSpace.ext e HEq.rfl
    · simp only [mem_iUnion]
      constructor
      · rintro ⟨j, y, hy, l, hl, rfl⟩
        have hsq := rowSign_mul_self (s.get j)
        have habs : |rowSign (s.get j) * y| ≤ 1 := by
          rw [abs_mul, abs_rowSign, one_mul]; exact abs_le.2 hy
        have ht : (rowSign (s.get j) * y + 1) / 2 ∈ Icc (0 : ℝ) 1 :=
          ⟨by linarith [(abs_le.1 habs).1], by linarith [(abs_le.1 habs).2]⟩
        have hp : c j ((rowSign (s.get j) * y + 1) / 2) = !₂[x j, y, 0] := by
          show !₂[x j, rowSign (s.get j) * (2 * ((rowSign (s.get j) * y + 1) / 2) - 1), 0] = _
          rw [show rowSign (s.get j) * (2 * ((rowSign (s.get j) * y + 1) / 2) - 1) =
            rowSign (s.get j) * rowSign (s.get j) * y by ring, hsq, one_mul]
        refine ⟨j, _, ht, l / 2, half_pos hl, Prod.ext
          (Bundle.TotalSpace.ext hp.symm HEq.rfl)
          (Prod.ext (Bundle.TotalSpace.ext hp.symm (heq_of_eq ?_)) rfl)⟩
        refine Eq.trans ?_ (congrArg ((l / 2) • ·) (hv j _ ht).symm)
        show (l * rowSign (s.get j)) • (EuclideanSpace.single 1 1 : Space) = _
        rw [show l * rowSign (s.get j) = l / 2 * (2 * rowSign (s.get j)) by ring]
        exact mul_smul _ _ _
      · rintro ⟨j, t, ht, l, hl, rfl⟩
        refine ⟨j, rowSign (s.get j) * (2 * t - 1), abs_le.1 ?_, l * 2, by linarith,
          Prod.ext rfl (Prod.ext (Bundle.TotalSpace.ext rfl (heq_of_eq ?_)) rfl)⟩
        · rw [abs_mul, abs_rowSign, one_mul]
          exact abs_le.2 ⟨by linarith [ht.1], by linarith [ht.2]⟩
        · refine (congrArg (l • ·) (hv j t ht)).trans ?_
          show l • (2 * rowSign (s.get j)) • (EuclideanSpace.single 1 1 : Space) = _
          exact (smul_smul _ _ _).trans (congrArg (· • _) (by ring))

end Canon.Skein

end
