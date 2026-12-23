import Canon.Other.Proofs.Lemmas.Skein.MullerTrace.ShiftHeightField
import Canon.Other.Proofs.Lemmas.Skein.TangleSupport

/-!
# The slid tangle depends only on the points and crossing data of a link

With heights read from one field, two links with the same points and crossing data have slid
tangles with the same framed points; so for any valid heights these are isotopic.
-/

noncomputable section

open Set Filter Topology
open scoped Manifold ContDiff

namespace Canon.MarkedSurface

open Skein

variable {S : MarkedSurface}

namespace ShiftBoxes

variable (B : ShiftBoxes S)

lemma edgePlace_smul (p : S.marked) (u : EuclideanSpace ℝ (Fin 2)) {r : ℝ} (hr : r ≠ 0) :
    B.edgePlace p (r • u) = B.edgePlace p u := by
  simp [edgePlace, map_smul, mul_div_mul_left _ _ hr]

variable {B} {L L' : Link S} {G : S.carrier → EuclideanSpace ℝ (Fin 2) → ℝ}

/-- With heights from one field, a point of one slid link is a point of another which has the
same directions there. -/
lemma exists_shiftBand_field_eq (hG : IsLineField S G) {i : Fin L.numCurves} {t : ℝ}
    (ht : t ∈ paramDomain (L.isArc i))
    (hd : L.directions (L.curve i t) ⊆ L'.directions (L.curve i t)) :
    ∃ j, ∃ a ∈ paramDomain (L'.isArc j), L'.curve j a = L.curve i t ∧
      B.shiftBand L' (fieldHeight G L') j a = B.shiftBand L (fieldHeight G L) i t := by
  set x := L.curve i t with hx
  rcases mem_innerDomain_or_eq_endParam ht with hin | ⟨hi, b, rfl⟩
  · have hu : curveVelocityWithin S (L.isArc i) (L.curve i) t ∈ L.directions x :=
      ⟨i, t, ht, rfl, by simpa using CurveDiagram.isStrandDirection_smul hin one_ne_zero⟩
    obtain ⟨k, a, ha, hax, ρ, hρ, -, hρe⟩ := hd hu
    have hain := CurveDiagram.mem_innerDomain_of_notMem_marked ha
      (hax ▸ L.isTransverse.notMem_marked hin)
    refine ⟨k, a, ha, hax, ?_⟩
    have hs : B.slidePunctured L'.toCurveDiagram k a = B.slidePunctured L.toCurveDiagram i t :=
      Subtype.ext (by
        show B.slideCurve L'.toCurveDiagram k a = B.slideCurve L.toCurveDiagram i t
        rw [B.slideCurve_inner _ hain, B.slideCurve_inner _ hin, hax])
    simp only [shiftBand, hs, fieldHeight, hax, ← hx]
    rw [hρe, hG.smul _ _ _ hρ]
  · have hu := L.toCurveDiagram.endVelocity_mem_directions hi b one_pos
    rw [one_smul] at hu
    obtain ⟨k, a, ha, hax, ρ, hρ, hsign, hρe⟩ := hd hu
    obtain ⟨hk, c, rfl⟩ := (L'.isTransverse.mem_marked_iff ha).1
      (hax ▸ L.isTransverse.end_mem_marked hi b)
    have hv : endVelocity S (L.curve i) b =
        (bif c then -ρ else ρ) • endVelocity S (L'.curve k) c := by
      rw [hρe, hk]
      cases c <;> simp [endVelocity]
    have hpos : 0 < (bif c then -ρ else ρ) := by
      cases c
      · exact (hsign hk).1 rfl
      · exact neg_pos.2 ((hsign hk).2 rfl)
    refine ⟨k, endParam c, ha, hax, ?_⟩
    have hs : B.slidePunctured L'.toCurveDiagram k (endParam c) =
        B.slidePunctured L.toCurveDiagram i (endParam b) := Subtype.ext (by
      show B.slideCurve L'.toCurveDiagram k (endParam c) =
        B.slideCurve L.toCurveDiagram i (endParam b)
      rw [B.slideCurve_end _ hk, B.slideCurve_end _ hi, hv, B.edgePlace_smul _ _ hpos.ne']
      congr 1
      exact Subtype.ext hax)
    have hG' : fieldHeight G L' k (endParam c) = fieldHeight G L i (endParam b) := by
      have e : endVelocity S (L.curve i) b = (bif b then (-1 : ℝ) else 1) •
          curveVelocityWithin S (L.isArc i) (L.curve i) (endParam b) := by
        rw [endVelocity, hi]
      have h1 := hG.smul x (curveVelocityWithin S (L.isArc i) (L.curve i) (endParam b))
        (bif b then (-1 : ℝ) else 1) (by cases b <;> norm_num)
      rw [← e, hρe, hG.smul _ _ _ hρ] at h1
      simp only [fieldHeight, hax, ← hx]
      exact h1
    simp only [shiftBand, hs, hG']

/-- Links with the same points and the same data at the crossings have isotopic slid tangles. -/
theorem shiftTangle_isIsotopic_of_eq (h : L.image = L'.image)
    (h' : ∀ x, x ∉ S.marked → L.IsOver x = L'.IsOver x)
    {k : Fin L.numCurves → ℝ → ℝ} (H : IsShiftHeight B L k)
    {k' : Fin L'.numCurves → ℝ → ℝ} (H' : IsShiftHeight B L' k') :
    (B.shiftTangle L k H.toIsLinkHeight).IsIsotopic (B.shiftTangle L' k' H'.toIsLinkHeight) := by
  obtain ⟨G, hG⟩ := exists_shiftField B L
  have hG' := hG.congr h h'
  refine (B.shiftTangle_isIsotopic H hG.isShiftHeight).trans _ _ _ ?_
  refine Relation.EqvGen.trans _ (B.shiftTangle L' _ hG'.isShiftHeight.toIsLinkHeight) _ ?_
    (B.shiftTangle_isIsotopic hG'.isShiftHeight H')
  refine StatedTangle.isIsotopic_of_support_eq ?_ fun _ _ _ => rfl
  rw [B.support_shiftTangle, B.support_shiftTangle]
  refine Subset.antisymm (iUnion_subset fun i => ?_) (iUnion_subset fun i => ?_)
  · rintro _ ⟨t, ht, rfl⟩
    obtain ⟨j, a, ha, -, e⟩ := exists_shiftBand_field_eq (L' := L') hG.line ht
      (CurveDiagram.directions_eq_of_image_sdiff_eq isClosed_empty (by rw [h]) (notMem_empty _)).le
    exact mem_iUnion.2 ⟨j, a, ha, e⟩
  · rintro _ ⟨t, ht, rfl⟩
    obtain ⟨j, a, ha, -, e⟩ := exists_shiftBand_field_eq (L' := L) hG.line ht
      (CurveDiagram.directions_eq_of_image_sdiff_eq isClosed_empty (by rw [h]) (notMem_empty _)).le
    exact mem_iUnion.2 ⟨j, a, ha, e⟩

end ShiftBoxes

end Canon.MarkedSurface
