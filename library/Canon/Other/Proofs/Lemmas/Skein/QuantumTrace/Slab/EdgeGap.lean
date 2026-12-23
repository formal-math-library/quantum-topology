import Canon.Other.Proofs.Lemmas.DiagramAlgebra.CapCup
import Canon.Other.Proofs.Lemmas.Skein.QuantumTrace.Slab.ChartFront

/-!
# The gap left for the ends in a column

Framed points at the face of the edge of a column with a height gap keep, in the first coordinate
of the slab, the distance of half the radius from the middle of the column. Increasing positions
with two neighbours inserted tell on which side of these neighbours each of the others is.

## Main results

* `Canon.QuantumTrace.le_abs_keyGap`
* `Canon.lt_gap_of_range_eq`
-/

noncomputable section

open Set Function Sum
open scoped Manifold

namespace Canon

/-- Increasing positions with two new neighbours at `i` and `i + 1`: the old ones of index below
`i` are below the new ones and the others above. -/
theorem lt_gap_of_range_eq {n : ℕ} {i : Fin (n + 1)} {f : Fin (n + 2) → ℝ} {g : Fin n → ℝ}
    (hf : StrictMono f) (hg : StrictMono g) {a b : ℝ}
    (ha : f (PlanarMatching.skipEquiv i (inl 0)) = a)
    (hb : f (PlanarMatching.skipEquiv i (inl 1)) = b)
    (hrange : range f = range g ∪ {a, b}) (hne : ∀ j, g j ∉ ({a, b} : Set ℝ)) :
    (∀ j : Fin n, (j : ℕ) < i → g j < a) ∧ ∀ j : Fin n, ¬ (j : ℕ) < i → b < g j := by
  set h : Fin n → ℝ := fun j => f (PlanarMatching.skipEquiv i (inr j))
  have hh : StrictMono h := fun j k hjk => hf (by
    have := Fin.lt_def.1 hjk
    rw [Fin.lt_def, PlanarMatching.skipEquiv_inr, PlanarMatching.skipEquiv_inr]
    split_ifs <;> omega)
  have hrg : range h = range g := by
    ext x
    constructor
    · rintro ⟨j, rfl⟩
      rcases (hrange ▸ mem_range_self _ : h j ∈ range g ∪ {a, b}) with hj | hj | hj
      · exact hj
      · exact absurd (hf.injective (hj.trans ha.symm)) (by simp)
      · exact absurd (hf.injective (hj.trans hb.symm)) (by simp)
    · rintro ⟨j, rfl⟩
      obtain ⟨x, hx⟩ : g j ∈ range f := hrange ▸ Or.inl (mem_range_self j)
      obtain ⟨s | k, rfl⟩ := (PlanarMatching.skipEquiv i).surjective x
      · refine absurd ?_ (hne j)
        fin_cases s
        exacts [.inl (hx.symm.trans ha), .inr (hx.symm.trans hb)]
      · exact ⟨k, hx⟩
  have hgh : g = h := (hg.range_inj hh).1 hrg.symm
  subst hgh
  refine ⟨fun j hj => ha ▸ hf ?_, fun j hj => hb ▸ hf ?_⟩ <;>
    (rw [Fin.lt_def, PlanarMatching.skipEquiv_inr, PlanarMatching.skipEquiv_inl]; simp [hj]
     try omega)

namespace QuantumTrace

open Skein StripModel

variable {ψ : EuclideanHalfSpace 2 → (surface false).punctured} {c r : ℝ} {top : Bool}

/-- The strip coordinates at the centre of a chart. -/
lemma coordAt_halfPlanePoint_zero :
    ((coordAt false (ψ (halfPlanePoint 0), 0)).1, (coordAt false (ψ (halfPlanePoint 0), 0)).2.1) =
      edgeCoord ψ 0 := by
  have e : halfPlanePoint (0 : EuclideanSpace ℝ (Fin 3)) =
      SmoothDisc.halfPoint (0 : EuclideanSpace ℝ (Fin 2)) :=
    Subtype.ext (plane_ext (by simp [halfPlanePoint, SmoothDisc.halfPoint])
      (by simp [halfPlanePoint, SmoothDisc.halfPoint]))
  rw [e]
  rfl

/-- **The gap at the face.** A framed point outside a column with a height gap that lies on the
face of the edge of the column keeps away from the middle of the column by half its radius. -/
theorem le_abs_keyGap {K : Set (FramedPoint (surface false).punctured)}
    (hcol : IsColumn (ψ ∘ halfPlanePoint) halfBox c r K)
    (hgap : IsHeightGap (ψ (halfPlanePoint 0)) c r K)
    (h0 : edgeLevel top (edgeCoord ψ 0) = 0) {f : FramedPoint (surface false).punctured}
    (hf : f ∈ K) (hh : f.height ∈ Icc (0 : ℝ) 1) (hlev : faceLevel top (slabFramed f).1 = 0) :
    r ≤ |2 * (slabFramed f).1 0 - (c + slabShift (edgeCoord ψ 0))| := by
  obtain ⟨hr, hc0, hc1, -⟩ := hcol
  set p := coordAt false f.proj
  have hp := coordAt_mem (b := false) f.proj
  have hz := edgeCoord_mem (ψ := ψ) 0
  have hx : (slabFramed f).1 0 = (p.2.2 + slabShift (p.1, p.2.1)) / 2 := by
    simp [slabFramed, frameCoord, slabPoint, p]
  have hph : p.2.2 = f.height := rfl
  have hlev' : edgeLevel top (p.1, p.2.1) = 0 := by
    simpa [faceLevel, slabFramed, frameCoord, slabPoint, p] using hlev
  have hc := coordAt_halfPlanePoint_zero (ψ := ψ)
  have hbd : (coordAt false (ψ (halfPlanePoint 0), (0 : ℝ))).1 = 0 ∨
      (coordAt false (ψ (halfPlanePoint 0), (0 : ℝ))).1 = 1 := by
    rw [congrArg Prod.fst hc]
    cases top <;> simp [edgeLevel] at h0
    · exact .inl h0
    · exact .inr (by linarith)
  -- on the same edge the height gap applies
  have hsame : SameEdge false (coordAt false (ψ (halfPlanePoint 0), (0 : ℝ))) p →
      slabShift (p.1, p.2.1) = slabShift (edgeCoord ψ 0) →
      r ≤ |2 * (slabFramed f).1 0 - (c + slabShift (edgeCoord ψ 0))| := fun hs he => by
    have h := hgap f hf (sameBoundaryEdge_of_sameEdge (q := (ψ (halfPlanePoint 0), (0 : ℝ))) hbd hs)
    rw [hx, he, hph]
    simp only [mem_Ioo, not_and_or, not_lt] at h
    rw [le_abs]
    rcases h with h | h
    · exact .inr (by linarith)
    · exact .inl (by linarith)
  rw [← Prod.mk.eta (p := edgeCoord ψ 0), ← hc] at h0 hz
  cases top <;> simp [edgeLevel] at h0 hlev'
  · refine hsame ⟨h0.trans hlev'.symm, fun hpu => ?_⟩ ?_
    · rcases hpu with h | ⟨h, -⟩
      · rw [h0] at h; norm_num at h
      · cases h
    · rw [← hc, h0, hlev', slabShift_zero, slabShift_zero]
  · have hx1 : p.1 = 1 := by linarith
    have hz1 : (coordAt false (ψ (halfPlanePoint 0), (0 : ℝ))).1 = 1 := by linarith
    have hy : p.2.1 ≠ 0 := hp.2.1 hx1
    have hyz : (coordAt false (ψ (halfPlanePoint 0), (0 : ℝ))).2.1 ≠ 0 :=
      (coordAt_mem (b := false) (ψ (halfPlanePoint 0), (0 : ℝ))).2.1 hz1
    have hs1 : slabShift (p.1, p.2.1) = if p.2.1 < 0 then 0 else 1 := by
      rw [hx1, slabShift_one hy]
    have hs2 : slabShift (edgeCoord ψ 0) =
        if (coordAt false (ψ (halfPlanePoint 0), (0 : ℝ))).2.1 < 0 then 0 else 1 := by
      rw [← hc, hz1, slabShift_one hyz]
    by_cases hiff : p.2.1 < 0 ↔ (coordAt false (ψ (halfPlanePoint 0), (0 : ℝ))).2.1 < 0
    · refine hsame ⟨hz1.trans hx1.symm, fun _ => ?_⟩ (by simp only [hs1, hs2, hiff])
      rcases lt_or_gt_of_ne hy with h | h
      · exact mul_pos_of_neg_of_neg (hiff.1 h) h
      · exact mul_pos (lt_of_le_of_ne (not_lt.1 fun h' => h.not_gt (hiff.2 h')) hyz.symm) h
    · rw [hx, hs1, hs2, hph, le_abs]
      split_ifs with h1 h2 h2 <;> simp only [h1, h2, iff_self, not_true] at hiff
      · exact .inr (by linarith [hh.2, hc0])
      · exact .inl (by linarith [hh.1, hc1])

end QuantumTrace

end Canon

end
