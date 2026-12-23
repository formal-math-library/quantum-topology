import Canon.Other.Proofs.Lemmas.Knot.SkeinRealisation.Height
import Canon.Other.Proofs.Lemmas.Skein.NormalPosition.Reheight
import Canon.Other.Proofs.Lemmas.Skein.HeightExchange.RaisedHeights
import Mathlib.Analysis.SpecialFunctions.Sigmoid

/-!
# An embedded diagram with raised arcs and levelled loops

Over the shadow of an embedded diagram the arcs are raised one above the other, each with
monotone height, and the loops are put below them, at any given levels at finitely many points.
Then the height tells apart all points above one half.

## Main results

* `Canon.Skein.exists_periodic_eq`: a periodic smooth height with finitely many given values.
* `Canon.Skein.StatedTangle.exists_levelled`: the diagram.
-/

noncomputable section

open Set Function
open scoped Manifold ContDiff

namespace Canon.Skein

/-- A smooth function of period one with values in `(0, 1/2)`, the given ones at finitely many
points of the circle. -/
theorem exists_periodic_eq (P : Finset ℝ) (hP : ∀ s ∈ P, ∀ t ∈ P, ∀ k : ℤ, t = s + k → t = s)
    (v : ℝ → ℝ) (hv : ∀ s ∈ P, v s ∈ Ioo (0 : ℝ) (1 / 2)) :
    ∃ g : ℝ → ℝ, ContDiff ℝ ∞ g ∧ Periodic g 1 ∧ (∀ t, g t ∈ Ioo (0 : ℝ) (1 / 2)) ∧
      ∀ s ∈ P, g s = v s := by
  classical
  have hb : ∀ s : P, ∃ β : ℝ → ℝ, ContDiff ℝ ∞ β ∧ Periodic β 1 ∧ β s = 1 ∧
      ∀ r ∈ (P.erase s : Set ℝ), β r = 0 := fun ⟨s, hs⟩ =>
    exists_periodic_bump (P.erase s).finite_toSet fun r hr ⟨k, hk⟩ => by
      obtain ⟨hne, hr⟩ := Finset.mem_erase.1 hr
      exact hne (hP s hs r hr k hk)
  choose β hβ hper hone hzero using hb
  have hw : ∀ s : P, ∃ w, Real.sigmoid w = 2 * v s := fun s => by
    have h : 2 * v s ∈ range Real.sigmoid := by
      rw [Real.range_sigmoid]
      exact ⟨by linarith [(hv s s.2).1], by linarith [(hv s s.2).2]⟩
    exact h
  choose w hw using hw
  refine ⟨fun t => Real.sigmoid (∑ s : P, w s * β s t) / 2,
    (contDiff_sigmoid.of_le le_top).comp (ContDiff.sum fun s _ => contDiff_const.mul (hβ s))
      |>.div_const 2, fun t => by simp only [hper _ t], fun t => ⟨?_, ?_⟩, fun s hs => ?_⟩
  · linarith [Real.sigmoid_pos (∑ s : P, w s * β s t)]
  · linarith [Real.sigmoid_lt_one (∑ s : P, w s * β s t)]
  · show Real.sigmoid _ / 2 = v s
    rw [Finset.sum_eq_single ⟨s, hs⟩ (fun r _ hr => by
      rw [hzero r s (by
        simp only [Finset.coe_erase, mem_sdiff, Finset.mem_coe, mem_singleton_iff]
        exact ⟨hs, fun e => hr (Subtype.ext e.symm)⟩), mul_zero]) (by simp), hone, mul_one, hw]
    ring

variable {F : Type*} [TopologicalSpace F] [ChartedSpace (EuclideanHalfSpace 2) F]
  [IsManifold (𝓡∂ 2) ∞ F]

namespace StatedTangle

open Tangle

/-- A diagram is related, by any transitive relation that contains isotopy and the exchanges of
heights of consecutive ends, to one over the same shadow with ends above one half in which the
height tells apart the points above one half and the others over given finitely many points have
given levels below one half. -/
theorem exists_levelled (α : StatedTangle F) (hT : α.toTangle.IsEmbeddedDiagram) {X : Set F}
    (hX : X.Finite) (lev : F → ℝ) (hlev : ∀ x ∈ X, lev x ∈ Ioo (0 : ℝ) (1 / 2))
    {r : StatedTangle F → StatedTangle F → Prop}
    (hiso : ∀ {β γ}, β.IsIsotopic γ → r β γ) (htrans : ∀ {β γ δ}, r β γ → r γ δ → r β δ)
    (hex : ∀ u hu, ∀ p q, α.toTangle.endComponent p = α.toTangle.endComponent q → u p < u q →
      (∀ e, α.toTangle.endComponent e = α.toTangle.endComponent p → ¬(u p < u e ∧ u e < u q)) →
      ∀ hu', r ⟨hT.withEndHeights u hu, α.state⟩
        ⟨hT.withEndHeights (u ∘ Equiv.swap p q) hu', α.state⟩) :
    ∃ α' : StatedTangle F, r α α' ∧ α'.toTangle.IsEmbeddedDiagram ∧
      (α.IsPlus → α'.IsPlus) ∧ Prod.fst '' α'.image = Prod.fst '' α.image ∧
      (∀ z ∈ α'.image, (𝓡∂ 2).IsBoundaryPoint z.1 → 1 / 2 < z.2) ∧
      (∀ z ∈ α'.image, z.2 ≠ 1 / 2) ∧
      (∀ z ∈ α'.image, ∀ z' ∈ α'.image, 1 / 2 < z.2 → z.2 = z'.2 → z = z') ∧
      (∀ b r, IsTransverseAt b r α.toTangle.strands → IsTransverseAt b r α'.toTangle.strands) ∧
      ∀ z ∈ α'.image, z.2 < 1 / 2 → z.1 ∈ X → z.2 = lev z.1 := by
  classical
  set R := hT.raisedTangle (fun _ => true) with hR
  have hRe := hT.isEmbeddedDiagram_raisedTangle (fun _ => true)
  -- the times of each loop over the points
  have hfin : ∀ i, {t | t ∈ Ico (0 : ℝ) 1 ∧ (R.loop i t).proj.1 ∈ X}.Finite := fun i =>
    Finite.of_finite_image (f := fun t => (R.loop i t).proj.1)
      (hX.subset (image_subset_iff.2 fun t ht => ht.2)) fun s hs t ht e => by
        obtain ⟨-, k, hk⟩ := hRe.2.2.1 i i s t e
        have h₁ : ((-1 : ℤ) : ℝ) < k := by push_cast; linarith [hs.1.1, hs.1.2, ht.1.1, ht.1.2]
        have h₂ : (k : ℝ) < (1 : ℤ) := by push_cast; linarith [hs.1.1, hs.1.2, ht.1.1, ht.1.2]
        have := Int.cast_lt.1 h₁
        have := Int.cast_lt.1 h₂
        obtain rfl : k = 0 := by omega
        simpa using hk.symm
  choose g hg hgp hgm hgv using fun i => exists_periodic_eq (hfin i).toFinset
    (fun s hs t ht k hk => by
      simp only [Finite.mem_toFinset, mem_ofPred_eq, mem_Ico] at hs ht
      have h₁ : ((-1 : ℤ) : ℝ) < k := by push_cast; linarith
      have h₂ : (k : ℝ) < (1 : ℤ) := by push_cast; linarith
      have := Int.cast_lt.1 h₁
      have := Int.cast_lt.1 h₂
      obtain rfl : k = 0 := by omega
      simpa using hk)
    (fun t => lev (R.loop i t).proj.1)
    fun t ht => hlev _ ((Finite.mem_toFinset _).1 ht).2
  let H : R.Heights :=
    { loopHeight := g
      loopLength := fun i t => (R.loop i t).vector.2
      arcHeight := fun i t => (R.arc i t).height
      arcLength := fun _ _ => 1
      contDiff_loopHeight := hg
      contDiff_loopLength := fun i =>
        contMDiff_iff_contDiff.1 (contMDiff_vectorSnd.comp (R.isTangleBand.loops.smooth i))
      contDiffOn_arcHeight := fun i => contMDiffOn_iff_contDiffOn.1
        (contMDiff_height.comp_contMDiffOn (R.isTangleBand.smooth i))
      contDiffOn_arcLength := fun _ => contDiffOn_const
      periodic_loopHeight := hgp
      periodic_loopLength := fun i t => by simp only [R.isTangleBand.loops.periodic i t]
      loopHeight_mem := fun i t => ⟨(hgm i t).1, by linarith [(hgm i t).2]⟩
      arcHeight_mem := R.isTangleBand.arc_height
      loopLength_pos := fun i t => by
        obtain ⟨c, hc, e⟩ := hRe.1 i t
        show 0 < (R.loop i t).vector.2
        rw [e]; exact hc
      arcLength_pos := fun _ _ _ => one_pos
      mul_pos := hRe.mul_pos_of_ends _ fun p q _ h => h }
  have hv : R.IsVertical := hRe.isVertical
  have hloop : ∀ i t, ((H.tangle hv).loop i t).proj = ((R.loop i t).proj.1, g i t) := fun i t =>
    Prod.ext rfl (show (1 - 1 : ℝ) * _ + 1 * g i t = g i t by ring)
  have harc : ∀ i t, ((H.tangle hv).arc i t).proj = (R.arc i t).proj := fun i t =>
    Prod.ext rfl (show (1 - 1 : ℝ) * _ + 1 * (R.arc i t).height = (R.arc i t).height by ring)
  have hpts : ∀ z ∈ (H.tangle hv).image,
      (∃ i t, z = ((R.loop i t).proj.1, g i t) ∧ t ∈ Ico (0 : ℝ) 1) ∨
        ∃ i, ∃ t ∈ Icc (0 : ℝ) 1, z = (R.arc i t).proj := by
    rintro _ ⟨w, hw, rfl⟩
    rcases hw with hw | hw
    · obtain ⟨i, t, rfl⟩ := mem_iUnion.1 hw
      refine .inl ⟨i, Int.fract t, ?_, Int.fract_nonneg t, Int.fract_lt_one t⟩
      show ((H.tangle hv).loop i t).proj = _
      rw [hloop, Int.fract, ← mul_one ((⌊t⌋ : ℝ)), (hgp i).sub_int_mul_eq,
        (R.isTangleBand.loops.periodic i).sub_int_mul_eq]
    · obtain ⟨i, t, ht, rfl⟩ := mem_iUnion.1 hw
      exact .inr ⟨i, t, ht, harc i t⟩
  have hhigh : ∀ i, ∀ t ∈ Icc (0 : ℝ) 1, 1 / 2 < (R.arc i t).proj.2 := fun i t ht =>
    hT.half_lt_height_raisedTangle (fun _ => true) rfl ht
  refine ⟨⟨H.tangle hv, α.state⟩, htrans (α.rel_raisedTangle hT _ hiso htrans
    fun u hu p q hc hlt hgap _ _ hu' => hex u hu p q hc hlt hgap hu')
    (hiso (Heights.isIsotopic ⟨R, α.state⟩ H hv)),
    ⟨(H.isVertical_tangle hv).loop, (H.isVertical_tangle hv).arc, hRe.2.2⟩, id,
    ?_, fun z hz hb => ?_, fun z hz => ?_, fun z hz z' hz' hlt e => ?_,
    fun b r ht => IsTransverseAt.of_shadow_eq α.toTangle.isTangle_strands
      (H.tangle hv).isTangle_strands (fun c s => by cases c <;> rfl) ht,
    fun z hz hlt hzX => ?_⟩
  · -- the shadow is unchanged
    show Prod.fst '' (H.tangle hv).image = _
    simp only [Tangle.image, Tangle.support, image_union, image_iUnion, ← range_comp, image_image]
    rfl
  · rcases hpts z hz with ⟨i, t, rfl, -⟩ | ⟨i, t, ht, rfl⟩
    · exact absurd hb (((𝓡∂ 2).isInteriorPoint_iff_not_isBoundaryPoint _).1
        (R.isTangleBand.loop_interior i t))
    · exact hhigh i t ht
  · rcases hpts z hz with ⟨i, t, rfl, -⟩ | ⟨i, t, ht, rfl⟩
    · exact (hgm i t).2.ne
    · exact (hhigh i t ht).ne'
  · rcases hpts z hz with ⟨i, t, rfl, -⟩ | ⟨i, t, ht, rfl⟩
    · exact absurd hlt (hgm i t).2.le.not_gt
    rcases hpts z' hz' with ⟨j, s, rfl, -⟩ | ⟨j, s, hs, rfl⟩
    · exact absurd (lt_of_lt_of_eq hlt e) (hgm j s).2.le.not_gt
    have h₁ := hT.height_raisedTangle_mem (fun _ => true) (i := i) rfl ht
    have h₂ := hT.height_raisedTangle_mem (fun _ => true) (i := j) rfl hs
    rw [show (R.arc i t).proj.2 = (R.arc j s).proj.2 from e] at h₁
    obtain rfl : i = j := eq_of_mem_raisedInterval h₁ h₂
    exact congrArg (fun s => (R.arc i s).proj)
      (hT.injOn_height_raisedTangle (fun _ => true) rfl ht hs e)
  · rcases hpts z hz with ⟨i, t, rfl, ht⟩ | ⟨i, t, ht, rfl⟩
    · exact hgv i t ((Finite.mem_toFinset _).2 ⟨ht, hzX⟩)
    · exact absurd hlt (hhigh i t ht).le.not_gt

end StatedTangle

end Canon.Skein

end
