import Canon.Other.Proofs.Lemmas.Skein.NormalPosition.FaceArcs
import Canon.Other.Proofs.Lemmas.Skein.Reduced.CornerSpan
import Canon.Other.Proofs.Lemmas.Skein.Reduced.Homotopic

/-!
# Small corner arcs over a diagram

A chord close to a marked point misses the shadow of a given tangle, so a product of corner arcs
and an embedded diagram is the class of one embedded diagram. Such chords are not trivial when no
corner arc is.

## Main results

* `Canon.Skein.StatedTangle.isEmbeddedDiagram_stack`
* `Canon.Skein.IsCornerChart.exists_chordArc_disjoint`
* `Canon.Skein.IsCornerChart.not_isTrivialArc_chordArc`
-/

noncomputable section

open Set Real
open scoped Manifold ContDiff

namespace Canon.Skein

namespace StatedTangle

variable {F : Type*} [TopologicalSpace F] [ChartedSpace (EuclideanHalfSpace 2) F]
  [IsManifold (𝓡∂ 2) ∞ F] {α β : StatedTangle F}

/-- The arcs of the upper factor keep their shadows in a stack. -/
lemma proj_arc_stack_left (i : Fin α.numArcs) (t : ℝ) :
    ((α.stack β).arc (Fin.castAdd β.numArcs i) t).proj.1 = (α.arc i t).proj.1 := by
  simp [heightMap]

/-- The arcs of the lower factor keep their shadows in a stack. -/
lemma proj_arc_stack_right (i : Fin β.numArcs) (t : ℝ) :
    ((α.stack β).arc (Fin.natAdd α.numArcs i) t).proj.1 = (β.arc i t).proj.1 := by
  simp [heightMap]

/-- The loops of the upper factor keep their shadows in a stack. -/
lemma proj_loop_stack_left (i : Fin α.numLoops) (t : ℝ) :
    ((α.stack β).loop (Fin.castAdd β.numLoops i) t).proj.1 = (α.loop i t).proj.1 := by
  simp [heightMap]

/-- The loops of the lower factor keep their shadows in a stack. -/
lemma proj_loop_stack_right (i : Fin β.numLoops) (t : ℝ) :
    ((α.stack β).loop (Fin.natAdd α.numLoops i) t).proj.1 = (β.loop i t).proj.1 := by
  simp [heightMap]

/-- A stack of embedded diagrams with disjoint shadows is an embedded diagram. -/
theorem isEmbeddedDiagram_stack (hα : α.toTangle.IsEmbeddedDiagram)
    (hβ : β.toTangle.IsEmbeddedDiagram)
    (h : ∀ x ∈ α.support, ∀ y ∈ β.support, x.proj.1 ≠ y.proj.1) :
    (α.stack β).toTangle.IsEmbeddedDiagram := by
  have hA : ∀ i, ∀ t ∈ Icc (0 : ℝ) 1, α.arc i t ∈ α.support := fun i t ht =>
    .inr (mem_iUnion.2 ⟨i, mem_image_of_mem _ ht⟩)
  have hB : ∀ i, ∀ t ∈ Icc (0 : ℝ) 1, β.arc i t ∈ β.support := fun i t ht =>
    .inr (mem_iUnion.2 ⟨i, mem_image_of_mem _ ht⟩)
  have hA' : ∀ i t, α.loop i t ∈ α.support := fun i t => .inl (mem_iUnion.2 ⟨i, t, rfl⟩)
  have hB' : ∀ i t, β.loop i t ∈ β.support := fun i t => .inl (mem_iUnion.2 ⟨i, t, rfl⟩)
  have hLL : ∀ i j s t, (α.loop i s).proj.1 ≠ (β.loop j t).proj.1 := fun i j s t =>
    h _ (hA' i s) _ (hB' j t)
  have hAA : ∀ i j, ∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1,
      (α.arc i s).proj.1 ≠ (β.arc j t).proj.1 := fun i j s hs t ht => h _ (hA i s hs) _ (hB j t ht)
  obtain ⟨a1, a2, a3, a4, a5⟩ := hα
  obtain ⟨b1, b2, b3, b4, b5⟩ := hβ
  have vec : ∀ {z : FramedPoint F} (b : ℝ), (∃ c > (0 : ℝ), z.vector = (0, c)) →
      ∃ c > (0 : ℝ), (heightMap (1 / 2) b z).vector = (0, c) := by
    rintro z b ⟨c, hc, e⟩
    exact ⟨1 / 2 * c, by positivity, by simp [heightMap, FramedPoint.vector] at e ⊢; simp [e]⟩
  refine ⟨fun i t => ?_, fun i t ht => ?_, fun i j s t e => ?_, fun i j s t ht e => ?_,
    fun i j s hs t ht e => ?_⟩
  · induction i using Fin.addCases with
    | left i => simpa using vec (1 / 2) (a1 i t)
    | right i => simpa using vec 0 (b1 i t)
  · induction i using Fin.addCases with
    | left i => simpa using vec (1 / 2) (a2 i t ht)
    | right i => simpa using vec 0 (b2 i t ht)
  · induction i using Fin.addCases <;> induction j using Fin.addCases <;>
      simp only [Fin.append_left, Fin.append_right] at e
    · obtain ⟨rfl, hk⟩ := a3 _ _ s t e
      exact ⟨rfl, hk⟩
    · exact absurd e (hLL _ _ s t)
    · exact absurd e.symm (hLL _ _ t s)
    · obtain ⟨rfl, hk⟩ := b3 _ _ s t e
      exact ⟨rfl, hk⟩
  · induction i using Fin.addCases <;> induction j using Fin.addCases <;>
      simp only [Fin.append_left, Fin.append_right] at e
    · exact a4 _ _ s t ht e
    · exact h _ (hA' _ s) _ (hB _ t ht) e
    · exact h _ (hA _ t ht) _ (hB' _ s) e.symm
    · exact b4 _ _ s t ht e
  · induction i using Fin.addCases <;> induction j using Fin.addCases <;>
      simp only [Fin.append_left, Fin.append_right] at e
    · obtain ⟨rfl, hk⟩ := a5 _ _ s hs t ht e
      exact ⟨rfl, hk⟩
    · exact absurd e (hAA _ _ s hs t ht)
    · exact absurd e.symm (hAA _ _ t ht s hs)
    · obtain ⟨rfl, hk⟩ := b5 _ _ s hs t ht e
      exact ⟨rfl, hk⟩

end StatedTangle

namespace Tangle

variable {F : Type*} [TopologicalSpace F] [ChartedSpace (EuclideanHalfSpace 2) F]
  [IsManifold (𝓡∂ 2) ∞ F] {T T' : Tangle F} {i : Fin T.numArcs}

/-- A trivial arc stays trivial when other components are left out. -/
lemma IsTrivialArc.of_shadows (h : T.IsTrivialArc i) {j : Fin T'.numArcs}
    (e : Fin T'.numArcs → Fin T.numArcs) (e' : Fin T'.numLoops → Fin T.numLoops)
    (he : Function.Injective e) (hj : e j = i)
    (ha : ∀ k t, (T.arc (e k) t).proj.1 = (T'.arc k t).proj.1)
    (hl : ∀ k t, (T.loop (e' k) t).proj.1 = (T'.loop k t).proj.1) : T'.IsTrivialArc j := by
  subst hj
  obtain ⟨H, hH, h₀, h₁, hends, hoff⟩ := h
  refine ⟨H, hH, fun t ht => (h₀ t ht).trans (ha j t), h₁, fun s hs => ?_, fun q hq => ⟨?_, ?_⟩⟩
  · rw [← ha j 0, ← ha j 1]
    exact hends s hs
  · intro k t
    rw [← hl k t]
    exact (hoff q hq).1 (e' k) t
  · intro k hk t ht
    rw [← ha k t]
    exact (hoff q hq).2 (e k) (he.ne hk) t ht

end Tangle

namespace IsCornerChart

variable {S : MarkedSurface} {p : S.carrier} {ψ : EuclideanHalfSpace 2 → S.carrier}
  (hψ : IsCornerChart S p ψ)

/-- Close enough to the marked point a chord misses the shadow of a given tangle. -/
theorem exists_chordArc_disjoint (T : Tangle S.punctured) :
    ∃ y, ∀ {hb ha : ℝ} (hhb : hb ∈ Ioo (0 : ℝ) 1) (hha : ha ∈ Ioo (0 : ℝ) 1) (hne : hb ≠ ha)
      (ε ε' : ℤˣ), ∀ x ∈ (hψ.chordArc y hhb hha hne ε ε').support, ∀ z ∈ T.support,
        x.proj.1 ≠ z.proj.1 := by
  obtain ⟨U, hU, hUe⟩ := isOpen_induced_iff.1
    (T.isCompact_surfaceShadow.isClosed.isOpen_compl.preimage hψ.chart.1.continuous)
  obtain ⟨d, hd, hball⟩ := Metric.isOpen_iff.1 hU (halfPlanePoint 0).1
    (hUe.ge (show ψ (halfPlanePoint 0) ∈ T.surfaceShadowᶜ from fun h =>
      T.surfaceShadow_notMem_marked (hψ.origin ▸ h) hψ.mem))
  refine ⟨log (d / 2), fun {hb ha} hhb hha hne ε ε' x hx z hz e => ?_⟩
  obtain ⟨v, hv, hxv⟩ : ∃ v ∈ Icc (0 : ℝ) 1, x.proj.1 = hψ.wedgePoint v (log (d / 2)) := by
    rcases hx with hx | hx
    · exact (mem_iUnion.1 hx).choose.elim0
    · obtain ⟨k, v, hv, rfl⟩ := mem_iUnion.1 hx
      exact ⟨v, hv, rfl⟩
  have hmem : ψ (planeCoords (wedgeX v (log (d / 2))) (wedgeY v (log (d / 2)))) ∉
      T.surfaceShadow := by
    refine hUe.le (hball ?_)
    rw [Metric.mem_ball, EuclideanSpace.dist_eq, Fin.sum_univ_two,
      planeCoords_zero (wedgeX_nonneg hv _), planeCoords_one (wedgeX_nonneg hv _)]
    simp [halfPlanePoint, sq_wedge, exp_log (half_pos hd), sqrt_sq (half_pos hd).le]
    linarith
  refine hmem ⟨z.proj, mem_image_of_mem _ hz, ?_⟩
  rw [← hψ.val_wedgePoint hv, ← hxv, e]

include hψ in
/-- Scaling a corner chart gives a corner chart. -/
lemma scale {r : ℝ} (hr : 0 < r) :
    IsCornerChart S p
      (ψ ∘ fun v => planeCoords (edgeScale r r 0 v.1 0) (edgeScale r r 0 v.1 1)) := by
  refine ⟨hψ.mem, hψ.chart.comp (isPositiveHalfPlaneChart_edgeScale hr hr 0), ?_,
    fun x hx => hψ.isolated _ hx⟩
  show ψ _ = p
  rw [← hψ.origin]
  congr 1
  refine Subtype.ext ?_
  ext i
  fin_cases i <;> simp [planeCoords, edgeScale, halfPlanePoint]

/-- A chord is not trivial when no corner arc at its marked point is. -/
theorem not_isTrivialArc_chordArc
    (hproper : ∀ {φ : EuclideanHalfSpace 2 → S.carrier} (hφ : IsCornerChart S p φ),
      IsBadArc S (hφ.cornerArc (-1) 1))
    (y : ℝ) {hb ha : ℝ} (hhb : hb ∈ Ioo (0 : ℝ) 1) (hha : ha ∈ Ioo (0 : ℝ) 1) (hne : hb ≠ ha)
    (ε ε' : ℤˣ) : ¬(hψ.chordArc y hhb hha hne ε ε').toTangle.IsTrivialArc (0 : Fin 1) := by
  rintro ⟨H, hH, h₀, h₁, hends, -⟩
  have hr : 0 < exp (y + log 2) := exp_pos _
  set hφ := hψ.scale hr
  have harc : ∀ t ∈ Icc (0 : ℝ) 1, ((hφ.cornerArc (-1) 1).arc (0 : Fin 1) t).proj.1 =
      hψ.wedgePoint (1 - t) y := by
    intro t ht
    have hm : 1 - t ∈ Icc (0 : ℝ) 1 := ⟨sub_nonneg.2 ht.2, sub_le_self _ ht.1⟩
    refine Subtype.ext ?_
    rw [hφ.proj_cornerArc _ _ ht, hφ.val_wedgePoint hm, hψ.val_wedgePoint hm]
    show ψ (planeCoords _ _) = _
    have hw := wedgeX_nonneg hm (-log 2)
    simp only [edgeScale, planeCoords_zero hw, planeCoords_one hw]
    congr 2 <;> simp [wedgeX, wedgeY, exp_add, exp_neg, exp_log two_pos] <;> ring
  refine (hproper hφ).2 (0 : Fin 1) ⟨fun q => H (q.1, 1 - q.2), ?_, fun t ht => ?_,
    fun t ht => h₁ _ ⟨sub_nonneg.2 ht.2, sub_le_self _ ht.1⟩, fun s hs => ?_,
    fun q _ => ⟨fun j => j.elim0, fun j hj => absurd (Subsingleton.elim (α := Fin 1) j 0) hj⟩⟩
  · exact hH.comp (Continuous.continuousOn (by fun_prop)) fun q hq =>
      ⟨hq.1, sub_nonneg.2 hq.2.2, sub_le_self _ hq.2.1⟩
  · rw [harc t ht]
    exact h₀ _ ⟨sub_nonneg.2 ht.2, sub_le_self _ ht.1⟩
  · obtain ⟨e₀, e₁⟩ := hends s hs
    constructor
    · rw [harc 0 (left_mem_Icc.2 zero_le_one)]
      simp only [sub_zero]
      exact e₁
    · rw [harc 1 (right_mem_Icc.2 zero_le_one)]
      simp only [sub_self]
      exact e₀

end IsCornerChart

end Canon.Skein

end
