import Canon.Other.Proofs.Lemmas.Combinatorics.AdjacentExchange
import Canon.Other.Proofs.Lemmas.Skein.NormalPosition.ShadowIsotopy
import Canon.Other.Proofs.Lemmas.Skein.TangleResolution.Heights
import Canon.Other.Proofs.Lemmas.Skein.TangleSupport
import Canon.Other.Proofs.Skein.Stated.Simple

/-!
# Reordering the heights of the ends of an embedded diagram

Over the shadow of an embedded diagram the heights of the ends may be chosen freely, as long as
two ends over one boundary edge differ. The diagram is isotopic to the one with any heights of the
same order, and any two orders are joined by exchanges of ends consecutive in height.

## Main declarations

* `Canon.Skein.Tangle.IsEmbeddedDiagram.withEndHeights`
* `Canon.Skein.StatedTangle.isIsotopic_withEndHeights`
* `Canon.Skein.StatedTangle.rel_withEndHeights_of_forall_exchange`
-/

noncomputable section

open Set
open scoped Manifold ContDiff

namespace Canon.Skein

variable {F : Type*} [TopologicalSpace F] [ChartedSpace (EuclideanHalfSpace 2) F]
  [IsManifold (𝓡∂ 2) ∞ F]

namespace Tangle

variable {T : Tangle F}

/-- The boundary edge of an end, as a set of points. -/
def endComponent (T : Tangle F) (p : T.End) : Set F :=
  connectedComponentIn ((𝓡∂ 2).boundary F) (T.endPoint p).proj.1

/-- Two ends are on one boundary edge when their edges are equal. -/
lemma sameBoundaryEdge_iff_endComponent_eq (p q : T.End) :
    SameBoundaryEdge (T.endPoint p).proj.1 (T.endPoint q).proj.1 ↔
      T.endComponent p = T.endComponent q :=
  ⟨fun h => connectedComponentIn_eq h, fun h => by
    show _ ∈ T.endComponent p
    rw [h]
    exact mem_connectedComponentIn (T.isTangleBand.end_boundary q.1 q.2)⟩

/-- The heights of ends over one boundary edge tell the ends apart. -/
lemma injective_endComponent_height :
    Function.Injective fun p : T.End => (T.endComponent p,
      (⟨(T.endPoint p).height, T.isTangleBand.arc_height p.1 _ (endTime_mem p.2)⟩ :
        Ioo (0 : ℝ) 1)) :=
  fun p q h => not_not.1 fun hne => T.isTangleBand.heights_ne p q hne
    ((sameBoundaryEdge_iff_endComponent_eq p q).2 (congrArg Prod.fst h))
    (congrArg (fun z : Set F × Ioo (0 : ℝ) 1 => (z.2 : ℝ)) h)

/-- The height along an arc that changes evenly between chosen heights of its two ends. -/
def affineHeight (T : Tangle F) (u : T.End → Ioo (0 : ℝ) 1) (i : Fin T.numArcs) (t : ℝ) : ℝ :=
  (1 - t) * (u (i, false) : ℝ) + t * (u (i, true) : ℝ)

lemma affineHeight_endTime (u : T.End → Ioo (0 : ℝ) 1) (i : Fin T.numArcs) (b : Bool) :
    T.affineHeight u i (endTime b) = u (i, b) := by
  cases b <;> simp [affineHeight, endTime]

lemma affineHeight_mem (u : T.End → Ioo (0 : ℝ) 1) (i : Fin T.numArcs) {t : ℝ}
    (ht : t ∈ Icc (0 : ℝ) 1) : T.affineHeight u i t ∈ Ioo (0 : ℝ) 1 :=
  convexComb_mem ht (u _).2 (u _).2

lemma contDiff_affineHeight (u : T.End → Ioo (0 : ℝ) 1) (i : Fin T.numArcs) :
    ContDiff ℝ ∞ (T.affineHeight u i) :=
  ((contDiff_const.sub contDiff_id).mul contDiff_const).add (contDiff_id.mul contDiff_const)

/-- The loops of an embedded diagram and its arcs with chosen heights of the ends form a band. -/
lemma IsEmbeddedDiagram.isTangleBand_affineHeight (hT : T.IsEmbeddedDiagram)
    (u : T.End → Ioo (0 : ℝ) 1) (hu : Function.Injective fun p => (T.endComponent p, u p)) :
    IsTangleBand T.loop
      fun i t => vertPoint (T.arc i t).proj.1 (T.affineHeight u i t) 1 := by
  have hy : ∀ i, ContMDiffOn 𝓘(ℝ) (𝓡∂ 2) ∞ (fun t => (T.arc i t).proj.1) (Icc 0 1) := fun i =>
    contMDiff_shadow.comp_contMDiffOn (T.isTangleBand.smooth i)
  have hk : ∀ i, ContMDiffOn 𝓘(ℝ) 𝓘(ℝ) ∞ (fun t => (T.arc i t).height) (Icc 0 1) := fun i =>
    contMDiff_height.comp_contMDiffOn (T.isTangleBand.smooth i)
  have hk' : ∀ i, ContMDiffOn 𝓘(ℝ) 𝓘(ℝ) ∞ (T.affineHeight u i) (Icc 0 1) := fun i =>
    (contDiff_affineHeight u i).contMDiff.contMDiffOn
  refine ⟨T.isTangleBand.loops,
    fun i => contMDiffOn_vertPoint (hy i) (hk' i) contMDiffOn_const,
    fun i j s hs t ht e => hT.2.2.2.2 i j s hs t ht (congrArg Prod.fst e :),
    fun i j s t ht e => hT.2.2.2.1 i j s t ht (congrArg Prod.fst e :),
    T.isTangleBand.loop_height, fun i t ht => affineHeight_mem u i ht,
    T.isTangleBand.loop_interior, T.isTangleBand.arc_interior, T.isTangleBand.end_boundary,
    fun i b => ?_, fun i t ht => ?_, fun i b => ⟨1, one_pos, rfl⟩, fun p q hpq he e => ?_⟩
  · have h := T.isTangleBand.transverse i b
    erw [arcVelocity_prodMk_fst (endTime_mem b)
      ((hy i _ (endTime_mem b)).mdifferentiableWithinAt (by simp))
      ((hk' i _ (endTime_mem b)).mdifferentiableWithinAt (by simp))]
    erw [← arcVelocity_prodMk_fst (endTime_mem b)
      ((hy i _ (endTime_mem b)).mdifferentiableWithinAt (by simp))
      ((hk i _ (endTime_mem b)).mdifferentiableWithinAt (by simp))]
    exact h
  · refine linearIndependent_vertical ?_ one_ne_zero
    obtain ⟨c, hc, e⟩ := hT.2.1 i t ht
    erw [arcVelocity_prodMk_fst ht ((hy i t ht).mdifferentiableWithinAt (by simp))
      ((hk' i t ht).mdifferentiableWithinAt (by simp))]
    rw [← arcVelocity_prodMk_fst ht ((hy i t ht).mdifferentiableWithinAt (by simp))
      ((hk i t ht).mdifferentiableWithinAt (by simp))]
    refine fst_ne_zero_of_linearIndependent hc.ne' ?_
    rw [← e]
    exact T.isTangleBand.independent i t ht
  · simp only [height_vertPoint, affineHeight_endTime] at e
    exact hpq (hu (Prod.ext ((sameBoundaryEdge_iff_endComponent_eq p q).1 he) (Subtype.ext e)))

/-- The tangle over the shadow of an embedded diagram whose ends have the chosen heights. -/
@[reducible] def IsEmbeddedDiagram.withEndHeights (hT : T.IsEmbeddedDiagram)
    (u : T.End → Ioo (0 : ℝ) 1) (hu : Function.Injective fun p => (T.endComponent p, u p)) :
    Tangle F where
  numLoops := T.numLoops
  numArcs := T.numArcs
  loop := T.loop
  arc i t := vertPoint (T.arc i t).proj.1 (T.affineHeight u i t) 1
  isTangleBand := hT.isTangleBand_affineHeight u hu

/-- New heights on an embedded diagram keep the order needed for an isotopy as soon as they keep
the order of the heights of the ends over each boundary edge. -/
lemma IsEmbeddedDiagram.mul_pos_of_ends (hT : T.IsEmbeddedDiagram) (f : T.Param → ℝ)
    (hf : ∀ p q : T.End, T.endComponent p = T.endComponent q →
      (T.endPoint p).height < (T.endPoint q).height → f (T.endParam p) < f (T.endParam q))
    (x y : T.Param) (hne : (T.pointAt x).proj ≠ (T.pointAt y).proj)
    (h : (T.pointAt x).proj.1 = (T.pointAt y).proj.1 ∨
      SameBoundaryEdge (T.pointAt x).proj.1 (T.pointAt y).proj.1) :
    0 < ((T.pointAt x).height - (T.pointAt y).height) * (f x - f y) := by
  rcases h with h | h
  · exact absurd (hT.proj_eq h) hne
  have key : ∀ z, (T.pointAt z).proj.1 ∈ (𝓡∂ 2).boundary F → ∃ p, T.endParam p = z := by
    rintro (⟨i, t⟩ | ⟨i, t, ht⟩) hz
    · exact absurd hz (((𝓡∂ 2).isInteriorPoint_iff_not_isBoundaryPoint _).1
        (T.isTangleBand.loop_interior i t))
    · obtain ⟨b, rfl⟩ := T.mem_endTimes_of_boundary i ht hz
      exact ⟨(i, b), rfl⟩
  have h' : (T.pointAt y).proj.1 ∈ connectedComponentIn ((𝓡∂ 2).boundary F)
      (T.pointAt x).proj.1 := h
  obtain ⟨p, rfl⟩ := key x (connectedComponentIn_nonempty_iff.1 ⟨_, h'⟩)
  obtain ⟨q, rfl⟩ := key y (connectedComponentIn_subset _ _ h')
  rw [pointAt_endParam, pointAt_endParam] at hne h ⊢
  have hc := (sameBoundaryEdge_iff_endComponent_eq p q).1 h
  rcases lt_or_gt_of_ne (T.isTangleBand.heights_ne p q (fun e => hne (by rw [e])) h) with hlt | hlt
  · exact mul_pos_of_neg_of_neg (sub_neg.2 hlt) (sub_neg.2 (hf p q hc hlt))
  · exact _root_.mul_pos (sub_pos.2 hlt) (sub_pos.2 (hf q p hc.symm hlt))

variable (hT : T.IsEmbeddedDiagram) {u : T.End → Ioo (0 : ℝ) 1}
  (hu : Function.Injective fun p => (T.endComponent p, u p))

lemma IsEmbeddedDiagram.proj_endPoint_withEndHeights (p : T.End) :
    ((hT.withEndHeights u hu).endPoint p).proj = ((T.endPoint p).proj.1, (u p : ℝ)) :=
  Prod.ext rfl (affineHeight_endTime u p.1 p.2)

/-- Chosen heights of the ends do not spoil an embedded diagram. -/
lemma IsEmbeddedDiagram.isEmbeddedDiagram_withEndHeights :
    (hT.withEndHeights u hu).IsEmbeddedDiagram :=
  ⟨hT.1, fun _ _ _ => ⟨1, one_pos, rfl⟩, hT.2.2⟩

end Tangle

namespace StatedTangle

open Tangle

/-- An embedded diagram is isotopic to the one with any end heights of the same order. -/
theorem isIsotopic_withEndHeights (α : StatedTangle F) (hT : α.toTangle.IsEmbeddedDiagram)
    {u : α.End → Ioo (0 : ℝ) 1}
    (hu : Function.Injective fun p => (α.toTangle.endComponent p, u p))
    (h : ∀ p q, α.toTangle.endComponent p = α.toTangle.endComponent q →
      ((α.endPoint p).height < (α.endPoint q).height ↔ u p < u q)) :
    α.IsIsotopic ⟨hT.withEndHeights u hu, α.state⟩ := by
  have hv := hT.1
  let H : α.toTangle.Heights :=
    { loopHeight := fun i t => (α.loop i t).height
      loopLength := fun i t => (α.loop i t).vector.2
      arcHeight := α.toTangle.affineHeight u
      arcLength := fun _ _ => 1
      contDiff_loopHeight := fun i =>
        contMDiff_iff_contDiff.1 (contMDiff_height.comp (α.isTangleBand.loops.smooth i))
      contDiff_loopLength := fun i =>
        contMDiff_iff_contDiff.1 (contMDiff_vectorSnd.comp (α.isTangleBand.loops.smooth i))
      contDiffOn_arcHeight := fun i => (contDiff_affineHeight u i).contDiffOn
      contDiffOn_arcLength := fun _ => contDiffOn_const
      periodic_loopHeight := fun i t => by simp only [α.isTangleBand.loops.periodic i t]
      periodic_loopLength := fun i t => by simp only [α.isTangleBand.loops.periodic i t]
      loopHeight_mem := α.isTangleBand.loop_height
      arcHeight_mem := fun i _ ht => affineHeight_mem u i ht
      loopLength_pos := fun i t => by obtain ⟨c, hc, e⟩ := hv i t; simp [e, hc]
      arcLength_pos := fun _ _ _ => one_pos
      mul_pos := hT.mul_pos_of_ends _ fun p q hc hlt => by
        simp only [endParam, Sum.elim_inr, affineHeight_endTime]
        exact (h p q hc).1 hlt }
  have hv₀ : α.toTangle.IsVertical := hT.isVertical
  have heq : (⟨H.tangle hv₀, α.state⟩ : StatedTangle F) = ⟨hT.withEndHeights u hu, α.state⟩ := by
    have hl : H.loopStage 1 = α.loop := funext fun i => funext fun t => by
      obtain ⟨c, -, e⟩ := hv i t
      simp [Heights.loopStage, H, e, ← eq_vertPoint e]
    have ha : H.arcStage 1 =
        fun i t => vertPoint (α.arc i t).proj.1 (α.toTangle.affineHeight u i t) 1 :=
      funext fun i => funext fun t => by simp [Heights.arcStage, H]
    simp only [Heights.tangle]
    congr 1
    congr 1
  exact heq ▸ Heights.isIsotopic α H hv₀

/-- Two choices of the end heights over the shadow and with the signs of an embedded diagram are
related by a transitive relation containing isotopy, as soon as it relates each exchange of ends
consecutive on one edge that puts them into the order of the second choice, against that of the
first. -/
theorem rel_withEndHeights_of_forall_exchange (α : StatedTangle F)
    (hT : α.toTangle.IsEmbeddedDiagram) {r : StatedTangle F → StatedTangle F → Prop}
    (hiso : ∀ {β γ}, β.IsIsotopic γ → r β γ) (htrans : ∀ {β γ δ}, r β γ → r γ δ → r β δ)
    {u₀ v : α.End → Ioo (0 : ℝ) 1}
    (hu₀ : Function.Injective fun p => (α.toTangle.endComponent p, u₀ p))
    (hv : Function.Injective fun p => (α.toTangle.endComponent p, v p))
    (hswap : ∀ u hu, ∀ p q, α.toTangle.endComponent p = α.toTangle.endComponent q → u p < u q →
      (∀ e, α.toTangle.endComponent e = α.toTangle.endComponent p → ¬(u p < u e ∧ u e < u q)) →
      v q < v p → u₀ p < u₀ q → ∀ hu',
      r ⟨hT.withEndHeights u hu, α.state⟩
        ⟨hT.withEndHeights (u ∘ Equiv.swap p q) hu', α.state⟩) :
    r ⟨hT.withEndHeights u₀ hu₀, α.state⟩ ⟨hT.withEndHeights v hv, α.state⟩ := by
  obtain ⟨_, h⟩ := rel_of_forall_exchange α.toTangle.endComponent
    (r := fun u w => ∀ hu, ∃ hw, r ⟨hT.withEndHeights u hu, α.state⟩
      ⟨hT.withEndHeights w hw, α.state⟩)
    (fun h₁ h₂ hu => by
      obtain ⟨hv, h₁⟩ := h₁ hu
      obtain ⟨hw, h₂⟩ := h₂ hv
      exact ⟨hw, htrans h₁ h₂⟩)
    hu₀ hv
    (fun u _ hsame hu => ⟨hv, hiso
      (isIsotopic_withEndHeights ⟨hT.withEndHeights u hu, α.state⟩
        (hT.isEmbeddedDiagram_withEndHeights hu) (u := v) hv fun p q hc => by
          have hp := congrArg Prod.snd (hT.proj_endPoint_withEndHeights hu p)
          have hq := congrArg Prod.snd (hT.proj_endPoint_withEndHeights hu q)
          simp only at hp hq
          exact (show (_ : ℝ) < _ ↔ (u p : ℝ) < (u q : ℝ) by
            rw [← hp, ← hq]; rfl).trans (hsame p q hc))⟩)
    (fun u _ p q hc hlt hgap hv' h₀ hu => by
      have hσ : ∀ e, α.toTangle.endComponent (Equiv.swap p q e) = α.toTangle.endComponent e :=
        fun e => by
          rcases eq_or_ne e p with rfl | h1
          · rw [Equiv.swap_apply_left, hc]
          rcases eq_or_ne e q with rfl | h2
          · rw [Equiv.swap_apply_right, hc]
          · rw [Equiv.swap_apply_of_ne_of_ne h1 h2]
      exact ⟨fun a b h => (Equiv.swap p q).injective (hu (by simpa [hσ] using h)),
        hswap u hu p q hc hlt hgap hv' h₀ _⟩)
    hu₀
  exact h

end StatedTangle

end Canon.Skein
