import Canon.Other.Proofs.Lemmas.Skein.StripModel.Frame
import Canon.Other.Proofs.Lemmas.Skein.TangleSupport

/-!
# Tangles of the models given by curves in coordinates

A tangle over the model triangle or square is the same as finitely many curves in the coordinate
set with vectors along them that satisfy the conditions on a tangle there. A smooth family of such
curves is an isotopy, and tangles with the same framed points are isotopic.
-/

noncomputable section

open Set
open scoped Manifold ContDiff Topology

namespace Canon.Skein

namespace StripModel

open Bigon (Spot dom jetAt jetSet uniqueDiffOn_dom)

variable {b : Bool} {n m : ℕ}

/-- The conditions on a tangle of a model in coordinates. -/
structure IsBand (b : Bool) (c : Fin n ⊕ Fin m → ℝ → Spot × Spot) : Prop where
  smooth : ∀ k, ContDiffOn ℝ ∞ (c k) (dom k)
  periodic : ∀ i, Function.Periodic (c (.inl i)) 1
  mem : ∀ k, ∀ t ∈ dom k, (c k t).1 ∈ stripSet b
  height : ∀ k, ∀ t ∈ dom k, (c k t).1.2.2 ∈ Ioo (0 : ℝ) 1
  loop_interior : ∀ i t, (c (.inl i) t).1.1 ∈ Ioo (0 : ℝ) 1
  arc_interior : ∀ i, ∀ t ∈ Ioo (0 : ℝ) 1, (c (.inr i) t).1.1 ∈ Ioo (0 : ℝ) 1
  ends : ∀ i e, (c (.inr i) (endTime e)).1.1 = 0 ∨ (c (.inr i) (endTime e)).1.1 = 1
  injective : ∀ k l, ∀ s ∈ dom k, ∀ t ∈ dom l, (c k s).1 = (c l t).1 →
    k = l ∧ (s = t ∨ (∃ i, k = .inl i) ∧ ∃ j : ℤ, t = s + j)
  independent : ∀ k, ∀ t ∈ dom k,
    LinearIndependent ℝ ![derivWithin (fun u => (c k u).1) (dom k) t, (c k t).2]
  transverse : ∀ i e,
    (derivWithin (fun u => (c (.inr i) u).1) (Icc 0 1) (endTime e)).1 ≠ 0
  vertical : ∀ i e, ∃ a > (0 : ℝ), (c (.inr i) (endTime e)).2 = (0, 0, a)
  ends_ne : ∀ p q : Fin m × Bool, p ≠ q →
    SameEdge b (c (.inr p.1) (endTime p.2)).1 (c (.inr q.1) (endTime q.2)).1 →
    (c (.inr p.1) (endTime p.2)).1.2.2 ≠ (c (.inr q.1) (endTime q.2)).1.2.2

namespace IsBand

variable {c : Fin n ⊕ Fin m → ℝ → Spot × Spot}

lemma endTime_mem_dom (i : Fin m) (e : Bool) : endTime e ∈ dom (n := n) (.inr i) := endTime_mem e

lemma hasDerivWithinAt_pos (h : IsBand b c) (k : Fin n ⊕ Fin m) {t : ℝ} (ht : t ∈ dom k) :
    HasDerivWithinAt (fun u => (c k u).1) (derivWithin (fun u => (c k u).1) (dom k) t) (dom k) t :=
  (((h.smooth k).fst t ht).differentiableWithinAt (by simp)).hasDerivWithinAt

lemma linearIndependent_frame (h : IsBand b c) (k : Fin n ⊕ Fin m) {t : ℝ} (ht : t ∈ dom k) :
    LinearIndependent ℝ ![pointDeriv b (c k t).1 (derivWithin (fun u => (c k u).1) (dom k) t),
      pointDeriv b (c k t).1 (c k t).2] := by
  refine LinearIndependent.pair_iff.2 fun r s e => LinearIndependent.pair_iff.1
    (h.independent k t ht) r s (pointDeriv_injective (h.mem k t ht) ?_)
  rw [map_add, map_smul, map_smul, map_zero]
  exact e

lemma isTangleBand (h : IsBand b c) :
    IsTangleBand (fun i t => frameOf b (c (.inl i) t)) fun i t => frameOf b (c (.inr i) t) where
  loops :=
    { smooth := fun i => contMDiffOn_univ.1
        (contMDiffOn_frameOf_comp (h.smooth (.inl i)) (h.mem (.inl i)))
      periodic := fun i t => congrArg (frameOf b) (h.periodic i t)
      injective := fun i j s t e => by
        obtain ⟨e₁, e₂⟩ := h.injective (.inl i) (.inl j) s (mem_univ s) t (mem_univ t)
          (pointAt_injOn b (h.mem (.inl i) s (mem_univ s)) (h.mem (.inl j) t (mem_univ t)) e)
        refine ⟨Sum.inl_injective e₁, ?_⟩
        rcases e₂ with rfl | ⟨-, e₂⟩
        exacts [⟨0, by simp⟩, e₂]
      independent := fun i t => by
        have e := mfderivWithin_pointAt (mem_univ t) uniqueDiffWithinAt_univ
          (fun u _ => h.mem (.inl i) u (mem_univ u)) (h.hasDerivWithinAt_pos (.inl i) (mem_univ t))
        rw [mfderivWithin_univ] at e
        rw [show curveVelocity thickeningModel (fun u => (frameOf b (c (.inl i) u)).proj) t = _
          from e]
        exact h.linearIndependent_frame (.inl i) (mem_univ t) }
  smooth i := contMDiffOn_frameOf_comp (h.smooth (.inr i)) (h.mem (.inr i))
  injective i j s hs t ht e := by
    obtain ⟨e₁, e₂⟩ := h.injective (.inr i) (.inr j) s hs t ht
      (pointAt_injOn b (h.mem (.inr i) s hs) (h.mem (.inr j) t ht) e)
    refine ⟨Sum.inr_injective e₁, ?_⟩
    rcases e₂ with e₂ | ⟨⟨a, e₂⟩, -⟩
    exacts [e₂, absurd e₂ (by simp)]
  disjoint i j s t ht e :=
    absurd (h.injective (.inl i) (.inr j) s (mem_univ s) t ht
      (pointAt_injOn b (h.mem (.inl i) s (mem_univ s)) (h.mem (.inr j) t ht) e)).1 (by simp)
  loop_height i t := h.height (.inl i) t (mem_univ t)
  arc_height i t ht := h.height (.inr i) t ht
  loop_interior i t := isInteriorPoint_iff.2 (by
    show (coordAt b (pointAt b _)).1 ∈ _
    rw [coordAt_pointAt (h.mem (.inl i) t (mem_univ t))]
    exact h.loop_interior i t)
  arc_interior i t ht := isInteriorPoint_iff.2 (by
    show (coordAt b (pointAt b _)).1 ∈ _
    rw [coordAt_pointAt (h.mem (.inr i) t (Ioo_subset_Icc_self ht))]
    exact h.arc_interior i t ht)
  end_boundary i e := isBoundaryPoint_iff.2 (by
    show (coordAt b (pointAt b _)).1 = 0 ∨ (coordAt b (pointAt b _)).1 = 1
    rw [coordAt_pointAt (h.mem (.inr i) _ (endTime_mem e))]
    exact h.ends i e)
  transverse i e := by
    rw [show arcVelocity (fun u => (frameOf b (c (.inr i) u)).proj) (endTime e) = _ from
      mfderivWithin_pointAt (endTime_mem e) (uniqueDiffOn_Icc_zero_one _ (endTime_mem e))
        (fun u hu => h.mem (.inr i) u hu) (h.hasDerivWithinAt_pos (.inr i) (endTime_mem e))]
    exact (pointDeriv_fst_eq_zero_iff (h.mem (.inr i) _ (endTime_mem e)) (h.ends i e) _).not.2
      (h.transverse i e)
  independent i t ht := by
    rw [show arcVelocity (fun u => (frameOf b (c (.inr i) u)).proj) t = _ from
      mfderivWithin_pointAt ht (uniqueDiffOn_Icc_zero_one t ht)
        (fun u hu => h.mem (.inr i) u hu) (h.hasDerivWithinAt_pos (.inr i) ht)]
    exact h.linearIndependent_frame (.inr i) ht
  vertical i e := by
    obtain ⟨a, ha, he⟩ := h.vertical i e
    refine ⟨a, ha, ?_⟩
    show pointDeriv b (c (.inr i) (endTime e)).1 (c (.inr i) (endTime e)).2 = _
    rw [he, pointDeriv_vertical (h.mem (.inr i) _ (endTime_mem e))]
  heights_ne := by
    intro p q hpq hs
    have hs' := sameEdge_of_sameBoundaryEdge (b := b)
      (q := (frameOf b (c (.inr p.1) (endTime p.2))).proj)
      (q' := (frameOf b (c (.inr q.1) (endTime q.2))).proj) hs
    refine h.ends_ne p q hpq ?_
    simp only [frameOf] at hs'
    rwa [coordAt_pointAt (h.mem (.inr p.1) _ (endTime_mem p.2)),
      coordAt_pointAt (h.mem (.inr q.1) _ (endTime_mem q.2))] at hs'

/-- The tangle of a band in coordinates. -/
@[simps]
def tangle (h : IsBand b c) : Tangle (surface b).punctured where
  numLoops := n
  numArcs := m
  loop i t := frameOf b (c (.inl i) t)
  arc i t := frameOf b (c (.inr i) t)
  isTangleBand := h.isTangleBand

lemma frameCoord_image_support (h : IsBand b c) :
    frameCoord b '' h.tangle.support = ⋃ k, c k '' dom k := by
  simp only [Tangle.support, tangle, image_union, image_iUnion, ← range_comp, image_image,
    iUnion_sum, dom, Sum.elim_inl, Sum.elim_inr, image_univ]
  refine congr (congrArg _ (iUnion_congr fun i => congrArg range (funext fun t => ?_)))
    (iUnion_congr fun i => image_congr fun t ht => ?_)
  exacts [frameCoord_frameOf (h.mem (.inl i) t (mem_univ t)),
    frameCoord_frameOf (h.mem (.inr i) t ht)]

end IsBand

/-- Tangles with the same framed points are isotopic. -/
lemma isIsotopic_of_support_eq {T T' : Tangle (surface b).punctured} (h : T.support = T'.support) :
    T.IsIsotopic T' :=
  StatedTangle.IsIsotopic.toTangle (α := ⟨T, fun _ => 1⟩) (β := ⟨T', fun _ => 1⟩)
    (StatedTangle.isIsotopic_of_support_eq h fun _ _ _ => rfl)

/-- Bands with the same points and vectors give isotopic tangles. -/
lemma IsBand.isIsotopic_of_image_eq {n' m' : ℕ} {c : Fin n ⊕ Fin m → ℝ → Spot × Spot}
    {c' : Fin n' ⊕ Fin m' → ℝ → Spot × Spot} (h : IsBand b c) (h' : IsBand b c')
    (he : (⋃ k, c k '' dom k) = ⋃ k, c' k '' dom k) : h.tangle.IsIsotopic h'.tangle :=
  isIsotopic_of_support_eq ((frameCoord_injective b).image_injective (by
    rw [h.frameCoord_image_support, h'.frameCoord_image_support, he]))

/-! ### The coordinates of a tangle -/

variable (T : Tangle (surface b).punctured)

/-- The coordinates of the components of a tangle. -/
def bandOf : Fin T.numLoops ⊕ Fin T.numArcs → ℝ → Spot × Spot :=
  Sum.elim (fun i t => frameCoord b (T.loop i t)) fun i t => frameCoord b (T.arc i t)

lemma derivWithin_bandOf_arc (i : Fin T.numArcs) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    derivWithin (fun u => (frameCoord b (T.arc i u)).1) (Icc 0 1) t =
      coordDeriv b (T.arc i t).proj (arcVelocity (fun u => (T.arc i u).proj) t) :=
  (hasDerivWithinAt_coordAt ((T.contMDiffOn_arcCurve i t ht).mdifferentiableWithinAt
    (by simp))).derivWithin (uniqueDiffOn_Icc_zero_one t ht)

lemma derivWithin_bandOf_loop (i : Fin T.numLoops) (t : ℝ) :
    derivWithin (fun u => (frameCoord b (T.loop i u)).1) univ t =
      coordDeriv b (T.loop i t).proj
        (curveVelocity thickeningModel (fun u => (T.loop i u).proj) t) := by
  have h := hasDerivWithinAt_coordAt (b := b) (γ := fun u => (T.loop i u).proj) (s := univ)
    (((T.closedPart.contMDiff_curve i) t).mdifferentiableAt (by simp)).mdifferentiableWithinAt
  rw [mfderivWithin_univ] at h
  exact h.derivWithin uniqueDiffWithinAt_univ

/-- The coordinates of a tangle form a band. -/
lemma isBand_bandOf : IsBand b (bandOf T) where
  smooth k := by
    rcases k with i | i
    exacts [contDiffOn_frameCoord_comp (T.isTangleBand.loops.smooth i).contMDiffOn,
      contDiffOn_frameCoord_comp (T.isTangleBand.smooth i)]
  periodic i t := congrArg (frameCoord b) (T.isTangleBand.loops.periodic i t)
  mem k t _ := by
    rcases k with i | i <;> exact coordAt_mem _
  height k t ht := by
    rcases k with i | i
    exacts [T.isTangleBand.loop_height i t, T.isTangleBand.arc_height i t ht]
  loop_interior i t := isInteriorPoint_iff.1 (T.isTangleBand.loop_interior i t)
  arc_interior i t ht := isInteriorPoint_iff.1 (T.isTangleBand.arc_interior i t ht)
  ends i e := isBoundaryPoint_iff.1 (T.isTangleBand.end_boundary i e)
  injective k l s hs t ht e := by
    rcases k with i | i <;> rcases l with j | j <;>
      simp only [bandOf, Sum.elim_inl, Sum.elim_inr, frameCoord] at e <;>
      replace e := coordAt_injective b e
    · obtain ⟨rfl, h⟩ := T.isTangleBand.loops.injective i j s t e
      exact ⟨rfl, .inr ⟨⟨i, rfl⟩, h⟩⟩
    · exact absurd e (T.isTangleBand.disjoint i j s t ht)
    · exact absurd e.symm (T.isTangleBand.disjoint j i t s hs)
    · obtain ⟨rfl, h⟩ := T.isTangleBand.injective i j s hs t ht e
      exact ⟨rfl, .inl h⟩
  independent k t ht := by
    have key : ∀ {q : (surface b).punctured × ℝ} {v w : EuclideanSpace ℝ (Fin 2) × ℝ},
        LinearIndependent ℝ ![v, w] →
        LinearIndependent ℝ ![coordDeriv b q v, coordDeriv b q w] := fun {q v w} hv =>
      LinearIndependent.pair_iff.2 fun r s e => LinearIndependent.pair_iff.1 hv r s
        ((coordDeriv_bijective q).injective (by
          rw [map_add, map_smul, map_smul, map_zero]; exact e))
    rcases k with i | i
    · simp only [dom, bandOf, Sum.elim_inl, derivWithin_bandOf_loop]
      exact key (T.isTangleBand.loops.independent i t)
    · simp only [dom, bandOf, Sum.elim_inr, derivWithin_bandOf_arc T i ht]
      exact key (T.isTangleBand.independent i t ht)
  transverse i e := by
    simp only [bandOf, Sum.elim_inr, derivWithin_bandOf_arc T i (endTime_mem e)]
    have h := T.isTangleBand.transverse i e
    rw [← pointDeriv_coordDeriv (T.arc i (endTime e)).proj
      (arcVelocity (fun u => (T.arc i u).proj) (endTime e))] at h
    exact (pointDeriv_fst_eq_zero_iff (coordAt_mem _)
      (isBoundaryPoint_iff.1 (T.isTangleBand.end_boundary i e)) _).not.1 h
  vertical i e := by
    obtain ⟨a, ha, he⟩ := T.isTangleBand.vertical i e
    refine ⟨a, ha, pointDeriv_injective (coordAt_mem (T.arc i (endTime e)).proj) ?_⟩
    show pointDeriv b (coordAt b (T.arc i (endTime e)).proj)
      (coordDeriv b (T.arc i (endTime e)).proj (T.arc i (endTime e)).2) = _
    rw [pointDeriv_vertical (coordAt_mem _)]
    exact (pointDeriv_coordDeriv _ _).trans he
  ends_ne p q hpq e :=
    T.isTangleBand.heights_ne p q hpq (sameBoundaryEdge_of_sameEdge
      (isBoundaryPoint_iff.1 (T.isTangleBand.end_boundary p.1 p.2)) e)

lemma tangle_bandOf : (isBand_bandOf T).tangle = T := by
  obtain ⟨nl, na, l, a, h⟩ := T
  simp [IsBand.tangle, bandOf, frameOf_frameCoord]

/-- A smooth family of bands is an isotopy. -/
lemma isIsotopic_of_family {F : ℝ → Fin n ⊕ Fin m → ℝ → Spot × Spot}
    (hF : ∀ k, ContDiffOn ℝ ∞ (fun q : ℝ × ℝ => F q.1 k q.2) (univ ×ˢ dom k))
    (hB : ∀ s, IsBand b (F s)) : (hB 0).tangle.IsIsotopic (hB 1).tangle :=
  .rel _ _ ⟨Equiv.refl _, fun _ => false, Equiv.refl _, fun _ => false,
    fun i q => frameOf b (F q.1 (.inl i) q.2), fun i q => frameOf b (F q.1 (.inr i) q.2),
    fun i => contMDiffOn_univ.1 ((contMDiffOn_frameOf_comp (hF (.inl i))
      fun q hq => (hB q.1).mem (.inl i) q.2 hq.2).mono fun _ _ => ⟨mem_univ _, mem_univ _⟩),
    fun i => contMDiffOn_frameOf_comp (hF (.inr i)) fun q hq => (hB q.1).mem (.inr i) q.2 hq.2,
    fun s => (hB s).isTangleBand, fun _ _ => rfl, fun _ _ _ => rfl, fun _ _ => rfl,
    fun _ _ _ => rfl⟩

/-- A smooth family of bands between two bands is an isotopy of their tangles. -/
lemma IsBand.isIsotopic_of_family {c c' : Fin n ⊕ Fin m → ℝ → Spot × Spot} (h : IsBand b c)
    (h' : IsBand b c') (F : ℝ → Fin n ⊕ Fin m → ℝ → Spot × Spot)
    (hF : ∀ k, ContDiffOn ℝ ∞ (fun q : ℝ × ℝ => F q.1 k q.2) (univ ×ˢ dom k))
    (hB : ∀ s, IsBand b (F s)) (h0 : ∀ k, EqOn (F 0 k) (c k) (dom k))
    (h1 : ∀ k, EqOn (F 1 k) (c' k) (dom k)) : h.tangle.IsIsotopic h'.tangle := by
  refine ((isIsotopic_of_image_eq h (hB 0) ?_).trans _ _ _
    (StripModel.isIsotopic_of_family hF hB)).trans _ _ _ (isIsotopic_of_image_eq (hB 1) h' ?_)
  · exact iUnion_congr fun k => ((h0 k).image_eq).symm
  · exact iUnion_congr fun k => (h1 k).image_eq

end StripModel

end Canon.Skein
