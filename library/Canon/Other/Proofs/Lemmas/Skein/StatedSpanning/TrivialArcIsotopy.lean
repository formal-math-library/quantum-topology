import Canon.Other.Proofs.Lemmas.Skein.EndColumn.Reshape
import Canon.Other.Proofs.Lemmas.Skein.Splitting.Slot
import Canon.Other.Proofs.Lemmas.Skein.Stated.ReversedCap
import Canon.Other.Proofs.Lemmas.Skein.StatedSpanning.TrivialArcFamily
import Canon.Other.Proofs.Lemmas.Skein.StatedSpanning.TrivialTurning
import Canon.Other.Proofs.Lemmas.Skein.TangleResolution.Heights

/-!
# Upright arcs over a half plane chart

A tangle that is one vertically framed arc with injective shadow in the range of a half plane chart
is isotopic to an arc of the chart with height falling at constant speed from its higher end, and
two such arcs with the same signs whose higher ends come on the same side of the lower ones are
isotopic.

## Main results

* `Canon.Skein.StatedTangle.exists_descendingArc`
* `Canon.Skein.StatedTangle.isIsotopic_of_isUprightArc`
-/

noncomputable section

open Set Filter Function Complex
open scoped Manifold ContDiff Topology Real

namespace Canon.Skein

variable {F : Type*} [TopologicalSpace F] [ChartedSpace (EuclideanHalfSpace 2) F]
  [IsManifold (𝓡∂ 2) ∞ F]

/-- The tangle has no loop and one arc, whose shadow is injective and whose framing points
vertically upwards. -/
structure Tangle.IsUprightArc (T : Tangle F) : Prop where
  numLoops_eq : T.numLoops = 0
  numArcs_eq : T.numArcs = 1
  upright : ∀ i, ∀ t ∈ Icc (0 : ℝ) 1, ∃ c > (0 : ℝ), (T.arc i t).vector = (0, c)
  injOn : ∀ i, InjOn (fun t => (T.arc i t).proj.1) (Icc 0 1)

namespace Tangle.IsUprightArc

variable {T : Tangle F}

/-- The only arc. -/
lemma arc_eq (h : T.IsUprightArc) (i j : Fin T.numArcs) : i = j :=
  Fin.ext (by have := i.isLt; have := j.isLt; have := h.numArcs_eq; omega)

lemma isVertical (h : T.IsUprightArc) : T.IsVertical :=
  ⟨fun i => absurd i.isLt (by simp [h.numLoops_eq]), h.upright⟩

lemma support_eq (h : T.IsUprightArc) (i : Fin T.numArcs) :
    T.support = T.arc i '' Icc 0 1 := by
  have : IsEmpty (Fin T.numLoops) := by rw [h.numLoops_eq]; infer_instance
  rw [Tangle.support, iUnion_of_empty, empty_union]
  exact Subset.antisymm (iUnion_subset fun j => by rw [h.arc_eq j i])
    (subset_iUnion (fun j => T.arc j '' Icc 0 1) i)

end Tangle.IsUprightArc

/-- A real function that is least at the start of the unit interval does not fall there. -/
lemma nonneg_of_hasDerivWithinAt_start {h : ℝ → ℝ} {h' : ℝ}
    (hd : HasDerivWithinAt h h' (Icc 0 1) 0) (hle : ∀ t ∈ Icc (0 : ℝ) 1, h 0 ≤ h t) : 0 ≤ h' := by
  have : (𝓝[Icc (0 : ℝ) 1 \ {0}] 0).NeBot := by
    rw [Icc_sdiff_left]
    exact mem_closure_iff_nhdsWithin_neBot.1
      (by rw [closure_Ioc zero_ne_one]; exact left_mem_Icc.2 zero_le_one)
  refine ge_of_tendsto (hasDerivWithinAt_iff_tendsto_slope.1 hd) ?_
  filter_upwards [self_mem_nhdsWithin] with t ht
  rw [slope_def_field, sub_zero]
  exact div_nonneg (sub_nonneg.2 (hle t ht.1)) ht.1.1

/-- A real function that is least at the end of the unit interval does not rise there. -/
lemma nonpos_of_hasDerivWithinAt_end {h : ℝ → ℝ} {h' : ℝ}
    (hd : HasDerivWithinAt h h' (Icc 0 1) 1) (hle : ∀ t ∈ Icc (0 : ℝ) 1, h 1 ≤ h t) : h' ≤ 0 := by
  have : (𝓝[Icc (0 : ℝ) 1 \ {1}] 1).NeBot := by
    rw [Icc_sdiff_right]
    exact mem_closure_iff_nhdsWithin_neBot.1
      (by rw [closure_Ico zero_ne_one]; exact right_mem_Icc.2 zero_le_one)
  refine le_of_tendsto (hasDerivWithinAt_iff_tendsto_slope.1 hd) ?_
  filter_upwards [self_mem_nhdsWithin] with t ht
  rw [slope_def_field]
  exact div_nonpos_of_nonneg_of_nonpos (sub_nonneg.2 (hle t ht.1)) (sub_nonpos.2 ht.1.2)

variable [T2Space F] {o : ManifoldOrientation (𝓡∂ 2) F} {f : EuclideanHalfSpace 2 → F}

/-- An upright arc in the range of a chart is an arc of the chart with height falling from its
higher end, whose velocity has a logarithm with the angles of an arc above the edge. -/
theorem StatedTangle.exists_descendingArc (hf : IsPositiveHalfPlaneChart o f) {α : StatedTangle F}
    (hα : α.toTangle.IsUprightArc)
    (hr : ∀ i, ∀ t ∈ Icc (0 : ℝ) 1, (α.arc i t).proj.1 ∈ range f) {p q : α.End}
    (hpq : (α.endPoint q).height < (α.endPoint p).height) :
    ∃ (ζ L : ℝ → ℂ) (hband : IsTangleBand (fun i : Fin 0 => i.elim0) fun _ : Fin 1 => fun t =>
        edgeFramed (ζ t) (descent (5 / 8) (3 / 8) t) 0 (5 / 8 - 3 / 8)),
      ContDiffOn ℝ ∞ ζ (Icc 0 1) ∧ ContDiffOn ℝ ∞ L (Icc 0 1) ∧ InjOn ζ (Icc 0 1) ∧
      (∀ b, (ζ (endTime b)).im = 0) ∧ (∀ t ∈ Ioo (0 : ℝ) 1, 0 < (ζ t).im) ∧
      (∀ t ∈ Icc (0 : ℝ) 1, exp (L t) = derivWithin ζ (Icc 0 1) t) ∧
      (L 0).im ∈ Ioo 0 π ∧ ((ζ 0).re < (ζ 1).re → (L 1).im ∈ Ioo (-π) 0) ∧
      ((ζ 1).re < (ζ 0).re → (L 1).im ∈ Ioo π (2 * π)) ∧ (ζ 0).re ≠ (ζ 1).re ∧
      f (edgeCoordsPoint (ζ 0)) = (α.endPoint p).proj.1 ∧
      f (edgeCoordsPoint (ζ 1)) = (α.endPoint q).proj.1 ∧
      (∀ t ∈ Icc (0 : ℝ) 1,
        f (edgeCoordsPoint (ζ t)) = (α.arc p.1 (cond p.2 (1 - t) t)).proj.1) ∧
      α.IsIsotopic ((isFreeColumn_empty F hf).insert (edgeArc _ hband (α.state p) (α.state q))) :=
          by
  obtain ⟨i, b⟩ := p
  obtain ⟨j, c⟩ := q
  obtain rfl := hα.arc_eq i j
  obtain rfl : c = !b := by cases b <;> cases c <;> simp_all
  have hne : Nonempty (EuclideanHalfSpace 2) := ⟨edgeCoordsPoint 0⟩
  have hU : UniqueDiffOn ℝ (Icc (0 : ℝ) 1) := uniqueDiffOn_Icc zero_lt_one
  set g : ℝ → F := fun t => (α.arc i t).proj.1 with hg
  set Q : ℝ → EuclideanHalfSpace 2 := fun t => invFun f (g t) with hQ
  set ζ₀ : ℝ → ℂ := fun t => ((Q t).1 1 : ℂ) + ((Q t).1 0 : ℂ) * I with hζ₀
  have hfQ : ∀ t ∈ Icc (0 : ℝ) 1, f (Q t) = g t := fun t ht => invFun_eq (hr i t ht)
  have hgs : ContMDiffOn 𝓘(ℝ) (𝓡∂ 2) ∞ g (Icc 0 1) :=
    contMDiff_shadow.comp_contMDiffOn (α.isTangleBand.smooth i)
  have hQs : ContMDiffOn 𝓘(ℝ) (𝓡∂ 2) ∞ Q (Icc 0 1) := fun t ht => by
    have h := hf.contMDiffAt_invFun (Q t)
    rw [hfQ t ht] at h
    exact h.comp_contMDiffWithinAt t (hgs t ht)
  have hcoord : ∀ k, ContDiffOn ℝ ∞ (fun t => (Q t).1 k) (Icc 0 1) := fun k =>
    contMDiffOn_iff_contDiffOn.1 (((EuclideanSpace.proj (𝕜 := ℝ) k).contMDiff.comp
      (𝓡∂ 2).contMDiff).comp_contMDiffOn hQs)
  have hζ₀s : ContDiffOn ℝ ∞ ζ₀ (Icc 0 1) :=
    ((ofRealCLM.contDiff.comp_contDiffOn (hcoord 1))).add
      ((ofRealCLM.contDiff.comp_contDiffOn (hcoord 0)).mul contDiffOn_const)
  have him0 : ∀ t, (ζ₀ t).im = (Q t).1 0 := fun t => by simp [hζ₀]
  have hpt : ∀ t, edgeCoordsPoint (ζ₀ t) = Q t := fun t => Subtype.ext <| by
    rw [val_edgeCoordsPoint (by rw [him0]; exact (Q t).2), edgeCoords_apply]
    ext k
    fin_cases k <;> simp [hζ₀]
  have hbd : ∀ b, (ζ₀ (endTime b)).im = 0 := fun b => by
    have h := α.isTangleBand.end_boundary i b
    change (𝓡∂ 2).IsBoundaryPoint (g (endTime b)) at h
    rw [← hfQ _ (endTime_mem b), hf.isBoundaryPoint_iff, isBoundaryPoint_halfPlane] at h
    rw [him0, h]
  have hpos : ∀ t ∈ Ioo (0 : ℝ) 1, 0 < (ζ₀ t).im := fun t ht => by
    rw [him0]
    refine lt_of_le_of_ne (Q t).2 fun e => ?_
    have h := α.isTangleBand.arc_interior i t ht
    change (𝓡∂ 2).IsInteriorPoint (g t) at h
    rw [ModelWithCorners.isInteriorPoint_iff_not_isBoundaryPoint,
      ← hfQ t (Ioo_subset_Icc_self ht), hf.isBoundaryPoint_iff, isBoundaryPoint_halfPlane] at h
    exact h e.symm
  have him : ∀ t ∈ Icc (0 : ℝ) 1, 0 ≤ (ζ₀ t).im := fun t _ => (him0 t).symm ▸ (Q t).2
  -- the velocity in the chart is that of the shadow
  have hvel : ∀ t ∈ Icc (0 : ℝ) 1, shadowVelocity g t = differential (𝓡∂ 2) (𝓡∂ 2) f (Q t)
      (edgeCoords (derivWithin ζ₀ (Icc 0 1) t)) := fun t ht => by
    have hq := hasMFDerivWithinAt_edgeCoordsPoint ht him
      (hζ₀s.differentiableOn (by simp) t ht).hasDerivWithinAt
    rw [show (fun u => edgeCoordsPoint (ζ₀ u)) = Q from funext hpt] at hq
    have hc := ((hf.2.1.mdifferentiableAt (by simp)).hasMFDerivAt.comp_hasMFDerivWithinAt t hq)
      |>.congr_of_eventuallyEq (eventually_nhdsWithin_of_forall fun u hu => (hfQ u hu).symm)
        (hfQ t ht).symm
    have e : mfderivWithin 𝓘(ℝ) (𝓡∂ 2) g (Icc 0 1) t = _ :=
      hc.mfderivWithin (uniqueMDiffWithinAt_iff_uniqueDiffWithinAt.2 (hU t ht))
    rw [shadowVelocity, e]
    exact congrArg (differential (𝓡∂ 2) (𝓡∂ 2) f (Q t)) (one_smul ℝ _)
  have harc : ∀ t ∈ Icc (0 : ℝ) 1,
      (arcVelocity (fun u => (α.arc i u).proj) t).1 = shadowVelocity g t := fun t ht =>
    arcVelocity_prodMk_fst (x := g) (h := fun u => (α.arc i u).height) ht
      ((hgs t ht).mdifferentiableWithinAt (by simp))
      (((contMDiff_height.comp_contMDiffOn (α.isTangleBand.smooth i)) t ht).mdifferentiableWithinAt
        (by simp))
  have hne₀ : ∀ t ∈ Icc (0 : ℝ) 1, derivWithin ζ₀ (Icc 0 1) t ≠ 0 := fun t ht e => by
    obtain ⟨l, hl, hvec⟩ := hα.upright i t ht
    have h := α.isTangleBand.independent i t ht
    rw [show (α.arc i t).vector = (0, l) from hvec] at h
    refine fst_ne_zero_of_linearIndependent hl.ne' h ?_
    rw [harc t ht, hvel t ht, e, map_zero, map_zero]
  have htr : ∀ b, (derivWithin ζ₀ (Icc 0 1) (endTime b)).im ≠ 0 := fun b e => by
    refine α.isTangleBand.transverse i b ?_
    rw [harc _ (endTime_mem b), hvel _ (endTime_mem b)]
    have hb : (𝓡∂ 2).IsBoundaryPoint (Q (endTime b)) := by
      rw [isBoundaryPoint_halfPlane, ← him0]
      exact hbd b
    exact mfderiv_apply_zero_of_isBoundaryPoint (hf.2.1.mdifferentiableAt (by simp)) hb
      (hf.isBoundaryPoint_iff.2 hb) _ (by rw [edgeCoords_apply]; simpa using e)
  have hinj₀ : InjOn ζ₀ (Icc 0 1) := fun s hs t ht e => hα.injOn i hs ht <| by
    show g s = g t
    rw [← hfQ s hs, ← hfQ t ht, ← hpt, ← hpt, e]
  -- run from the higher end
  let τ : ℝ → ℝ := fun t => cond b (1 - t) t
  have hτs : ContDiff ℝ ∞ τ := by
    cases b <;> simp only [τ, Bool.cond_true, Bool.cond_false] <;> fun_prop
  have hτm : MapsTo τ (Icc 0 1) (Icc 0 1) := fun t ht => by
    cases b <;> simp only [τ, Bool.cond_true, Bool.cond_false, mem_Icc] <;>
      constructor <;> linarith [ht.1, ht.2]
  have hττ : ∀ t, τ (τ t) = t := fun t => by cases b <;> simp [τ]
  have hτend : ∀ d, τ (endTime d) = endTime (xor b d) := fun d => by
    cases b <;> cases d <;> simp [τ, endTime]
  have hτo : ∀ t ∈ Ioo (0 : ℝ) 1, τ t ∈ Ioo (0 : ℝ) 1 := fun t ht => by
    cases b <;> simp only [τ, Bool.cond_true, Bool.cond_false, mem_Ioo] <;>
      constructor <;> linarith [ht.1, ht.2]
  set ζ : ℝ → ℂ := fun t => ζ₀ (τ t) with hζ
  have hζs : ContDiffOn ℝ ∞ ζ (Icc 0 1) := hζ₀s.comp hτs.contDiffOn hτm
  have hτd : ∀ t, HasDerivAt τ (cond b (-1) 1) t := fun t => by
    cases b
    · exact hasDerivAt_id t
    · simpa [τ] using (hasDerivAt_id t).const_sub 1
  have hd : ∀ t ∈ Icc (0 : ℝ) 1, derivWithin ζ (Icc 0 1) t =
      (cond b (-1 : ℝ) 1) • derivWithin ζ₀ (Icc 0 1) (τ t) := fun t ht =>
    (((hζ₀s.differentiableOn (by simp) _ (hτm ht)).hasDerivWithinAt).scomp t
      (hτd t).hasDerivWithinAt hτm).derivWithin (hU t ht)
  have hne : ∀ t ∈ Icc (0 : ℝ) 1, derivWithin ζ (Icc 0 1) t ≠ 0 := fun t ht => by
    rw [hd t ht]
    exact smul_ne_zero (by cases b <;> norm_num) (hne₀ _ (hτm ht))
  have hne' : ∀ d, (derivWithin ζ (Icc 0 1) (endTime d)).im ≠ 0 := fun d => by
    rw [hd _ (endTime_mem d), Complex.smul_im, hτend, smul_eq_mul]
    exact mul_ne_zero (by cases b <;> norm_num) (htr _)
  have he0 : ∀ d, (ζ (endTime d)).im = 0 := fun d => by
    show (ζ₀ (τ (endTime d))).im = 0
    rw [hτend]; exact hbd _
  have hp : ∀ t ∈ Ioo (0 : ℝ) 1, 0 < (ζ t).im := fun t ht => hpos _ (hτo t ht)
  have himζ : ∀ t ∈ Icc (0 : ℝ) 1, 0 ≤ (ζ t).im := fun t ht => him _ (hτm ht)
  have hinj : InjOn ζ (Icc 0 1) := fun s hs t ht e => by
    rw [← hττ s, ← hττ t, hinj₀ (hτm hs) (hτm ht) e]
  have hder : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivWithinAt (fun u => (ζ u).im)
      (derivWithin ζ (Icc 0 1) t).im (Icc 0 1) t := fun t ht =>
    imCLM.hasFDerivAt.comp_hasDerivWithinAt t (hζs.differentiableOn (by simp) t ht).hasDerivWithinAt
  have hd0 : 0 < (derivWithin ζ (Icc 0 1) 0).im := lt_of_le_of_ne
    (nonneg_of_hasDerivWithinAt_start (hder 0 (left_mem_Icc.2 zero_le_one)) fun t ht => by
      rw [show (ζ 0).im = 0 from he0 false]; exact himζ t ht) (hne' false).symm
  have hd1 : (derivWithin ζ (Icc 0 1) 1).im < 0 := lt_of_le_of_ne
    (nonpos_of_hasDerivWithinAt_end (hder 1 (right_mem_Icc.2 zero_le_one)) fun t ht => by
      rw [show (ζ 1).im = 0 from he0 true]; exact himζ t ht) (hne' true)
  obtain ⟨L, hL, hLe, hL0, hLr, hLl⟩ := exists_log_velocity_of_arc_above hζs hinj hne himζ
    (he0 false) (he0 true) hd0 hd1
  have hre : (ζ 0).re ≠ (ζ 1).re := fun e => zero_ne_one (hinj (left_mem_Icc.2 zero_le_one)
    (right_mem_Icc.2 zero_le_one)
    (Complex.ext e ((he0 false).trans (he0 true).symm : (ζ 0).im = (ζ 1).im)))
  -- the heights fall from the higher end
  set hz : ℝ → ℝ := fun t => descent (5 / 8) (3 / 8) (τ t)
  let H : α.toTangle.Heights :=
    { loopHeight := fun _ _ => 1 / 2
      loopLength := fun _ _ => 1
      arcHeight := fun _ => hz
      arcLength := fun _ _ => 5 / 8 - 3 / 8
      contDiff_loopHeight := fun _ => contDiff_const
      contDiff_loopLength := fun _ => contDiff_const
      contDiffOn_arcHeight := fun _ =>
        (contDiff_const.sub (contDiff_const.mul hτs)).contDiffOn
      contDiffOn_arcLength := fun _ => contDiffOn_const
      periodic_loopHeight := fun _ _ => rfl
      periodic_loopLength := fun _ _ => rfl
      loopHeight_mem := fun _ _ => by norm_num
      arcHeight_mem := fun _ t ht => by
        have := hτm ht
        simp only [hz, descent]
        constructor <;> linarith [this.1, this.2]
      loopLength_pos := fun _ _ => one_pos
      arcLength_pos := fun _ _ _ => by norm_num
      mul_pos := by
        rintro (⟨k, u⟩ | ⟨k, u⟩) (⟨l, v⟩ | ⟨l, v⟩) hne h
        iterate 3 exact absurd (Fin.isLt ‹Fin α.numLoops›) (by simp [hα.numLoops_eq])
        obtain rfl := hα.arc_eq i k
        obtain rfl := hα.arc_eq i l
        simp only [Tangle.pointAt, Sum.elim_inr] at hne h ⊢
        have huv : u ≠ v := fun e => hne (e ▸ rfl)
        rcases h with h | h
        · exact absurd (Subtype.ext (hα.injOn i u.2 v.2 h)) huv
        have hB := connectedComponentIn_subset _ _ h
        have hA : (α.arc i u.1).proj.1 ∈ (𝓡∂ 2).boundary F :=
          connectedComponentIn_nonempty_iff.1 ⟨_, h⟩
        have hend : ∀ w : Icc (0 : ℝ) 1, (α.arc i w.1).proj.1 ∈ (𝓡∂ 2).boundary F →
            ∃ d, w.1 = endTime d := fun w hw => by
          rcases w.2.1.eq_or_lt with e | e
          · exact ⟨false, e.symm⟩
          rcases w.2.2.eq_or_lt with e' | e'
          · exact ⟨true, e'⟩
          · exact absurd (α.isTangleBand.arc_interior i w.1 ⟨e, e'⟩)
              ((𝓡∂ 2).disjoint_interior_boundary.notMem_of_mem_right hw)
        obtain ⟨d, hd'⟩ := hend u hA
        obtain ⟨d', hd''⟩ := hend v hB
        have hdd : d ≠ d' := fun e => huv (Subtype.ext (hd'.trans (e ▸ hd''.symm)))
        have hh : 0 < (α.arc i (endTime b)).height - (α.arc i (endTime !b)).height :=
          sub_pos.2 hpq
        simp only [hd', hd'', hz, hτend]
        cases b <;> cases d <;> cases d' <;> simp [descent, endTime] at * <;> nlinarith }
  have hzero : ∀ t, (edgeFramed (ζ t) (descent (5 / 8) (3 / 8) t) 0 (5 / 8 - 3 / 8)).vector =
      ((0 : EuclideanSpace ℝ (Fin 2)), (5 / 8 - 3 / 8 : ℝ)) := fun t => by
    simp [edgeFramed, FramedPoint.vector]
  have hzd : ∀ t ∈ Icc (0 : ℝ) 1,
      derivWithin (descent (5 / 8) (3 / 8)) (Icc 0 1) t = -(5 / 8 - 3 / 8) := fun t ht => by
    refine HasDerivWithinAt.derivWithin ?_ (hU t ht)
    show HasDerivWithinAt (fun x => (5 / 8 : ℝ) - (5 / 8 - 3 / 8) * x) _ _ _
    simpa using ((hasDerivWithinAt_id t (Icc (0 : ℝ) 1)).const_mul
      (5 / 8 - 3 / 8 : ℝ)).const_sub (5 / 8)
  have hband : IsTangleBand (fun i : Fin 0 => i.elim0) fun _ : Fin 1 => fun t =>
      edgeFramed (ζ t) (descent (5 / 8) (3 / 8) t) 0 (5 / 8 - 3 / 8) := by
    refine isTangleBand_edgeFramed hζs (by unfold descent; fun_prop) contDiffOn_const
      contDiffOn_const he0 hp (fun t ht => ?_) hne' (fun _ => ⟨rfl, by norm_num⟩) (fun t ht => ?_)
      fun s _ t _ e => by norm_num [descent] at e; linarith
    · unfold descent
      constructor <;> linarith [ht.1, ht.2]
    · rw [smul_zero, sub_zero]
      exact smul_ne_zero (by norm_num) (hne t ht)
  refine ⟨ζ, L, hband, hζs, hL, hinj, he0, hp, hLe, hL0, hLr, hLl, hre, ?_, ?_,
    fun t ht => (congrArg f (hpt _)).trans (hfQ _ (hτm ht)), ?_⟩
  · show f (edgeCoordsPoint (ζ₀ (τ (endTime false)))) = _
    rw [hτend, Bool.xor_false, hpt, hfQ _ (endTime_mem b)]
    rfl
  · show f (edgeCoordsPoint (ζ₀ (τ (endTime true)))) = _
    rw [hτend, Bool.xor_true, hpt, hfQ _ (endTime_mem _)]
    rfl
  set h0 := isFreeColumn_empty F hf
  refine .trans _ _ _ (Tangle.Heights.isIsotopic α H hα.isVertical) ?_
  have hins : ∀ t ∈ Icc (0 : ℝ) 1, insertPoint f (1 / 2) (1 / 2)
      (edgeFramed (ζ t) (descent (5 / 8) (3 / 8) t) 0 (5 / 8 - 3 / 8)) = H.arcStage 1 i (τ t) := by
    intro t ht
    refine framedPoint_ext ?_ ?_
    · rw [IsFreeColumn.proj_insertPoint]
      refine Prod.ext ?_ ?_
      · show f (edgeCoordsPoint (ζ₀ (τ t))) = _
        rw [hpt, hfQ _ (hτm ht)]
        simp [Tangle.Heights.arcStage, vertPoint]
        rfl
      · simp [insertMap, Tangle.Heights.arcStage, vertPoint, edgeFramed, H, hz, hττ]
    · rw [h0.vector_insertPoint, hzero]
      simp [Tangle.Heights.arcStage, vertPoint, FramedPoint.vector, H]
      exact Prod.ext (map_zero _) rfl
  have hτimg : τ '' Icc 0 1 = Icc 0 1 :=
    Subset.antisymm hτm.image_subset fun t ht => ⟨τ t, hτm ht, hττ t⟩
  have hup : (edgeArc _ hband (α.state (i, b)) (α.state (i, !b))).toTangle.IsUprightArc :=
    ⟨rfl, rfl, fun _ t _ => ⟨5 / 8 - 3 / 8, by norm_num, hzero t⟩, fun _ s hs t ht e =>
      hinj hs ht <| edgeCoords_injective <| by
        simpa [edgeFramed, val_edgeCoordsPoint (himζ _ hs), val_edgeCoordsPoint (himζ _ ht)] using
          congrArg Subtype.val e⟩
  have hH : (H.tangle hα.isVertical).IsUprightArc :=
    ⟨hα.numLoops_eq, hα.numArcs_eq, (H.isVertical_tangle _).arc,
      fun k s hs t ht e => hα.injOn k hs ht
      (by simpa [Tangle.Heights.tangle, Tangle.Heights.arcStage, vertPoint] using e)⟩
  refine StatedTangle.isIsotopic_of_statedEnds_eq ?_ ?_
  · rw [h0.support_insert, hup.support_eq 0, image_image, hH.support_eq i]
    simp only [StatedTangle.empty, Tangle.empty, Tangle.support]
    rw [iUnion_of_empty, iUnion_of_empty, empty_union, empty_union]
    show H.arcStage 1 i '' Icc 0 1 = _
    rw [← hτimg, image_image, hτimg]
    exact image_congr fun t ht => (hins t ht).symm
  · rw [h0.statedEnds_insert, StatedTangle.statedEnds_empty, empty_union]
    simp only [StatedTangle.statedEnds, ← range_comp]
    ext e
    simp only [mem_range, comp_apply]
    have key : ∀ d, ((H.arcStage 1 i (endTime (xor b d))).proj, α.state (i, xor b d)) =
        (insertMap f (1 / 2) (1 / 2)
          (edgeFramed (ζ (endTime d)) (descent (5 / 8) (3 / 8) (endTime d)) 0 (5 / 8 - 3 / 8)).proj,
            cond d (α.state (i, !b)) (α.state (i, b))) := fun d => by
      refine Prod.ext ?_ (by cases b <;> cases d <;> rfl)
      rw [← hτend, ← hins _ (endTime_mem d)]
      rfl
    constructor
    · rintro ⟨⟨k, d⟩, rfl⟩
      obtain rfl := hα.arc_eq i k
      refine ⟨((0 : Fin 1), xor b d), ?_⟩
      rw [show d = xor b (xor b d) by cases b <;> cases d <;> rfl]
      refine Eq.trans ?_ (key (xor b d)).symm
      cases b <;> cases d <;> rfl
    · rintro ⟨⟨k, d⟩, rfl⟩
      exact ⟨(i, xor b d), key d⟩

/-- Two upright arcs over one chart with the same signs at the higher and at the lower ends are
isotopic when their higher ends lie on the same side of the lower ones along the edge. -/
theorem StatedTangle.isIsotopic_of_isUprightArc (hf : IsPositiveHalfPlaneChart o f)
    {α β : StatedTangle F} (hα : α.toTangle.IsUprightArc) (hβ : β.toTangle.IsUprightArc)
    (hrα : ∀ i, ∀ t ∈ Icc (0 : ℝ) 1, (α.arc i t).proj.1 ∈ range f)
    (hrβ : ∀ i, ∀ t ∈ Icc (0 : ℝ) 1, (β.arc i t).proj.1 ∈ range f) {p q : α.End} {p' q' : β.End}
    (hpq : (α.endPoint q).height < (α.endPoint p).height)
    (hpq' : (β.endPoint q').height < (β.endPoint p').height)
    {a b a' b' : EuclideanHalfSpace 2} (ha : f a = (α.endPoint p).proj.1)
    (hb : f b = (α.endPoint q).proj.1) (ha' : f a' = (β.endPoint p').proj.1)
    (hb' : f b' = (β.endPoint q').proj.1) (hside : a.1 1 < b.1 1 ↔ a'.1 1 < b'.1 1)
    (hp : α.state p = β.state p') (hq : α.state q = β.state q') : α.IsIsotopic β := by
  obtain ⟨ζ₀, L₀, h₀, s₀, l₀, -, e₀, p₀, x₀, a₀, r₀, r₀', n₀, f₀, g₀, -, i₀⟩ :=
    exists_descendingArc hf hα hrα hpq
  obtain ⟨ζ₁, L₁, h₁, s₁, l₁, -, e₁, p₁, x₁, a₁, r₁, r₁', n₁, f₁, g₁, -, i₁⟩ :=
    exists_descendingArc hf hβ hrβ hpq'
  have pos : ∀ {ζ : ℝ → ℂ}, (∀ d, (ζ (endTime d)).im = 0) → ∀ {y : EuclideanHalfSpace 2} (d : Bool),
      f (edgeCoordsPoint (ζ (endTime d))) = f y → (ζ (endTime d)).re = y.1 1 :=
    fun {ζ} he y d e => by
    have := congrArg (fun v : EuclideanHalfSpace 2 => v.1 1) (hf.1.injective e)
    simpa [val_edgeCoordsPoint (he d).ge, edgeCoords_apply] using this
  have w₀ : (ζ₀ 0).re = a.1 1 := pos e₀ false (f₀.trans ha.symm)
  have z₀ : (ζ₀ 1).re = b.1 1 := pos e₀ true (g₀.trans hb.symm)
  have w₁ : (ζ₁ 0).re = a'.1 1 := pos e₁ false (f₁.trans ha'.symm)
  have z₁ : (ζ₁ 1).re = b'.1 1 := pos e₁ true (g₁.trans hb'.symm)
  rw [← w₀, ← z₀, ← w₁, ← z₁] at hside
  obtain ⟨c, b₀, b₁, hc⟩ : ∃ c, (L₀ 1).im ∈ Ioo c (c + π) ∧ (L₁ 1).im ∈ Ioo c (c + π) ∧
      ∀ x ∈ Ioo c (c + π), Real.sin x < 0 := by
    rcases n₀.lt_or_gt with h | h
    · exact ⟨-π, by simpa using r₀ h, by simpa using r₁ (hside.1 h),
        fun x hx => Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [hx.2]) hx.1⟩
    · have h' : (ζ₁ 1).re < (ζ₁ 0).re :=
        lt_of_le_of_ne (not_lt.1 fun g => absurd (hside.2 g) h.not_gt) n₁.symm
      refine ⟨π, by simpa [two_mul] using r₀' h, by simpa [two_mul] using r₁' h', fun x hx => ?_⟩
      rw [show x = x - π + π by ring, Real.sin_add_pi]
      exact neg_neg_of_pos (Real.sin_pos_of_pos_of_lt_pi (by linarith [hx.1]) (by linarith [hx.2]))
  refine .trans _ _ _ i₀ (.trans _ _ _ ?_ (.symm _ _ i₁))
  rw [← hp, ← hq]
  exact (isFreeColumn_empty F hf).insert_isIsotopic (isIsotopic_descendingArcs (by norm_num)
    (by norm_num) (by norm_num) s₀ s₁ e₀ e₁ p₀ p₁ l₀ l₁ x₀ x₁ a₀ a₁ b₀ b₁ hc h₀ h₁ _ _)

end Canon.Skein

end
