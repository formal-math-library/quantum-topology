import Canon.Other.Proofs.Lemmas.Skein.ClassicalBasis.Spanning
import Canon.Other.Proofs.Lemmas.Skein.LaminationNumbering
import Canon.Other.Proofs.Lemmas.Skein.Positivity.DiscChords
import Canon.Other.Proofs.Lemmas.Topology.Plane.JordanSchoenflies
import Mathlib.Topology.MetricSpace.ProperSpace.Lemmas

/-!
# Removing the loops of a diagram inside a disc

Without crossings in a disc of a window the loops inside it bound Jordan discs, and an innermost
one bounds a disc without other points of the diagram, so it is a factor `-2`. Removing all of
them leaves the runs across the disc as they are.

## Main statements

* `Canon.MarkedSurface.CurveDiagram.exists_innermost_loop`;
* `Canon.MarkedSurface.CurveDiagram.exists_loopless`.
-/

noncomputable section

open Set Metric Filter Function
open scoped Manifold ContDiff Topology

namespace Canon.MarkedSurface.CurveDiagram

variable {S : MarkedSurface} {φ : EuclideanSpace ℝ (Fin 2) → S.carrier} {r : ℝ}
  {D : CurveDiagram S} {i : Fin D.numCurves}

/-- A curve that lies in two disjoint open sets and has a point in the first lies in it. -/
lemma component_subset_of_mem {j : Fin D.numCurves} {W O : Set S.carrier} (hW : IsOpen W)
    (hO : IsOpen O) (hd : Disjoint W O)
    (hsub : D.curve j '' paramDomain (D.isArc j) ⊆ W ∪ O) {t : ℝ}
    (ht : t ∈ paramDomain (D.isArc j)) (htW : D.curve j t ∈ W) :
    D.curve j '' paramDomain (D.isArc j) ⊆ W :=
  ((convex_paramDomain _).isPreconnected.image _
    (D.continuousOn_curve j)).subset_left_of_subset_union hW hO hd hsub
    ⟨_, mem_image_of_mem _ ht, htW⟩

/-- A loop without crossings inside the disc bounds a Jordan disc there. -/
theorem exists_loop_jordanDisc (hφ : IsPlanarWindow S φ) (hr : 0 < r)
    (hc : Disjoint (φ '' ball 0 r) D.crossingPoints) (hA : D.isArc i = false)
    (hU : ∀ u, D.curve i u ∈ φ '' ball 0 r) :
    ∃ F : ℂ → ℂ, ContinuousOn F (closedBall 0 1) ∧ InjOn F (closedBall 0 1) ∧
      F '' sphere 0 1 = discCoord φ r '' range (D.curve i) ∧ IsOpen (F '' ball 0 1) ∧
      IsPreconnected (F '' ball 0 1)ᶜ ∧ Bornology.IsBounded (F '' ball 0 1) ∧
      frontier (F '' ball 0 1) = discCoord φ r '' range (D.curve i) ∧
      ∃ ρ < (1 : ℝ), F '' closedBall 0 1 ⊆ closedBall 0 ρ := by
  have : Fact ((0 : ℝ) < 1) := ⟨one_pos⟩
  set c : ℝ → ℂ := fun t => discCoord φ r (D.curve i t)
  have hin : ∀ t, t ∈ innerDomain (D.isArc i) := fun t => by rw [hA]; trivial
  have hrange : ∀ t, D.curve i t ∈ range φ := fun t => image_subset_range _ _ (hU t)
  have hper : Periodic c 1 := fun t => by simp [c, D.isTransverse.periodic hA t]
  have hcc : Continuous c := continuous_iff_continuousAt.2 fun t =>
    (((continuous_const_smul r⁻¹).comp
      Complex.orthonormalBasisOneI.repr.symm.continuous).continuousAt).comp
      (contDiffAt_coord hφ (hin t) (hrange t)).continuousAt
  let e := (AddCircle.homeomorphCircle (T := (1 : ℝ)) one_ne_zero).symm
  let γ : Circle → ℂ := fun z => hper.lift (e z)
  have hγ : Continuous γ :=
    (show Continuous hper.lift from (QuotientAddGroup.isQuotientMap_mk _).continuous_iff.2
      hcc).comp e.continuous
  have hinj : Injective γ := fun z w h => by
    refine e.injective ?_
    obtain ⟨s, hs⟩ := QuotientAddGroup.mk_surjective (e z)
    obtain ⟨t, ht⟩ := QuotientAddGroup.mk_surjective (e w)
    simp only [γ, ← hs, ← ht, Periodic.lift_coe, c] at h ⊢
    have hd := Complex.orthonormalBasisOneI.repr.symm.injective
      (smul_right_injective ℂ (inv_ne_zero hr.ne') h)
    obtain ⟨-, k, -, hk⟩ := place_unique (hin s) (hin t) (disjoint_left.1 hc (hU s))
      (by rw [← invFun_eq (hrange s), ← invFun_eq (hrange t), hd])
    rw [hk, AddCircle.coe_add]
    simp
  have hrγ : range γ = discCoord φ r '' range (D.curve i) := by
    rw [← range_comp]
    refine Subset.antisymm (range_subset_iff.2 fun z => ?_) (range_subset_iff.2 fun t => ?_)
    · obtain ⟨t, ht⟩ := QuotientAddGroup.mk_surjective (e z)
      exact ⟨t, by simp [γ, ← ht, Periodic.lift_coe, c]⟩
    · exact ⟨e.symm (t : AddCircle (1 : ℝ)), by simp [γ, c, Periodic.lift_coe]⟩
  obtain ⟨F, hFc, hFi, hFS, hFo, hFb, hFcc, hFf⟩ := exists_jordan_disc hγ hinj
  obtain ⟨ρ, hρ, hsub⟩ := exists_lt_subset_ball (isCompact_range hγ).isClosed
    (show range γ ⊆ ball 0 1 from range_subset_iff.2 fun z => by
      obtain ⟨t, ht⟩ := QuotientAddGroup.mk_surjective (e z)
      obtain ⟨y, hy, hye⟩ := hU t
      simp only [γ, ← ht, Periodic.lift_coe, c, mem_ball_zero_iff]
      rw [norm_discCoord hr.le, ← hye, leftInverse_invFun hφ.2.1 y, div_lt_one hr]
      exact mem_ball_zero_iff.1 hy)
  refine ⟨F, hFc, hFi, hFS.trans hrγ, hFo, hFcc, hFb, hFf.trans hrγ, ρ, hρ, ?_⟩
  rintro _ ⟨z, hz, rfl⟩
  rcases (mem_closedBall_zero_iff.1 hz).lt_or_eq with h | h
  · exact closure_subset_of_frontier_subset isBounded_closedBall
      (isPreconnected_compl_closedBall 0 ρ) hFo hFb
      (hFf ▸ hsub.trans ball_subset_closedBall)
      (subset_closure ⟨z, mem_ball_zero_iff.2 h, rfl⟩)
  · exact ball_subset_closedBall (hsub (hFS ▸ mem_image_of_mem F (mem_sphere_zero_iff_norm.2 h)))

variable (D) in
/-- Among the loops inside a disc without crossings one bounds a disc without other points of the
diagram. -/
theorem exists_innermost_loop (hφ : IsPlanarWindow S φ) (hr : 0 < r)
    (hc : Disjoint (φ '' ball 0 r) D.crossingPoints) (hl : D.loopsIn (φ '' ball 0 r) ≠ 0) :
    ∃ i, D.isArc i = false ∧ (∀ u, D.curve i u ∈ φ '' ball 0 r) ∧
      ∃ f : closedBall (0 : ℂ) 1 → S.carrier, Topology.IsEmbedding f ∧
        f '' {z | ‖(z : ℂ)‖ = 1} = range (D.curve i) ∧
        Disjoint (f '' {z | ‖(z : ℂ)‖ < 1}) D.image ∧
        ∃ ρ < r, range f ⊆ φ '' closedBall 0 ρ := by
  set L := {i | D.isArc i = false ∧ ∀ u, D.curve i u ∈ φ '' ball 0 r}
  choose F hFc hFi hFS hFo hFcc hFb hFf ρ hρ hFρ using
    fun i : L => exists_loop_jordanDisc hφ hr hc i.2.1 i.2.2
  have : Nonempty L := (nonempty_of_ncard_ne_zero hl).to_subtype
  obtain ⟨i, hi⟩ := finite_univ.exists_minimalFor (fun i : L => F i '' ball 0 1) univ univ_nonempty
  set J := F i '' ball 0 1
  set g : ℂ → S.carrier := fun w =>
    φ (Complex.orthonormalBasisOneI.repr (r • w))
  have hdg : ∀ w, discCoord φ r (g w) = w := fun w => by
    rw [discCoord, leftInverse_invFun hφ.2.1, LinearIsometryEquiv.symm_apply_apply,
      inv_smul_smul₀ hr.ne']
  have hgd : ∀ x ∈ range φ, g (discCoord φ r x) = x := fun x hx => by
    show φ _ = x
    rw [discCoord, smul_inv_smul₀ hr.ne', LinearIsometryEquiv.apply_symm_apply, invFun_eq hx]
  have hgc : Continuous g := hφ.1.continuous.comp
    (Complex.orthonormalBasisOneI.repr.continuous.comp (continuous_const_smul r))
  have hgi : Injective g := LeftInverse.injective hdg
  have hgo : IsOpenMap g := hφ.isOpenMap.comp
    (Complex.orthonormalBasisOneI.repr.toHomeomorph.isOpenMap.comp (isOpenMap_smul₀ hr.ne'))
  have hcoord : ∀ j : L, range (D.curve j) = g '' frontier (F j '' ball 0 1) := fun j => by
    rw [hFf, image_image]
    refine ((image_congr fun x hx => hgd x ?_).trans (image_id' _)).symm
    obtain ⟨u, rfl⟩ := hx
    exact image_subset_range _ _ (j.2.2 u)
  have hball : g '' closedBall 0 (ρ i) ⊆ φ '' closedBall 0 (r * ρ i) := by
    rintro _ ⟨w, hw, rfl⟩
    refine mem_image_of_mem φ (mem_closedBall_zero_iff.2 ?_)
    rw [LinearIsometryEquiv.norm_map, norm_smul, Real.norm_of_nonneg hr.le]
    exact mul_le_mul_of_nonneg_left (mem_closedBall_zero_iff.1 hw) hr.le
  let f : closedBall (0 : ℂ) 1 → S.carrier := fun z => g (F i z)
  have hfc : Continuous f := hgc.comp (continuousOn_iff_continuous_domRestrict.1 (hFc i))
  have hfi : Injective f := fun a b h => Subtype.ext (hFi i a.2 b.2 (hgi h))
  have : CompactSpace (closedBall (0 : ℂ) 1) :=
    isCompact_iff_compactSpace.1 (isCompact_closedBall 0 1)
  refine ⟨i, i.2.1, i.2.2, f, (hfc.isClosedEmbedding hfi).isEmbedding, ?_, disjoint_left.2 ?_,
    r * ρ i, mul_lt_of_lt_one_right hr (hρ i), range_subset_iff.2 fun z =>
      hball (mem_image_of_mem g (hFρ i (mem_image_of_mem _ z.2)))⟩
  · rw [hcoord i, hFf i, ← hFS i, image_image]
    ext x
    exact ⟨fun ⟨z, hz, e⟩ => ⟨z, mem_sphere_zero_iff_norm.2 hz, e⟩,
      fun ⟨z, hz, e⟩ => ⟨⟨z, sphere_subset_closedBall hz⟩, mem_sphere_zero_iff_norm.1 hz, e⟩⟩
  rintro _ ⟨z, hz, rfl⟩ hxD
  have hzJ : F i z ∈ J := mem_image_of_mem _ (mem_ball_zero_iff.2 hz)
  obtain ⟨j, t, ht, hjt⟩ := mem_iUnion.1 hxD
  -- a curve through a point of the disc stays in it
  have hJU : g '' J ⊆ φ '' ball 0 r := by
    refine (image_mono ((image_mono ball_subset_closedBall).trans (hFρ i))).trans (hball.trans ?_)
    exact image_mono (closedBall_subset_ball (mul_lt_of_lt_one_right hr (hρ i)))
  have hclo : IsClosed (g '' closure J) :=
    ((hFb i).isCompact_closure.image hgc).isClosed
  have hfront : g '' closure J = g '' J ∪ range (D.curve i) := by
    rw [hcoord i, ← image_union, closure_eq_self_union_frontier]
  have hnot : ∀ u ∈ paramDomain (D.isArc j), D.curve j u ∉ range (D.curve i) ∨ j = i := by
    intro u hu
    refine or_iff_not_imp_left.2 fun h => ?_
    obtain ⟨v, hv⟩ := not_not.1 h
    exact ((place_unique (by rw [i.2.1]; trivial) (mem_innerDomain_of_mem_range hφ hu
      (hv ▸ image_subset_range _ _ (i.2.2 v))) (disjoint_left.1 hc (i.2.2 v)) hv).1).symm
  have hdisjJ : Disjoint (g '' J) (range (D.curve i)) := by
    rw [hcoord i]
    exact disjoint_image_of_injective hgi (disjoint_frontier_iff_isOpen.2 (hFo i)).symm
  have hji : j ≠ i := fun e => by
    subst e
    exact hdisjJ.le_bot ⟨mem_image_of_mem g hzJ, t, hjt⟩
  have hsub : D.curve j '' paramDomain (D.isArc j) ⊆ g '' J := by
    refine component_subset_of_mem (hgo _ (hFo i)) hclo.isOpen_compl
      (disjoint_compl_right.mono_left (image_mono subset_closure)) ?_ ht
      (hjt ▸ mem_image_of_mem g hzJ)
    rintro _ ⟨u, hu, rfl⟩
    by_cases h : D.curve j u ∈ g '' closure J
    · rw [hfront] at h
      exact .inl (h.resolve_right ((hnot u hu).resolve_right hji))
    · exact .inr h
  have hA : D.isArc j = false := Bool.eq_false_iff.2 fun hA => by
    obtain ⟨y, -, hy⟩ := hJU (hsub (mem_image_of_mem _
      (show endParam false ∈ paramDomain (D.isArc j) by rw [hA]; exact endParam_mem_paramDomain _)))
    exact (hφ.2.2 y).2.1 (hy ▸ D.isTransverse.end_mem_marked hA false)
  have hjL : j ∈ L := ⟨hA, fun u => hJU (hsub (mem_image_of_mem _ (by rw [hA]; trivial)))⟩
  -- so its disc is a smaller one
  have hcJ : frontier (F ⟨j, hjL⟩ '' ball 0 1) ⊆ J := fun w hw => by
    obtain ⟨w', hw', e⟩ : g w ∈ g '' J := by
      obtain ⟨u, hu⟩ := (hcoord ⟨j, hjL⟩).symm.subset (mem_image_of_mem g hw)
      exact hu ▸ hsub (mem_image_of_mem _ (by rw [hA]; trivial))
    exact hgi e ▸ hw'
  have hle := closure_subset_of_frontier_subset (hFb i) (hFcc i) (hFo _) (hFb ⟨j, hjL⟩) hcJ
  have hge := hi.2 (mem_univ (⟨j, hjL⟩ : L)) (subset_closure.trans hle)
  obtain ⟨w, hw⟩ : (frontier (F ⟨j, hjL⟩ '' ball 0 1)).Nonempty := by
    rw [hFf]
    exact (range_nonempty _).image _
  exact (disjoint_frontier_iff_isOpen.2 (hFo _)).le_bot ⟨hw, hge (hcJ hw)⟩

/-- **Without crossings in the disc the loops inside it are factors `-2`.** -/
theorem exists_loopless (hφ : IsPlanarWindow S φ) (hr : 0 < r) (hD : D.IsRimTransverse φ r)
    (hc : Disjoint (φ '' ball 0 r) D.crossingPoints) :
    ∃ (D₀ : CurveDiagram S) (ρ : ℝ), ρ < r ∧ D₀.IsRimTransverse φ r ∧
      D₀.image \ φ '' closedBall 0 ρ = D.image \ φ '' closedBall 0 ρ ∧
      Disjoint (φ '' ball 0 r) D₀.crossingPoints ∧ D₀.loopsIn (φ '' ball 0 r) = 0 ∧
      (∀ p ∈ φ '' sphere 0 r, ∀ q, D.Runs (φ '' ball 0 r) (φ '' ball 0 r) (φ '' ball 0 r) p q →
        D₀.Runs (φ '' ball 0 r) (φ '' ball 0 r) (φ '' ball 0 r) p q) ∧
      ClassicalSkeinAlgebra.mk D =
        (-2 : ℤ) ^ D.loopsIn (φ '' ball 0 r) • ClassicalSkeinAlgebra.mk D₀ := by
  induction hn : D.loopsIn (φ '' ball 0 r) generalizing D with
  | zero => exact ⟨D, 0, hr, hD, rfl, hc, hn, fun _ _ _ h => h, by simp⟩
  | succ n ih =>
    obtain ⟨i, hA, hU, f, hf, hfi, hfd, ρ, hρ, hfρ⟩ :=
      exists_innermost_loop D hφ hr hc (by omega)
    classical
    set e := ⇑((Finset.univ.erase i).orderEmbOfFin rfl) with he
    have he' : Injective e := RelEmbedding.injective _
    have hrange : range e = {i}ᶜ := by
      rw [he, Finset.range_orderEmbOfFin]; ext; simp
    set D' := D.select e he'
    have hcomp : D.component i = range (D.curve i) := by
      rw [component, hA]
      exact image_univ
    have himg : D'.image = D.image \ range (D.curve i) := by
      ext x
      refine ⟨fun hx => ?_, fun ⟨hx, hxi⟩ => ?_⟩
      · obtain ⟨m, t, ht, rfl⟩ := mem_iUnion.1 hx
        refine ⟨apply_mem_image (e m) ht, fun ⟨v, hv⟩ => ?_⟩
        exact (hrange.subset ⟨m, rfl⟩ : e m ∈ ({i}ᶜ : Set _))
          ((place_unique (D := D) (i := i) (j := e m) (by rw [hA]; trivial)
            (mem_innerDomain_of_mem_range (D := D) (i := e m) hφ ht
            (hv ▸ image_subset_range _ _ (hU v))) (disjoint_left.1 hc (hU v)) hv).1).symm
      · obtain ⟨j, hj⟩ := mem_iUnion.1 hx
        obtain ⟨m, rfl⟩ := hrange.symm.subset (show j ∈ ({i}ᶜ : Set _) from fun e => hxi (by
          rw [mem_singleton_iff.1 e, hcomp] at hj; exact hj))
        exact mem_iUnion.2 ⟨m, hj⟩
    have hsub : D'.crossingPoints ⊆ D.crossingPoints :=
      fun x ⟨a, b, s, hs, t, ht, h1, h2, h3⟩ =>
        ⟨e a, e b, s, hs, t, ht, h1, h2, fun h => h3 ⟨he' h.1, h.2⟩⟩
    have hcard : D'.loopsIn (φ '' ball 0 r) = n := by
      have hL : e '' {m | D.isArc (e m) = false ∧ ∀ u, D.curve (e m) u ∈ φ '' ball 0 r} =
          {j | D.isArc j = false ∧ ∀ u, D.curve j u ∈ φ '' ball 0 r} \ {i} := by
        ext j
        refine ⟨fun ⟨m, hm, e'⟩ => e' ▸ ⟨hm, hrange.subset ⟨m, rfl⟩⟩, fun ⟨hj, hji⟩ => ?_⟩
        obtain ⟨m, rfl⟩ := hrange.symm.subset hji
        exact ⟨m, hj, rfl⟩
      show {m | D.isArc (e m) = false ∧ ∀ u, D.curve (e m) u ∈ φ '' ball 0 r}.ncard = n
      rw [← ncard_image_of_injective _ he', hL, ncard_sdiff_singleton_of_mem
        (show i ∈ {j | D.isArc j = false ∧ ∀ u, D.curve j u ∈ φ '' ball 0 r} from ⟨hA, hU⟩)]
      rw [loopsIn] at hn
      omega
    obtain ⟨D₀, ρ', hρ', hT, hoff, hc₀, hl₀, hruns, hmk⟩ := ih (D := D')
      ⟨fun z hz h => hD.1 z hz (hsub h), fun m => hD.2 (e m)⟩ (hc.mono_right hsub) hcard
    refine ⟨D₀, max ρ' ρ, max_lt hρ' hρ, hT, ?_, hc₀, hl₀, fun p hp q h => hruns p hp q ?_, ?_⟩
    · have h1 : ∀ x ∉ φ '' closedBall 0 (max ρ' ρ), x ∉ φ '' closedBall 0 ρ' ∧
          x ∉ φ '' closedBall 0 ρ := fun x hx =>
        ⟨fun h => hx (image_mono (closedBall_subset_closedBall (le_max_left _ _)) h),
          fun h => hx (image_mono (closedBall_subset_closedBall (le_max_right _ _)) h)⟩
      ext x
      refine ⟨fun ⟨hx, hn'⟩ => ⟨(himg.subset (hoff.subset ⟨hx, (h1 x hn').1⟩).1).1, hn'⟩,
        fun ⟨hx, hn'⟩ => ⟨(hoff.symm.subset ⟨himg.symm.subset ⟨hx, fun hxi => (h1 x hn').2
          (hfρ (image_subset_range _ _ (hfi.symm.subset hxi)))⟩, (h1 x hn').1⟩).1, hn'⟩⟩
    · obtain ⟨j, s, t, hsp, hs, ht⟩ := h
      obtain ⟨m, rfl⟩ := hrange.symm.subset (show j ∈ ({i}ᶜ : Set _) from fun e' => by
        rw [mem_singleton_iff.1 e'] at hs
        exact (disjoint_image_ball_sphere hφ).le_bot ⟨hs ▸ hU s, hp⟩)
      exact ⟨m, s, t, hsp, hs, ht⟩
    · have hrem : IsLoopRemoval 0 D D' := by
        refine ⟨f, hf, ?_, ?_, hfd, ?_, himg.trans (by rw [hfi])⟩
        · rw [hfi, ← hcomp]
          exact subset_iUnion D.component i
        · rintro x hx
          obtain ⟨v, rfl⟩ := hfi.subset hx
          obtain ⟨y, -, hy⟩ := hU v
          exact hy ▸ hφ.mem_freePoints y
        · rw [Set.ncard_eq_zero]
          refine eq_empty_iff_forall_notMem.2 fun x ⟨hx, hm⟩ => ?_
          obtain ⟨y, -, hy⟩ := hfρ (image_subset_range _ _ hx)
          exact (hφ.2.2 y).2.1 (hy ▸ hm)
      rw [ClassicalSkeinAlgebra.mk_eq_of_isLoopRemoval_zero hrem, hmk, zsmul_eq_mul, zsmul_eq_mul]
      push_cast
      ring

end Canon.MarkedSurface.CurveDiagram

end
