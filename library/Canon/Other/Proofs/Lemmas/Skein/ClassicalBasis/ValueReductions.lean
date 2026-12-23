import Canon.Other.Proofs.Lemmas.Skein.ClassicalBasis.CrossinglessInvariance
import Canon.Other.Proofs.Lemmas.Skein.ClassicalBasis.DiscUnique
import Canon.Other.Proofs.Lemmas.Skein.ClassicalBasis.ValueLemmas
import Mathlib.Analysis.Normed.Module.Connected

/-!
# The state sum obeys the reductions of loops and monogons

A crossing of a diagram lies off a closed disc that is bounded by a separate loop, or by a monogon,
so it can be resolved away from the disc, and the reductions follow from those of diagrams without
crossings: a loop around an empty disc is the factor `-2`, a loop around one puncture the factor
`2` when no component is a once punctured sphere, and a monogon gives zero.
-/

noncomputable section

open Set Filter Metric
open scoped Manifold ContDiff Topology

namespace Canon.MarkedSurface

variable {S : MarkedSurface}

namespace CurveDiagram

variable {D D' : CurveDiagram S}

/-- The circle in the closed disc is preconnected. -/
lemma isPreconnected_setOf_norm_eq_one :
    IsPreconnected {z : closedBall (0 : ℂ) 1 | ‖(z : ℂ)‖ = 1} := by
  refine (Topology.IsInducing.subtypeVal.isPreconnected_image).1 ?_
  convert isPreconnected_sphere (E := ℂ) (by simp [Complex.rank_real_complex]) 0 1 using 1
  ext w
  exact ⟨fun ⟨w', hw', e⟩ => by simpa [← e] using hw',
    fun hw => ⟨⟨w, sphere_subset_closedBall hw⟩, by simpa using hw, rfl⟩⟩

/-- The trivial loop `i` contributes its factor. -/
lemma crossinglessValue_eq_smul_select {i : Fin D.numCurves} (hi : D.IsTrivialLoop i) {n : ℕ}
    {e : Fin n → Fin D.numCurves} (he : Function.Injective e) (hr : range e = {i}ᶜ) :
    D.crossinglessValue = D.curveFactor i • (D.select e he).crossinglessValue := by
  classical
  rw [crossinglessValue, crossinglessValue, Finsupp.smul_single, smul_eq_mul]
  have hcur : ∀ m, (D.select e he).curveFactor m = D.curveFactor (e m) := fun m => rfl
  have hprod : ∏ j, D.curveFactor j =
      D.curveFactor i * ∏ m, (D.select e he).curveFactor m := by
    rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i)]
    congr 1
    refine (Finset.prod_bij (fun m _ => e m) (fun m _ => ?_) (fun a _ b _ h => he h)
      (fun j hj => ?_) fun m _ => hcur m).symm
    · simpa using hr.le (mem_range_self m)
    · obtain ⟨m, rfl⟩ := hr.ge (show j ∈ ({i}ᶜ : Set _) by simpa using hj)
      exact ⟨m, Finset.mem_univ _, rfl⟩
  rw [hprod]
  congr 1
  refine Quot.sound (IsIsotopic.of_image_eq ?_)
  rw [image_withoutTrivialLoops, image_withoutTrivialLoops]
  ext x
  simp only [mem_iUnion, mem_ofPred_eq]
  constructor
  · rintro ⟨j, hj, hx⟩
    obtain ⟨m, rfl⟩ := hr.ge (show j ∈ ({i}ᶜ : Set _) from fun e => hj (e ▸ hi))
    exact ⟨m, hj, hx⟩
  · rintro ⟨m, hm, hx⟩
    exact ⟨e m, hm, hx⟩

/-- The points of a diagram without crossings form a crossingless diagram only. -/
lemma IsCrossingless.of_image_subset (hD : D.IsCrossingless) (h : D'.image ⊆ D.image) :
    D'.IsCrossingless :=
  crossingPoints_eq_empty_iff.1 (eq_empty_iff_forall_notMem.2 fun _ hx =>
    (crossingPoints_eq_empty_iff.2 hD).le
      (mem_crossingPoints_of_inter_subset isOpen_univ trivial (inter_subset_left.trans h) hx))

/-- A curve without marked points is a loop. -/
lemma isArc_eq_false_of_disjoint_marked {i : Fin D.numCurves}
    (h : Disjoint (D.component i) (S.marked : Set S.carrier)) : D.isArc i = false := by
  cases hi : D.isArc i
  · rfl
  · exact absurd (D.isTransverse.end_mem_marked hi false)
      (disjoint_left.1 h (mem_image_of_mem _ (hi ▸ endParam_mem_paramDomain false)))

/-- A diagram without crossings has the loop of a loop removal as a curve, and the smaller
diagram consists of the other curves. -/
lemma IsCrossingless.crossinglessValue_eq_smul_of_isLoopRemoval {k : ℕ} (hk : k ≤ 1)
    (hD : D.IsCrossingless) (h : IsLoopRemoval k D D') :
    ∃ i, D.isArc i = false ∧ D.BoundsDisc i k ∧
      D.crossinglessValue = D.curveFactor i • D'.crossinglessValue := by
  classical
  obtain ⟨f, hf, hKD, hKi, -, hfk, himg⟩ := h
  set K := f '' {z | ‖(z : ℂ)‖ = 1}
  have hKc : IsClosed K :=
    ((isClosed_eq (continuous_subtype_val.norm) continuous_const).isCompact.image
      hf.continuous).isClosed
  have hKp : IsPreconnected K :=
    isPreconnected_setOf_norm_eq_one.image _ hf.continuous.continuousOn
  have hKU : K ⊆ D'.imageᶜ := fun x hx hx' => (himg.le hx').2 hx
  have hKne : K.Nonempty := ⟨_, mem_image_of_mem f (show (⟨1, by simp⟩ : closedBall (0 : ℂ) 1) ∈
    {z : closedBall (0 : ℂ) 1 | ‖(z : ℂ)‖ = 1} by simp)⟩
  obtain ⟨i, hi, hi'⟩ := hD.exists_component_eq hKp hKne (fun x hx => ⟨hKD hx, (hKi x hx).2⟩)
    (sdiff_subset.trans hKc.closure_subset) D'.isClosed_image.isOpen_compl hKU
    (fun x hx => by_contra fun hxK => hx.2 (himg.ge ⟨hx.1, hxK⟩))
  rw [hKc.closure_eq] at hi
  have hloop : D.isArc i = false :=
    isArc_eq_false_of_disjoint_marked (hi ▸ disjoint_left.2 fun x hx => (hKi x hx).2)
  have hdisc : D.BoundsDisc i k := ⟨f, hf, hi.symm, hfk⟩
  have htriv : D.IsTrivialLoop i := by
    refine ⟨hloop, ?_⟩
    rcases Nat.le_one_iff_eq_zero_or_eq_one.1 hk with rfl | rfl
    exacts [.inl hdisc, .inr hdisc]
  let e := ⇑((Finset.univ.erase i).orderEmbOfFin rfl)
  have he : Function.Injective e := RelEmbedding.injective _
  have hr : range e = {i}ᶜ := by
    rw [Finset.range_orderEmbOfFin]; ext; simp
  refine ⟨i, hloop, hdisc, ?_⟩
  rw [crossinglessValue_eq_smul_select htriv he hr]
  congr 1
  have himg' : (D.select e he).image = D'.image := by
    rw [himg]
    refine Subset.antisymm (fun x hx => ?_) fun x ⟨hx, hxK⟩ => ?_
    · obtain ⟨m, hm⟩ := mem_iUnion.1 hx
      refine ⟨mem_iUnion.2 ⟨e m, hm⟩, fun hxK => ?_⟩
      have hne : e m ≠ i := hr.le (mem_range_self m)
      exact disjoint_left.1 (hD.disjoint_innerComponent hne.symm) (hi' ▸ hxK) hm
    · obtain ⟨j, hj⟩ := mem_iUnion.1 hx
      obtain ⟨m, rfl⟩ := hr.ge (show j ∈ ({i}ᶜ : Set _) from fun e => hxK (hi ▸ e ▸ hj))
      exact mem_iUnion.2 ⟨m, hj⟩
  exact (IsCrossingless.select hD he).crossinglessValue_eq himg'

end CurveDiagram

open CurveDiagram

namespace CrossingCalculus

variable (hS : CrossingCalculus S) {D D' : CurveDiagram S}

include hS

/-- A crossing is off the disc of a loop removal. -/
lemma notMem_range_of_mem_crossingPoints {f : closedBall (0 : ℂ) 1 → S.carrier}
    (hf : Topology.IsEmbedding f) {U : Set S.carrier} (hU : IsOpen U)
    (hsub : ∀ x ∈ f '' {z | ‖(z : ℂ)‖ = 1}, x ∉ S.marked → x ∈ U)
    (hDU : D.image ∩ U ⊆ f '' {z | ‖(z : ℂ)‖ = 1})
    (hdis : Disjoint (f '' {z | ‖(z : ℂ)‖ < 1}) D.image) {x : S.carrier}
    (hx : x ∈ D.crossingPoints) : x ∉ range f := by
  obtain ⟨φ, hφ, h0, -⟩ := hS.exists_window hx univ univ_mem
  rintro hxf
  rw [range_disc_eq] at hxf
  rcases hxf with h | h
  · obtain ⟨i, -, s, hs, -, -, e, -⟩ := hx
    exact disjoint_left.1 hdis h (e ▸ apply_mem_image i (innerDomain_subset _ hs))
  · exact not_exists_circle_of_isCrossingWindow hφ hf hU
      (h0 ▸ hsub x h (h0 ▸ (hφ.1.2.2 0).2.1)) hDU

/-- A loop that bounds a disc with `k ≤ 1` marked points is its factor `c`. -/
lemma value_eq_of_isLoopRemoval_aux {k : ℕ} (hk : k ≤ 1) {c : ℤ}
    (hc : ∀ (G : CurveDiagram S) (i : Fin G.numCurves), G.isArc i = false → G.BoundsDisc i k →
      G.curveFactor i = c) :
    ∀ {D D' : CurveDiagram S}, IsLoopRemoval k D D' → D.value = c • D'.value := by
  suffices h : ∀ n, ∀ D D' : CurveDiagram S, D.crossingPoints.ncard = n → IsLoopRemoval k D D' →
      D.value = c • D'.value from fun {D D'} => h _ D D' rfl
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro D D' hn hL
  obtain ⟨f, hf, hKD, hKi, hdis, hfk, himg⟩ := id hL
  set K := f '' {z | ‖(z : ℂ)‖ = 1}
  rcases D.crossingPoints.eq_empty_or_nonempty with h | ⟨x, hx⟩
  · have hD := crossingPoints_eq_empty_iff.1 h
    obtain ⟨i, hi, hd, e⟩ := hD.crossinglessValue_eq_smul_of_isLoopRemoval hk hL
    rw [value_of_isCrossingless hD,
      value_of_isCrossingless (hD.of_image_subset (himg ▸ sdiff_subset)), e, hc D i hi hd]
  have hxf : x ∉ range f := hS.notMem_range_of_mem_crossingPoints hf
    D'.isClosed_image.isOpen_compl (fun y hy _ hy' => (himg.le hy').2 hy)
    (fun y hy => by_contra fun hyK => hy.2 (himg.ge ⟨hy.1, hyK⟩)) hdis hx
  have hfc : IsCompact (range f) := isCompact_range hf.continuous
  obtain ⟨φ, DA, DB, h, rfl, -, hsq, hoff⟩ := hS.exists_resolution_off hfc hx hxf
  have hoff' : Disjoint (φ '' modelSquare) (range f) := hoff.mono_left hsq
  have hKf : K ⊆ range f := image_subset_range _ _
  have he : D'.image ∩ φ '' modelSquare = D.image ∩ φ '' modelSquare := by
    rw [himg, inter_comm, ← inter_sdiff_assoc, inter_comm, sdiff_eq_left]
    exact (hoff'.mono_right hKf).mono_left inter_subset_right
  obtain ⟨DA', DB', h'⟩ := hS.exists_resolution
    (IsCrossingWindow.congr (D := D) ⟨h.1, h.2.1⟩ he)
  have hx' : φ 0 ∈ D'.crossingPoints := by
    refine mem_crossingPoints_of_inter_subset hfc.isClosed.isOpen_compl hxf ?_ hx
    exact fun y hy => himg.ge ⟨hy.1, fun hyK => hy.2 (hKf hyK)⟩
  -- both resolutions are loop removals again
  have hrem : ∀ {X X' : CurveDiagram S} {sh : Set (EuclideanSpace ℝ (Fin 2))},
      X.image = D.image \ φ '' modelSquare ∪ φ '' (sh ∩ modelSquare) →
      X'.image = D'.image \ φ '' modelSquare ∪ φ '' (sh ∩ modelSquare) →
      IsLoopRemoval k X X' := by
    intro X X' sh hX hX'
    have hsh : φ '' (sh ∩ modelSquare) ⊆ φ '' modelSquare := image_mono inter_subset_right
    refine ⟨f, hf, fun y hy => hX.ge (.inl ⟨hKD hy, fun hy' =>
      disjoint_left.1 hoff' hy' (hKf hy)⟩), hKi, ?_, hfk, ?_⟩
    · rw [hX, disjoint_union_right]
      exact ⟨hdis.mono_right sdiff_subset,
        (hoff'.mono hsh (image_subset_range _ _)).symm⟩
    · rw [hX, hX', himg, union_sdiff_distrib, _root_.sdiff_sdiff_comm,
        (hoff'.mono hsh hKf).sdiff_eq_left]
  obtain ⟨hnA, hnB⟩ := hS.ncard_resolution h hx
  rw [hS.value_eq_add h hx, hS.value_eq_add h' hx', smul_add,
    ih _ (by omega) DA DA' rfl (hrem h.image_left h'.image_left),
    ih _ (by omega) DB DB' rfl (hrem h.image_right h'.image_right)]

/-- **An unknot is `-2`.** -/
theorem value_eq_of_isLoopRemoval_zero (h : IsLoopRemoval 0 D D') :
    D.value = (-2 : ℤ) • D'.value :=
  hS.value_eq_of_isLoopRemoval_aux zero_le_one (fun G i hi hd => by simp [curveFactor, hi, hd]) h

/-- **A loop around a puncture is `2`** when no component is a once punctured sphere. -/
theorem value_eq_of_isLoopRemoval_one (hS₁ : ¬S.HasOncePuncturedSphereComponent)
    (h : IsLoopRemoval 1 D D') : D.value = (2 : ℤ) • D'.value :=
  hS.value_eq_of_isLoopRemoval_aux le_rfl (fun G i hi hd => by
    have h0 : ¬G.BoundsDisc i 0 := fun h0 => not_boundsDisc_zero_and_one hS₁ hi ⟨h0, hd⟩
    simp [curveFactor, hi, hd, h0]) h

/-- A circle through one marked point that is separate elsewhere and bounds a disc without points
of the diagram makes the value zero. -/
theorem value_eq_zero_of_disc {D : CurveDiagram S} {f : closedBall (0 : ℂ) 1 → S.carrier}
    {z₀ : closedBall (0 : ℂ) 1} {U : Set S.carrier} (hf : Topology.IsEmbedding f)
    (hz₀ : ‖(z₀ : ℂ)‖ = 1) (hm : f z₀ ∈ S.marked) (hU : IsOpen U)
    (hKD : f '' {z | ‖(z : ℂ)‖ = 1} ⊆ D.image)
    (hKU : f '' {z | ‖(z : ℂ)‖ = 1} \ {f z₀} ⊆ U \ S.marked)
    (hDU : D.image ∩ U ⊆ f '' {z | ‖(z : ℂ)‖ = 1} \ {f z₀})
    (hdis : Disjoint (f '' {z | ‖(z : ℂ)‖ < 1}) (D.image ∪ S.marked)) : D.value = 0 := by
  generalize hn : D.crossingPoints.ncard = n
  induction n using Nat.strong_induction_on generalizing D U with
  | _ n ih =>
  set K := f '' {z | ‖(z : ℂ)‖ = 1}
  have hKc : IsClosed K :=
    ((isClosed_eq continuous_subtype_val.norm continuous_const).isCompact.image
      hf.continuous).isClosed
  rcases D.crossingPoints.eq_empty_or_nonempty with h | ⟨x, hx⟩
  · have hD := crossingPoints_eq_empty_iff.1 h
    have himage : K \ {f z₀} = f '' ({z | ‖(z : ℂ)‖ = 1} \ {z₀}) := by
      rw [image_sdiff hf.injective, image_singleton]
    have hclos : closure (K \ {f z₀}) = K := by
      refine (closure_minimal sdiff_subset hKc).antisymm ?_
      rw [himage]
      rintro _ ⟨z, hz, rfl⟩
      refine image_closure_subset_closure_image hf.continuous ⟨z, ?_, rfl⟩
      rcases eq_or_ne z z₀ with rfl | hne
      · have hc := isPreconnected_setOf_norm_eq_one
        have hnt : {w : closedBall (0 : ℂ) 1 | ‖(w : ℂ)‖ = 1}.Nontrivial :=
          ⟨⟨1, by simp⟩, by simp, ⟨-1, by simp⟩, by simp, fun h => by
            simpa [neg_eq_iff_add_eq_zero] using (congrArg Subtype.val h).symm⟩
        exact accPt_principal_iff_clusterPt.1 (hc.preperfect_of_nontrivial hnt z hz) |>
          mem_closure_iff_clusterPt.2
      · exact subset_closure ⟨hz, hne⟩
    have hne : (K \ {f z₀}).Nonempty := by
      rcases eq_or_ne z₀ ⟨1, by simp⟩ with rfl | h1
      · exact himage ▸ ⟨_, mem_image_of_mem f (show (⟨-1, by simp⟩ : closedBall (0 : ℂ) 1) ∈ _ from
          ⟨by simp, fun h => by simpa [neg_eq_iff_add_eq_zero] using congrArg Subtype.val h⟩)⟩
      · exact himage ▸ ⟨_, mem_image_of_mem f (show (⟨1, by simp⟩ : closedBall (0 : ℂ) 1) ∈ _ from
          ⟨by simp, h1.symm⟩)⟩
    obtain ⟨i, hi, -⟩ := hD.exists_component_eq
      (himage ▸ (isPreconnected_sphere_diff_singleton hz₀).image _ hf.continuous.continuousOn)
      hne (fun y hy => ⟨hKD hy.1, (hKU hy).2⟩)
      (fun y hy => ⟨hclos.le hy.1, fun e => hy.2 (e ▸ hm)⟩)
      hU (hKU.trans sdiff_subset) hDU
    rw [hclos] at hi
    have hp : f z₀ ∈ D.component i := hi ▸ mem_image_of_mem f hz₀
    have harc : D.isArc i = true := by
      obtain ⟨t, ht, e⟩ := hp
      exact ((D.isTransverse.mem_marked_iff ht).1 (e.symm ▸ hm)).1
    have hdisc : D.BoundsDisc i 0 := ⟨f, hf, hi.symm, by
      rw [(hdis.mono_right subset_union_right).inter_eq, ncard_empty]⟩
    rw [value_of_isCrossingless hD, crossinglessValue,
      Finset.prod_eq_zero (Finset.mem_univ i) (by simp [curveFactor, harc, hdisc]),
      Finsupp.single_zero]
  have hxf : x ∉ range f := hS.notMem_range_of_mem_crossingPoints hf hU
    (fun y hy hym => (hKU ⟨hy, fun e => hym (e ▸ hm)⟩).1) (hDU.trans sdiff_subset)
    (hdis.mono_right subset_union_left) hx
  obtain ⟨φ, DA, DB, h, rfl, hC, hsq, hoff⟩ :=
    hS.exists_resolution_off (isCompact_range hf.continuous) hx hxf
  -- both resolutions have the monogon
  have hmono : ∀ {X : CurveDiagram S} {sh : Set (EuclideanSpace ℝ (Fin 2))},
      X.crossingPoints.ncard < n →
      X.image = D.image \ φ '' modelSquare ∪ φ '' (sh ∩ modelSquare) → X.value = 0 := by
    intro X sh hlt hX
    have hsh : φ '' (sh ∩ modelSquare) ⊆ φ '' closedBall 0 2 :=
      (image_mono inter_subset_right).trans hsq
    have hKoff : ∀ y ∈ K, y ∉ φ '' closedBall 0 2 := fun y hy hy' =>
      disjoint_left.1 hoff hy' (image_subset_range _ _ hy)
    refine ih _ hlt (D := X) (U := U \ φ '' closedBall 0 2) (hU.sdiff hC.isClosed)
      (fun y hy => hX.ge (.inl ⟨hKD hy, fun hy' => hKoff y hy (hsq hy')⟩))
      (fun y hy => ⟨⟨(hKU hy).1, hKoff y hy.1⟩, (hKU hy).2⟩) ?_ ?_ rfl
    · rintro y ⟨hy, hyU, hyC⟩
      rcases hX.le hy with hy | hy
      · exact hDU ⟨hy.1, hyU⟩
      · exact absurd (hsh hy) hyC
    · rw [disjoint_union_right] at hdis ⊢
      refine ⟨?_, hdis.2⟩
      rw [hX, disjoint_union_right]
      exact ⟨hdis.1.mono_right sdiff_subset, (hoff.mono hsh (image_subset_range _ _)).symm⟩
  obtain ⟨hnA, hnB⟩ := hS.ncard_resolution h hx
  rw [hS.value_eq_add h hx, hmono (by omega) h.image_left, hmono (by omega) h.image_right,
    add_zero]

/-- **A monogon gives zero.** -/
theorem value_eq_zero_of_hasMonogon (h : D.HasMonogon) : D.value = 0 := by
  obtain ⟨i, hi, hends, hsep, f, hf, hcomp, hdisc⟩ := h
  obtain ⟨z₀, hz₀, e₀⟩ := hcomp.ge (mem_image_of_mem (D.curve i)
    (hi ▸ endParam_mem_paramDomain false : endParam false ∈ paramDomain (D.isArc i)))
  have hmk : ∀ x ∈ D.component i, x ∈ S.marked → x = f z₀ := by
    rintro _ ⟨t, ht, rfl⟩ hm
    obtain ⟨-, b, rfl⟩ := (D.isTransverse.mem_marked_iff ht).1 hm
    rw [e₀]
    cases b
    · rfl
    · simpa [endParam] using hends.symm
  have hcl : IsClosed ((⋃ j ∈ {j | j ≠ i}, D.component j) ∪ (S.marked : Set S.carrier)) :=
    ((Set.toFinite _).isClosed_biUnion fun j _ => (isCompact_component j).isClosed).union
      (Set.toFinite (S.marked : Set S.carrier)).isClosed
  refine hS.value_eq_zero_of_disc hf hz₀ (e₀ ▸ D.isTransverse.end_mem_marked hi false)
    hcl.isOpen_compl (hcomp.trans_subset (subset_iUnion _ i)) ?_ ?_ hdisc
  · rintro x ⟨hx, hne⟩
    have hm : x ∉ S.marked := fun hm => hne (hmk x (hcomp.le hx) hm)
    refine ⟨fun hc => hc.elim (fun hc => ?_) hm, hm⟩
    obtain ⟨j, hj, hxj⟩ := mem_iUnion₂.1 hc
    exact disjoint_left.1 (hsep j hj) hxj ⟨hcomp.le hx, hm⟩
  · rintro x ⟨hx, hxU⟩
    obtain ⟨j, hj⟩ := mem_iUnion.1 hx
    by_cases e : j = i
    · exact ⟨hcomp.ge (e ▸ hj), fun hne =>
        hxU (.inr (hne ▸ e₀ ▸ D.isTransverse.end_mem_marked hi false))⟩
    · exact absurd (.inl (mem_iUnion₂.2 ⟨j, e, hj⟩)) hxU

end CrossingCalculus

end Canon.MarkedSurface

end
