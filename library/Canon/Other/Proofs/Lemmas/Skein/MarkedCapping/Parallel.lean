import Canon.Other.Proofs.Lemmas.Skein.ClassicalBasis.Discs
import Canon.Other.Proofs.Lemmas.Skein.MarkedCapping.Transfer
import Canon.Other.Proofs.Skein.MarkedSkeinAlgebra.Reduced

/-!
# Arcs parallel to the boundary are carried along

The disc by which an arc of a link is parallel to the boundary lies in every part of the surface
that carries the link: its open part consists of interior points that are not marked, and the
side in the boundary lies on the circle of an end. So a transfer of links carries links with such
an arc to links with such an arc.

## Main results

* `Canon.MarkedSurface.LinkTransfer.transfer_hasBoundaryParallelArc`
-/

noncomputable section

open Set Function TopologicalSpace Metric
open scoped Manifold ContDiff
open Canon.Skein

namespace Canon.MarkedSurface

/-- The lower half of the unit circle is connected. -/
lemma isPreconnected_lowerHalfCircle :
    IsPreconnected {z : closedBall (0 : ℂ) 1 | ‖(z : ℂ)‖ = 1 ∧ (z : ℂ).im ≤ 0} := by
  refine Topology.IsInducing.subtypeVal.isPreconnected_image.1 ?_
  have h : (Subtype.val '' {z : closedBall (0 : ℂ) 1 | ‖(z : ℂ)‖ = 1 ∧ (z : ℂ).im ≤ 0}) =
      (fun x : ℝ => (⟨x, -√(1 - x ^ 2)⟩ : ℂ)) '' Icc (-1) 1 := by
    ext z
    constructor
    · rintro ⟨w, ⟨hw, hi⟩, rfl⟩
      have h2 : (w : ℂ).re * (w : ℂ).re + (w : ℂ).im * (w : ℂ).im = 1 := by
        rw [← Complex.normSq_apply, Complex.normSq_eq_norm_sq, hw, one_pow]
      refine ⟨(w : ℂ).re, ⟨by nlinarith, by nlinarith⟩, Complex.ext rfl ?_⟩
      show -√(1 - (w : ℂ).re ^ 2) = (w : ℂ).im
      rw [show 1 - (w : ℂ).re ^ 2 = (-(w : ℂ).im) ^ 2 by nlinarith,
        Real.sqrt_sq (by linarith), neg_neg]
    · rintro ⟨x, hx, rfl⟩
      have hn : ‖(⟨x, -√(1 - x ^ 2)⟩ : ℂ)‖ = 1 := by
        rw [Complex.norm_def, Complex.normSq_apply]
        simp only
        rw [neg_mul_neg, Real.mul_self_sqrt (by nlinarith [hx.1, hx.2]),
          show x * x + (1 - x ^ 2) = 1 by ring]
        exact Real.sqrt_one
      exact ⟨⟨_, mem_closedBall_zero_iff.2 hn.le⟩, ⟨hn, neg_nonpos.2 (Real.sqrt_nonneg _)⟩, rfl⟩
  rw [h]
  refine isPreconnected_Icc.image _ (Continuous.continuousOn ?_)
  exact (Complex.equivRealProdCLM.symm.continuous.comp (continuous_id.prodMk
    (((continuous_const (y := (1 : ℝ))).sub (continuous_pow 2)).sqrt.neg))).congr
      fun x => Complex.ext (by simp) (by simp)

namespace LinkTransfer

variable {S T : MarkedSurface} (E : LinkTransfer S T)

/-- The disc of an arc parallel to the boundary lies in the part. -/
lemma range_disc_subset {γ : StatedTangle S.punctured} (hγ : S.IsLinkIn E.source γ)
    (i : Fin γ.numArcs)
    {f : closedBall (0 : ℂ) 1 → S.carrier} (hf : Topology.IsEmbedding f)
    (himg : (fun t => ((γ.arc i t).proj.1 : S.carrier)) '' Icc 0 1 =
      f '' {z | ‖(z : ℂ)‖ = 1 ∧ 0 ≤ (z : ℂ).im})
    (hlow : f '' {z | ‖(z : ℂ)‖ = 1 ∧ (z : ℂ).im ≤ 0} ⊆ S.boundary)
    (hmark : ∀ x ∈ S.marked, x ∈ range f → x ∈ S.boundary) : range f ⊆ E.source := by
  have hU := E.carriesLinks_source
  set one : closedBall (0 : ℂ) 1 := ⟨1, by simp⟩
  have h1u : one ∈ {z : closedBall (0 : ℂ) 1 | ‖(z : ℂ)‖ = 1 ∧ 0 ≤ (z : ℂ).im} := by simp [one]
  have h1l : one ∈ {z : closedBall (0 : ℂ) 1 | ‖(z : ℂ)‖ = 1 ∧ (z : ℂ).im ≤ 0} := by simp [one]
  have hupper : ∀ x ∈ f '' {z | ‖(z : ℂ)‖ = 1 ∧ 0 ≤ (z : ℂ).im}, x ∈ E.source := by
    rw [← himg]
    rintro _ ⟨t, ht, rfl⟩
    exact Tangle.mem_of_interior_subset γ.toTangle hU.interior_subset hγ.2
      (.inr (mem_iUnion.2 ⟨i, mem_image_of_mem _ ht⟩))
  obtain ⟨t, ht, he⟩ := himg.symm.subset (mem_image_of_mem f h1u)
  obtain ⟨b, rfl⟩ := γ.toTangle.mem_endTimes_of_boundary i ht
    (isBoundaryPoint_punctured_iff.2 (by
      show ((γ.arc i t).proj.1 : S.carrier) ∈ S.boundary
      rw [show ((γ.arc i t).proj.1 : S.carrier) = f one from he]
      exact hlow (mem_image_of_mem f h1l)))
  have hlower : f '' {z | ‖(z : ℂ)‖ = 1 ∧ (z : ℂ).im ≤ 0} ⊆ E.source := by
    refine Subset.trans ?_ (hU.component_subset (hγ.2 (i, b)))
    refine (isPreconnected_lowerHalfCircle.image f
      hf.continuous.continuousOn).subset_connectedComponentIn ?_ hlow
    show ((γ.arc i (endTime b)).proj.1 : S.carrier) ∈ _
    rw [show ((γ.arc i (endTime b)).proj.1 : S.carrier) = f one from he]
    exact mem_image_of_mem f h1l
  intro x hx
  rw [range_disc_eq] at hx
  rcases hx with hx | ⟨z, hz, rfl⟩
  · have hb : x ∉ S.boundary := fun hb =>
      ((𝓡∂ 2).isInteriorPoint_iff_not_isBoundaryPoint x).1 (openDisc_subset_interior hf hx) hb
    exact hU.mem_of_notMem_boundary
      (x := ⟨x, fun hm => hb (hmark x hm (image_subset_range _ _ hx))⟩) hb
  · rcases le_total 0 (z : ℂ).im with h | h
    · exact hupper _ ⟨z, ⟨hz, h⟩, rfl⟩
    · exact hlower ⟨z, ⟨hz, h⟩, rfl⟩

/-- The transfer keeps the order of heights along the boundary. -/
lemma isPositivelyOrdered_push {γ : StatedTangle S.punctured} (hγ : S.IsLinkIn E.source γ)
    (ho : γ.toTangle.IsPositivelyOrdered) {δ : StatedTangle (S.puncturedPart E.source)}
    (hδ : IsOpensPart γ δ) :
    ((δ.map E.partDiffeomorph).pushOpens
      E.isEdgeReflecting_target).toTangle.IsPositivelyOrdered := by
  intro p q hpq
  have key : ∀ p : δ.End, ∃ p' : γ.End,
      ((δ.endPoint p).proj.1.1, (δ.endPoint p).proj.2) = (γ.endPoint p').proj := fun p => by
    have hm : opensEnd (S.puncturedPart E.source) ((δ.endPoint p).proj, δ.state p) ∈
        γ.statedEnds := by
      have : ((δ.endPoint p).proj, δ.state p) ∈ δ.statedEnds := ⟨p, rfl⟩
      rwa [hδ.2] at this
    obtain ⟨p', hp'⟩ := hm
    exact ⟨p', (congrArg Prod.fst hp').symm⟩
  have hmc : ∀ r : δ.End,
      HasMarkedCircle ((E.partDiffeomorph (δ.endPoint r).proj.1).1 : T.punctured) :=
    fun r => (E.isLinkIn_push hγ hδ).1.hasMarkedCircle r
  set x := (E.partDiffeomorph (δ.endPoint p).proj.1).1
  set y := (E.partDiffeomorph (δ.endPoint q).proj.1).1
  have hxy : SameBoundaryEdge x y := sameBoundaryEdge_of_boundaryPrecedes hpq
  have hne : x ≠ y := fun e => not_boundaryPrecedes_self (hmc q) (by
    have h : T.BoundaryPrecedes x.1 y.1 := hpq
    rwa [e] at h)
  have hxy' : SameBoundaryEdge (δ.endPoint p).proj.1 (δ.endPoint q).proj.1 := by
    have h := ((sameBoundaryEdge_val_iff E.isEdgeReflecting_target).1 hxy).map
        E.partDiffeomorph.symm
    rwa [E.partDiffeomorph.symm_apply_apply, E.partDiffeomorph.symm_apply_apply] at h
  obtain ⟨g, hg, hgr⟩ := exists_edgeChart_finite
    (o := S.puncturedOrientation.restrict (S.puncturedPart E.source))
    hxy'.mem_boundary (finite_singleton _) (fun z hz => by rw [mem_singleton_iff.1 hz]; exact hxy')
  obtain ⟨v, hv⟩ := hg.eq_edgePoint hxy'.mem_boundary (hgr (mem_insert _ _))
  obtain ⟨w, hw⟩ := hg.eq_edgePoint hxy'.symm.mem_boundary (hgr (mem_insert_of_mem _ rfl))
  have hvw : w < v := by
    refine ((hg.map E.isOrientationPreserving_partDiffeomorph).pushOpens.boundaryPrecedes_iff
      (v := v) (w := w) ?_).1 ?_
    · simp only [comp_apply, hv]
      exact hmc p
    · simp only [comp_apply, hv, hw]
      exact hpq
  obtain ⟨p', hp'⟩ := key p
  obtain ⟨q', hq'⟩ := key q
  have hS : S.BoundaryPrecedes (γ.endPoint p').proj.1.1 (γ.endPoint q').proj.1.1 := by
    have h := hg.pushOpens.boundaryPrecedes hvw
    simp only [comp_apply, hv, hw] at h
    rwa [← hp', ← hq']
  have hh := ho p' q' hS
  show (δ.endPoint p).proj.2 < (δ.endPoint q).proj.2
  rw [show (δ.endPoint p).proj.2 = (γ.endPoint p').proj.2 from congrArg Prod.snd hp',
    show (δ.endPoint q).proj.2 = (γ.endPoint q').proj.2 from congrArg Prod.snd hq']
  exact hh

/-- A link with an arc parallel to the boundary is carried to one. -/
theorem transfer_hasBoundaryParallelArc {α : StatedTangle S.punctured} (h : S.IsLinkIn E.source α)
    (hp : S.HasBoundaryParallelArc α) : T.HasBoundaryParallelArc (E.transfer α h) := by
  obtain ⟨T₀, i, f, hT, hord, hf, himg, hlow, hmark, hinj, hvert, hk⟩ := hp
  have hαT : α.IsIsotopic (⟨T₀, fun _ => 1⟩ : StatedTangle S.punctured) := by
    have he : α = ⟨α.toTangle, fun _ => 1⟩ := by
      obtain ⟨α₀, s⟩ := α
      rw [show s = fun _ => 1 from funext h.1.1]
    rw [he]
    exact isIsotopic_plus hT
  set β : StatedTangle S.punctured := ⟨T₀, fun _ => 1⟩
  have hβ : S.IsLinkIn E.source β := E.carriesLinks_source.isLinkIn_of_isIsotopic h hαT
  obtain ⟨hl, ha⟩ := β.isTangleBand.mem_of_interior_subset E.carriesLinks_source.interior_subset
    fun j b => hβ.2 (j, b)
  set δ : StatedTangle (S.puncturedPart E.source) :=
    ⟨β.toTangle.restrictOpens (S.puncturedPart E.source) hl ha, β.state⟩
  have hδ : IsOpensPart β δ := isOpensPart_restrictOpens β hl ha
  set X := (δ.map E.partDiffeomorph).pushOpens E.isEdgeReflecting_target
  have hiso : (E.transfer α h).IsIsotopic X :=
    .trans _ (E.transfer β hβ) _ (E.transfer_isIsotopic h hβ hαT) (E.isIsotopic_transfer hβ hδ)
  have hsub : range f ⊆ E.source := E.range_disc_subset hβ i hf himg hlow hmark
  set e : E.source → T.carrier := fun z => E.toDiffeomorph z
  have he : Topology.IsEmbedding e :=
    Topology.IsEmbedding.subtypeVal.comp E.toDiffeomorph.toHomeomorph.isEmbedding
  set f₀ : closedBall (0 : ℂ) 1 → E.source := fun z => ⟨f z, hsub (mem_range_self z)⟩
  have hbd : ∀ z : E.source, e z ∈ T.boundary ↔ (z : S.carrier) ∈ S.boundary := fun z =>
    ModelWithCorners.isBoundaryPoint_iff_isBoundaryPoint_val.symm.trans
      ((isBoundaryPoint_diffeomorph E.toDiffeomorph z).trans
        ModelWithCorners.isBoundaryPoint_iff_isBoundaryPoint_val)
  have hX : ∀ t, ∀ ht : t ∈ Icc (0 : ℝ) 1, ∃ hm : ((T₀.arc i t).proj.1 : S.carrier) ∈ E.source,
      ((X.arc i t).proj.1 : T.carrier) = e ⟨_, hm⟩ ∧ (X.arc i t).proj.2 = (T₀.arc i t).proj.2 ∧
        (X.arc i t).vector = (framedMap E.partDiffeomorph
          (FramedPoint.restrictOpens _ (T₀.arc i t) (ha i t ht))).vector := by
    intro t ht'
    refine ⟨ha i t ht', ?_, ?_, ?_⟩ <;>
      simp only [X, δ, StatedTangle.map, Tangle.map, Tangle.restrictOpens, projIcc_of_mem _ ht']
    all_goals rfl
  refine ⟨X.toTangle, i, e ∘ f₀, hiso.toTangle, E.isPositivelyOrdered_push hβ hord hδ,
    he.comp (hf.codRestrict _ _), ?_, ?_, ?_, ?_, ?_, ?_⟩
  · ext y
    constructor
    · rintro ⟨t, ht, rfl⟩
      obtain ⟨z, hz, hze⟩ := himg.subset (mem_image_of_mem _ ht)
      obtain ⟨hm, hx, -⟩ := hX t ht
      exact ⟨z, hz, (congrArg e (Subtype.ext hze) : e (f₀ z) = e ⟨_, hm⟩).trans hx.symm⟩
    · rintro ⟨z, hz, rfl⟩
      obtain ⟨t, ht, hte⟩ := himg.symm.subset (mem_image_of_mem f hz)
      obtain ⟨hm, hx, -⟩ := hX t ht
      exact ⟨t, ht, hx.trans (congrArg e (Subtype.ext hte))⟩
  · rintro _ ⟨z, hz, rfl⟩
    exact (hbd _).2 (hlow (mem_image_of_mem f hz))
  · rintro x hx ⟨z, rfl⟩
    exact (hbd _).2 (hmark _ ((E.marked_iff _).1 hx) (mem_range_self z))
  · intro s hs t ht hst
    obtain ⟨hm, hx, -⟩ := hX s hs
    obtain ⟨hm', hx', -⟩ := hX t ht
    exact hinj hs ht
      (congrArg Subtype.val (he.injective (hx.symm.trans (hst.trans hx'))) :)
  · intro t ht
    obtain ⟨-, -, -, hv⟩ := hX t ht
    obtain ⟨c, hc, hv'⟩ := hvert t ht
    refine ⟨c, hc, hv.trans ?_⟩
    rw [vector_framedMap, show (FramedPoint.restrictOpens _ (T₀.arc i t) (ha i t ht)).vector =
      (T₀.arc i t).vector from rfl, hv']
    exact Prod.ext (map_zero _) rfl
  · intro k hk' hkf
    obtain ⟨z, hz, rfl⟩ : ∃ a ∈ X.support, a.proj = k := hk'
    rw [Tangle.support_pushOpens E.isEdgeReflecting_target, StatedTangle.support_map, hδ.1] at hz
    obtain ⟨_, ⟨w, hw, rfl⟩, rfl⟩ := hz
    obtain ⟨a, ha'⟩ := hkf
    have hwf : (w.proj.1.1 : S.carrier) ∈ range f :=
      ⟨a, congrArg Subtype.val (he.injective (a₁ := f₀ a) (a₂ := ⟨w.proj.1.1.1, w.proj.1.2⟩) ha')⟩
    obtain ⟨t, ht, hte⟩ := hk _ ⟨_, hw, rfl⟩ hwf
    obtain ⟨hm, hx, hx2, -⟩ := hX t ht
    refine ⟨t, ht, Prod.ext (Subtype.ext ?_) ?_⟩
    · refine hx.trans ?_
      exact congrArg e (Subtype.ext (congrArg (fun u : S.punctured × ℝ => (u.1 : S.carrier)) hte))
    · exact hx2.trans (congrArg Prod.snd hte :)

end LinkTransfer

end Canon.MarkedSurface

end
