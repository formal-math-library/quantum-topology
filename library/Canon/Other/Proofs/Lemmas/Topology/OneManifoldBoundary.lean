import Canon.Other.Proofs.Lemmas.Topology.OneManifoldCircle
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Order.Interval.Set.IsoIoo
import Mathlib.Topology.Algebra.Order.Field
import Mathlib.Topology.Order.IntermediateValue

/-!
# Compact one-manifolds with boundary

A space is given with a non-negative function. Every point where the function is positive is inside
a short arc on which it is positive, and every zero is the end of a short arc on which it is
positive elsewhere. When the space is compact it has finitely many components, each a circle
without zeros or an arc whose two ends are its only zeros: the double of the space along the zeros
has arcs, so its components are circles.

## Main results

* `Canon.OneManifoldBoundary.arc_or_circle`
* `Canon.OneManifoldBoundary.finite_components`
-/

open Set Filter Topology
open scoped Real

namespace Canon

variable {Z : Type*} [TopologicalSpace Z]

/-- The space has short arcs around the points where `φ` is positive and short arcs ending at the
zeros of `φ`, with `φ` positive elsewhere on them. -/
structure OneManifoldBoundary (φ : Z → ℝ) : Prop where
  continuous : Continuous φ
  nonneg : ∀ x, 0 ≤ φ x
  arc : ∀ x, 0 < φ x → ∃ g : ℝ → Z, ContinuousOn g (Icc (-1) 1) ∧ InjOn g (Icc (-1) 1) ∧
    g 0 = x ∧ IsOpen (g '' Ioo (-1) 1) ∧ ∀ t ∈ Ioo (-1 : ℝ) 1, 0 < φ (g t)
  halfArc : ∀ x, φ x = 0 → ∃ g : ℝ → Z, ContinuousOn g (Icc 0 1) ∧ InjOn g (Icc 0 1) ∧
    g 0 = x ∧ IsOpen (g '' Ico 0 1) ∧ ∀ t ∈ Ioc (0 : ℝ) 1, 0 < φ (g t)

namespace OneManifoldBoundary

variable {φ : Z → ℝ}

/-- A continuous injection of a segment whose open segment has open image gives an arc. -/
private lemma exists_arc {X : Type*} [TopologicalSpace X] [T2Space X] {G : ℝ → X}
    (hc : ContinuousOn G (Icc (-1) 1)) (hi : InjOn G (Icc (-1) 1))
    (ho : IsOpen (G '' Ioo (-1) 1)) :
    ∃ g : ℝ → X, IsOpenEmbedding g ∧ range g = G '' Ioo (-1) 1 := by
  let h : ℝ ≃ₜ Ioo (-1 : ℝ) 1 := (orderIsoIooNegOneOne ℝ).toHomeomorph
  let j : Ioo (-1 : ℝ) 1 → Icc (-1 : ℝ) 1 := Set.inclusion Ioo_subset_Icc_self
  have he : IsEmbedding fun t : Icc (-1 : ℝ) 1 => G t :=
    (hc.domRestrict.isClosedEmbedding (injOn_iff_injective.1 hi)).isEmbedding
  have hj : IsEmbedding j := IsEmbedding.inclusion _
  have hr : range ((fun t : Icc (-1 : ℝ) 1 => G t) ∘ j ∘ h) = G '' Ioo (-1) 1 := by
    rw [← Function.comp_assoc, h.surjective.range_comp]
    ext x
    simp [j, Set.mem_image]
  exact ⟨_, ⟨he.comp (hj.comp h.isEmbedding), hr ▸ ho⟩, hr⟩

/-- The double of the space along the zeros of `φ`: its graph and the mirror image of its graph. -/
private abbrev Double (φ : Z → ℝ) : Type _ := {d : Z × ℝ // |d.2| = φ d.1}

variable [T2Space Z]

/-- The double has an arc round every point. -/
private lemma hasArcs (hZ : OneManifoldBoundary φ) : HasArcs (Double φ) := by
  classical
  rintro ⟨⟨x, τ⟩, hd⟩
  rcases (hZ.nonneg x).eq_or_lt with h0 | hpos
  · obtain ⟨g, hgc, hgi, hg0, hgo, hgp⟩ := hZ.halfArc x h0.symm
    have habs : MapsTo (fun t : ℝ => |t|) (Icc (-1) 1) (Icc 0 1) := fun t ht =>
      ⟨abs_nonneg _, abs_le.2 ⟨ht.1, ht.2⟩⟩
    let σ : ℝ → ℝ := fun t => if 0 ≤ t then φ (g |t|) else -φ (g |t|)
    let G : ℝ → Double φ := fun t => ⟨(g |t|, σ t), by
      by_cases ht : 0 ≤ t <;> simp [σ, ht, abs_of_nonneg (hZ.nonneg _)]⟩
    have hgabs : ContinuousOn (fun t : ℝ => g |t|) (Icc (-1) 1) :=
      hgc.comp continuous_abs.continuousOn habs
    have hσ : ContinuousOn σ (Icc (-1) 1) := by
      refine ContinuousOn.if (fun t ht => ?_)
        ((hZ.continuous.comp_continuousOn hgabs).mono inter_subset_left)
        ((hZ.continuous.comp_continuousOn hgabs).neg.mono inter_subset_left)
      have ht' : t = 0 := by
        have := ht.2
        rwa [show {a : ℝ | 0 ≤ a} = Ici 0 from rfl, frontier_Ici] at this
      simp [ht', hg0, h0.symm]
    have hGc : ContinuousOn G (Icc (-1) 1) :=
      IsInducing.subtypeVal.continuousOn_iff.2 (hgabs.prodMk hσ)
    have hGi : InjOn G (Icc (-1) 1) := by
      intro s hs t ht hst
      have he := congrArg Subtype.val hst
      simp only [G, Prod.mk.injEq] at he
      have hab : |s| = |t| := hgi (habs hs) (habs ht) he.1
      rcases abs_eq_abs.1 hab with h | h
      · exact h
      · by_contra hne
        have hs0 : s ≠ 0 := fun e => hne (by rw [e] at h; linarith)
        have hpo : 0 < φ (g |s|) := hgp _ ⟨abs_pos.2 hs0, (habs hs).2⟩
        have he2 := he.2
        simp only [σ, ← hab] at he2
        rcases lt_or_gt_of_ne hs0 with hneg | hps
        · rw [if_neg (not_le.2 hneg), if_pos (by linarith)] at he2
          linarith
        · rw [if_pos hps.le, if_neg (by linarith)] at he2
          linarith
    have himage : G '' Ioo (-1) 1 = (fun d : Double φ => d.1.1) ⁻¹' (g '' Ico 0 1) := by
      ext ⟨⟨z, μ⟩, hμ⟩
      constructor
      · rintro ⟨t, ht, he⟩
        exact ⟨|t|, ⟨abs_nonneg _, abs_lt.2 ⟨ht.1, ht.2⟩⟩, congrArg (fun d : Double φ => d.1.1) he⟩
      · rintro ⟨t, ht, he : g t = z⟩
        simp only at hμ
        by_cases hμ0 : 0 ≤ μ
        · refine ⟨t, ⟨by linarith [ht.1], ht.2⟩, Subtype.ext (Prod.ext ?_ ?_)⟩
          · simp [G, abs_of_nonneg ht.1, he]
          · simp [G, σ, ht.1, abs_of_nonneg ht.1, he, ← hμ, abs_of_nonneg hμ0]
        · have ht0 : 0 < t := ht.1.lt_of_ne fun e => by
            rw [← e, hg0] at he
            rw [← he, ← h0, abs_eq_zero] at hμ
            exact hμ0 hμ.ge
          refine ⟨-t, ⟨by linarith [ht.2], by linarith⟩, Subtype.ext (Prod.ext ?_ ?_)⟩
          · simp [G, abs_of_pos ht0, he]
          · simp [G, σ, not_le.2 ht0, abs_of_pos ht0, he, ← hμ, abs_of_neg (not_le.1 hμ0)]
    obtain ⟨G', hG', hrange⟩ := exists_arc hGc hGi
      (himage ▸ hgo.preimage (continuous_fst.comp continuous_subtype_val))
    refine ⟨G', hG', hrange ▸ himage ▸ ⟨0, ⟨le_rfl, one_pos⟩, hg0⟩⟩
  · obtain ⟨g, hgc, hgi, hg0, hgo, hgp⟩ := hZ.arc x hpos
    obtain ⟨σ, hσ, hτ⟩ : ∃ σ : ℝ, |σ| = 1 ∧ 0 < σ * τ := by
      simp only at hd
      rcases lt_trichotomy τ 0 with h | h | h
      · exact ⟨-1, by simp, by linarith⟩
      · rw [h, abs_zero] at hd
        exact absurd hd hpos.ne
      · exact ⟨1, by simp, by linarith⟩
    let G : ℝ → Double φ := fun t => ⟨(g t, σ * φ (g t)), by
      simp [abs_mul, hσ, abs_of_nonneg (hZ.nonneg _)]⟩
    have hGc : ContinuousOn G (Icc (-1) 1) := IsInducing.subtypeVal.continuousOn_iff.2
      (hgc.prodMk (continuousOn_const.mul (hZ.continuous.comp_continuousOn hgc)))
    have hGi : InjOn G (Icc (-1) 1) := fun s hs t ht hst =>
      hgi hs ht (congrArg (fun d : Double φ => d.1.1) hst)
    have hσσ : σ * σ = 1 := by rw [← abs_mul_abs_self σ, hσ, one_mul]
    have himage : G '' Ioo (-1) 1 =
        (fun d : Double φ => d.1.1) ⁻¹' (g '' Ioo (-1) 1) ∩ {d | 0 < σ * d.1.2} := by
      ext ⟨⟨z, μ⟩, hμ⟩
      constructor
      · rintro ⟨t, ht, he⟩
        refine ⟨⟨t, ht, congrArg (fun d : Double φ => d.1.1) he⟩, ?_⟩
        rw [← he]
        simp only [G, mem_ofPred_eq, ← mul_assoc, hσσ, one_mul]
        exact hgp t ht
      · rintro ⟨⟨t, ht, he : g t = z⟩, hs : 0 < σ * μ⟩
        refine ⟨t, ht, Subtype.ext (Prod.ext he ?_)⟩
        have : σ * μ = φ (g t) := by
          rw [he, ← abs_of_pos hs, abs_mul, hσ, one_mul]
          exact hμ
        simp only [G, ← this, ← mul_assoc, hσσ, one_mul]
    obtain ⟨G', hG', hrange⟩ := exists_arc hGc hGi (himage ▸
      (hgo.preimage (continuous_fst.comp continuous_subtype_val)).inter
        (isOpen_lt continuous_const (continuous_const.mul
          (continuous_snd.comp continuous_subtype_val))))
    exact ⟨G', hG', hrange ▸ himage ▸ ⟨⟨0, by norm_num, hg0⟩, hτ⟩⟩

variable [CompactSpace Z]

omit [T2Space Z] in
/-- The double of a compact space is compact. -/
private lemma compactSpace (hZ : OneManifoldBoundary φ) : CompactSpace (Double φ) := by
  obtain ⟨M, hM⟩ := (isCompact_range hZ.continuous).bddAbove
  refine isCompact_iff_compactSpace.1 ((isCompact_univ.prod (isCompact_Icc (a := -M)
    (b := M))).of_isClosed_subset (isClosed_eq continuous_snd.abs
      (hZ.continuous.comp continuous_fst)) fun d (hd : |d.2| = φ d.1) => ?_)
  exact ⟨mem_univ _, abs_le.1 (hd ▸ hM (mem_range_self _))⟩

/-- The point of the graph over `x`. -/
private def lift (hZ : OneManifoldBoundary φ) (x : Z) : Double φ :=
  ⟨(x, φ x), abs_of_nonneg (hZ.nonneg x)⟩

/-- Each component lies under one component of the double. -/
private lemma image_fst_component (hZ : OneManifoldBoundary φ) (x : Z) :
    (fun d : Double φ => d.1.1) '' connectedComponent (hZ.lift x) = connectedComponent x := by
  have := hZ.compactSpace
  have := hZ.hasArcs.locallyConnectedSpace
  have hp : Continuous fun d : Double φ => d.1.1 := continuous_fst.comp continuous_subtype_val
  set S := connectedComponent (hZ.lift x)
  let r : Double φ ≃ₜ Double φ :=
    { toFun := fun d => ⟨(d.1.1, -d.1.2), by simpa using d.2⟩
      invFun := fun d => ⟨(d.1.1, -d.1.2), by simpa using d.2⟩
      left_inv := fun d => by simp
      right_inv := fun d => by simp
      continuous_toFun := by fun_prop
      continuous_invFun := by fun_prop }
  have hq : IsQuotientMap fun d : Double φ => d.1.1 :=
    IsQuotientMap.of_surjective_continuous (fun z => ⟨hZ.lift z, rfl⟩) hp
  have hpre : (fun d : Double φ => d.1.1) ⁻¹' ((fun d : Double φ => d.1.1) '' S) = S ∪ r ⁻¹' S := by
    ext d
    constructor
    · rintro ⟨e, he, hed : e.1.1 = d.1.1⟩
      have habs : |e.1.2| = |d.1.2| := by rw [e.2, d.2, hed]
      rcases abs_eq_abs.1 habs with h | h
      · exact Or.inl (by rwa [← Subtype.ext (Prod.ext hed h)])
      · exact Or.inr (by
          rwa [show e = r d from Subtype.ext (Prod.ext hed h)] at he)
    · rintro (h | h)
      · exact ⟨d, h, rfl⟩
      · exact ⟨r d, h, rfl⟩
  have hclopen : IsClopen ((fun d : Double φ => d.1.1) '' S) := by
    rw [← hq.isClopen_preimage, hpre]
    exact isClopen_connectedComponent.union (isClopen_connectedComponent.preimage r.continuous)
  refine (IsPreconnected.subset_connectedComponent
    (isPreconnected_connectedComponent.image _ hp.continuousOn)
    ⟨hZ.lift x, mem_connectedComponent, rfl⟩).antisymm
    (hclopen.connectedComponent_subset ⟨hZ.lift x, mem_connectedComponent, rfl⟩)

/-- There are finitely many components. -/
theorem finite_components (hZ : OneManifoldBoundary φ) :
    (range (connectedComponent : Z → Set Z)).Finite := by
  have := hZ.compactSpace
  have := hZ.hasArcs.locallyConnectedSpace
  obtain ⟨s, hs⟩ := isCompact_univ.elim_finite_subcover
    (connectedComponent : Double φ → Set (Double φ)) (fun _ => isOpen_connectedComponent)
    fun d _ => mem_iUnion.2 ⟨d, mem_connectedComponent⟩
  refine (s.finite_toSet.image fun d => (fun d : Double φ => d.1.1) '' connectedComponent d).subset
    ?_
  rintro _ ⟨x, rfl⟩
  obtain ⟨d, hd, hxd⟩ := mem_iUnion₂.1 (hs (mem_univ (hZ.lift x)))
  refine ⟨d, hd, ?_⟩
  show (fun d : Double φ => d.1.1) '' connectedComponent d = _
  rw [connectedComponent_eq hxd, hZ.image_fst_component]

/-- **Classification of compact one-manifolds with boundary.** A component is an arc whose ends
are its only zeros, or a circle without zeros. -/
theorem arc_or_circle (hZ : OneManifoldBoundary φ) (x : Z) :
    (∃ e : Icc (0 : ℝ) 1 ≃ₜ connectedComponent x, ∀ t, φ (e t).1 = 0 ↔ t.1 = 0 ∨ t.1 = 1) ∨
      (Nonempty (connectedComponent x ≃ₜ Circle) ∧ ∀ y ∈ connectedComponent x, 0 < φ y) := by
  have := hZ.compactSpace
  obtain ⟨-, ⟨ψ⟩⟩ := hZ.hasArcs.connectedComponent_circle (hZ.lift x)
  have himage := hZ.image_fst_component x
  set S := connectedComponent (hZ.lift x)
  have hp : Continuous fun d : Double φ => d.1.1 := continuous_fst.comp continuous_subtype_val
  have hτ : Continuous fun d : Double φ => d.1.2 := continuous_snd.comp continuous_subtype_val
  have hSc : CompactSpace S := isCompact_iff_compactSpace.1 isClosed_connectedComponent.isCompact
  have : CompactSpace (connectedComponent x) :=
    isCompact_iff_compactSpace.1 isClosed_connectedComponent.isCompact
  let pr : S → connectedComponent x := fun d => ⟨d.1.1.1, himage ▸ mem_image_of_mem _ d.2⟩
  have hπc : Continuous pr := (hp.comp continuous_subtype_val).subtype_mk _
  by_cases h0 : ∃ d ∈ S, d.1.2 = 0
  swap
  · push Not at h0
    refine Or.inr ⟨?_, fun y hy => ?_⟩
    · have hpos : ∀ d ∈ S, 0 < d.1.2 := by
        intro d hd
        by_contra hneg
        obtain ⟨e, he, he0⟩ :=
          (isPreconnected_connectedComponent (x := hZ.lift x)).intermediate_value
          hd mem_connectedComponent hτ.continuousOn ⟨not_lt.1 hneg, hZ.nonneg x⟩
        exact h0 e he he0
      have hbij : Function.Bijective pr := by
        refine ⟨fun d e hde => ?_, fun y => ?_⟩
        · have h1 : d.1.1.1 = e.1.1.1 := congrArg Subtype.val hde
          have h2 : |d.1.1.2| = |e.1.1.2| := by rw [d.1.2, e.1.2, h1]
          rw [abs_of_pos (hpos _ d.2), abs_of_pos (hpos _ e.2)] at h2
          exact Subtype.ext (Subtype.ext (Prod.ext h1 h2))
        · obtain ⟨d, hd, hdy⟩ := himage.ge y.2
          exact ⟨⟨d, hd⟩, Subtype.ext hdy⟩
      exact ⟨(hπc.homeoOfEquivCompactToT2 (f := Equiv.ofBijective pr hbij)).symm.trans ψ⟩
    · obtain ⟨d, hd, rfl⟩ := himage.ge hy
      exact (hZ.nonneg _).lt_of_ne fun e => h0 d hd (abs_eq_zero.1 (d.2.trans e.symm))
  · left
    obtain ⟨d₀, hd₀, hd₀0⟩ := h0
    let r : Double φ → Double φ := fun d => ⟨(d.1.1, -d.1.2), by simpa using d.2⟩
    have hr : Continuous r := by fun_prop
    have hfix : r d₀ = d₀ := Subtype.ext (Prod.ext rfl (by simp [r, hd₀0]))
    -- the mirror image of the component is the component
    have hsym : r '' S ⊆ S :=
      ((isPreconnected_connectedComponent.image r hr.continuousOn).subset_connectedComponent
        ⟨d₀, hd₀, hfix⟩).trans_eq (connectedComponent_eq hd₀).symm
    -- next to each zero there are points of the negative side
    have hnear : ∀ d : S, d.1.1.2 = 0 → d ∈ closure {e : S | e.1.1.2 < 0} := by
      intro d hd
      have hx : φ d.1.1.1 = 0 := by rw [← d.1.2, hd, abs_zero]
      obtain ⟨g, hgc, -, hg0, -, hgp⟩ := hZ.halfArc _ hx
      have hlift : hZ.lift (g 0) = d.1 := Subtype.ext (Prod.ext hg0 (by simp [lift, hg0, hx, hd]))
      have hlc : ContinuousOn (fun t => hZ.lift (g t)) (Icc 0 1) :=
        IsInducing.subtypeVal.continuousOn_iff.2 (hgc.prodMk (hZ.continuous.comp_continuousOn hgc))
      have hS : (fun t => hZ.lift (g t)) '' Icc 0 1 ⊆ S :=
        ((isPreconnected_Icc.image _ hlc).subset_connectedComponent
          ⟨0, left_mem_Icc.2 zero_le_one, hlift⟩).trans_eq (connectedComponent_eq d.2).symm
      rw [closure_subtype]
      refine closure_mono (s := r '' ((fun t => hZ.lift (g t)) '' Ioc 0 1)) ?_ ?_
      · rintro _ ⟨_, ⟨t, ht, rfl⟩, rfl⟩
        exact ⟨⟨_, hsym (mem_image_of_mem r (hS (mem_image_of_mem _ (Ioc_subset_Icc_self ht))))⟩,
          neg_lt_zero.2 (hgp t ht), rfl⟩
      · have h1 : hZ.lift (g 0) ∈ closure ((fun t => hZ.lift (g t)) '' Ioc 0 1) := by
          refine ((hlc 0 (left_mem_Icc.2 zero_le_one)).mono Ioc_subset_Icc_self).mem_closure_image
            ?_
          rw [closure_Ioc zero_ne_one]
          exact left_mem_Icc.2 zero_le_one
        have h2 := mem_closure_image hr.continuousAt h1
        rwa [hlift, show r d.1 = d.1 from Subtype.ext (Prod.ext rfl (by simp [r, hd]))] at h2
    obtain ⟨w, hw⟩ : {e : S | e.1.1.2 < 0}.Nonempty :=
      closure_nonempty_iff.1 ⟨_, hnear ⟨d₀, hd₀⟩ hd₀0⟩
    obtain ⟨θ, hθ⟩ : ∃ θ, Circle.exp θ = ψ w := ⟨_, Circle.exp_arg _⟩
    let q : ℝ → S := fun t => ψ.symm (Circle.exp t)
    have hqc : Continuous q := ψ.symm.continuous.comp Circle.exp.continuous
    have hqend : q θ = w ∧ q (θ + 2 * π) = w := by
      simp [q, Circle.exp_add, hθ]
    have hqi : InjOn q (Ioo θ (θ + 2 * π)) := fun s hs t ht hst => by
      obtain ⟨m, hm⟩ := Circle.exp_eq_exp.1 (ψ.symm.injective hst)
      have h1 : ((m : ℝ)) * (2 * π) < 1 * (2 * π) := by linarith [hs.2, ht.1]
      have h2 : (-1 : ℝ) * (2 * π) < (m : ℝ) * (2 * π) := by linarith [hs.1, ht.2]
      have h1' : (m : ℝ) < 1 := lt_of_mul_lt_mul_right h1 (by positivity)
      have h2' : (-1 : ℝ) < m := lt_of_mul_lt_mul_right h2 (by positivity)
      obtain rfl : m = 0 := by
        norm_cast at h1' h2'
        omega
      simpa using hm
    have hqo : IsOpenMap q := ψ.symm.isOpenMap.comp isLocalHomeomorph_circleExp.isOpenMap
    have hsurj : ∀ d : S, d ≠ w → ∃ t ∈ Ioo θ (θ + 2 * π), q t = d := by
      intro d hd
      obtain ⟨t, ht, hte⟩ : ∃ t ∈ Ico θ (θ + 2 * π), q t = d := by
        refine ⟨toIcoMod Real.two_pi_pos θ (Complex.arg (ψ d)), toIcoMod_mem_Ico _ _ _, ?_⟩
        simp only [q]
        rw [← self_sub_toIcoDiv_zsmul, Circle.periodic_exp.sub_zsmul_eq, Circle.exp_arg,
          ψ.symm_apply_apply]
      exact ⟨t, ⟨ht.1.lt_of_ne fun e => hd (by rw [← hte, ← e, hqend.1]), ht.2⟩, hte⟩
    -- the upper half of the component
    set A : Set S := {d | 0 ≤ d.1.1.2}
    have hAc : IsClosed A := isClosed_le continuous_const (hτ.comp continuous_subtype_val)
    have hbij : BijOn pr A univ := by
      refine ⟨mapsTo_univ _ _, fun d hd e he hde => ?_, fun y _ => ?_⟩
      · have h1 : d.1.1.1 = e.1.1.1 := congrArg Subtype.val hde
        have h2 : |d.1.1.2| = |e.1.1.2| := by rw [d.1.2, e.1.2, h1]
        rw [abs_of_nonneg hd, abs_of_nonneg he] at h2
        exact Subtype.ext (Subtype.ext (Prod.ext h1 h2))
      · obtain ⟨d, hd, hdy⟩ := himage.ge y.2
        by_cases hd' : 0 ≤ d.1.2
        · exact ⟨⟨d, hd⟩, hd', Subtype.ext hdy⟩
        · exact ⟨⟨r d, hsym (mem_image_of_mem r hd)⟩, show (0 : ℝ) ≤ -d.1.2 by linarith,
            Subtype.ext hdy⟩
    have : CompactSpace A := isCompact_iff_compactSpace.1 hAc.isCompact
    have hAbij : Function.Bijective fun d : A => pr d.1 :=
      ⟨fun d e h => Subtype.ext (hbij.injOn d.2 e.2 h), fun y =>
        let ⟨d, hd, hdy⟩ := hbij.surjOn (mem_univ y); ⟨⟨d, hd⟩, hdy⟩⟩
    let eA : A ≃ₜ connectedComponent x := (hπc.comp continuous_subtype_val).homeoOfEquivCompactToT2
      (f := Equiv.ofBijective _ hAbij)
    have : ConnectedSpace (connectedComponent x) :=
      isConnected_iff_connectedSpace.1 isConnected_connectedComponent
    have hAconn : IsConnected A := by
      have := eA.symm.surjective.connectedSpace eA.symm.continuous
      exact isConnected_iff_connectedSpace.2 this
    -- the parameters of the upper half form a segment
    set P : Set ℝ := Icc θ (θ + 2 * π) ∩ q ⁻¹' A
    have hwA : w ∉ A := fun h => absurd (show (0 : ℝ) ≤ w.1.1.2 from h) (not_le.2 hw)
    have hPJ : P ⊆ Ioo θ (θ + 2 * π) := fun t ht =>
      ⟨ht.1.1.lt_of_ne fun e => hwA (hqend.1 ▸ e ▸ ht.2),
        ht.1.2.lt_of_ne fun e => hwA (hqend.2 ▸ e ▸ ht.2)⟩
    have hPq : q '' P = A := by
      refine (image_subset_iff.2 fun t ht => ht.2).antisymm fun d hd => ?_
      obtain ⟨t, ht, rfl⟩ := hsurj d fun e => hwA (e ▸ hd)
      exact ⟨t, ⟨Ioo_subset_Icc_self ht, hd⟩, rfl⟩
    have hPconn : IsConnected P := by
      obtain ⟨d, hd⟩ := hAconn.nonempty
      obtain ⟨t, ht, -⟩ := hPq.ge hd
      refine ⟨⟨t, ht⟩, ?_⟩
      have h := hAconn.isPreconnected.preimage_of_isOpenMap
        (f := fun t : Ioo θ (θ + 2 * π) => q t) (fun s t h => Subtype.ext (hqi s.2 t.2 h))
        (hqo.comp isOpen_Ioo.isOpenMap_subtype_val) fun d hd => by
          obtain ⟨t, ht, rfl⟩ := hsurj d fun e => hwA (e ▸ hd)
          exact ⟨⟨t, ht⟩, rfl⟩
      convert h.image _ continuous_subtype_val.continuousOn using 1
      ext t
      exact ⟨fun ht => ⟨⟨t, hPJ ht⟩, ht.2, rfl⟩,
        fun ⟨s, hs, hst⟩ => hst ▸ ⟨Ioo_subset_Icc_self s.2, hs⟩⟩
    have hPc : IsCompact P := isCompact_Icc.inter_right (hAc.preimage hqc)
    have hPab := eq_Icc_of_connected_compact hPconn hPc
    set a := sInf P
    set b := sSup P
    have hab : a ≤ b := by
      obtain ⟨t, ht⟩ := hPconn.nonempty
      rw [hPab] at ht
      exact ht.1.trans ht.2
    -- exactly the ends of this segment go to zeros
    have hzero : ∀ t ∈ P, ((q t).1.1.2 = 0 ↔ t = a ∨ t = b) := by
      intro t ht
      have htJ := hPJ ht
      constructor
      · intro h
        by_contra hne
        rw [not_or] at hne
        have hti : t ∈ Ioo a b := by
          rw [hPab] at ht
          exact ⟨ht.1.lt_of_ne (Ne.symm hne.1), ht.2.lt_of_ne hne.2⟩
        obtain ⟨e, ⟨s, hs, hse⟩, he⟩ := mem_closure_iff.1 (hnear _ h) _ (hqo _ isOpen_Ioo)
          (mem_image_of_mem q hti)
        have : e ∈ A := hPq ▸ hse ▸ mem_image_of_mem q (hPab.ge (Ioo_subset_Icc_self hs))
        exact absurd (show (0 : ℝ) ≤ e.1.1.2 from this) (not_le.2 he)
      · intro h
        refine le_antisymm ?_ ht.2
        by_contra hpos
        push Not at hpos
        obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.1
          (((isOpen_lt continuous_const (hτ.comp (continuous_subtype_val.comp hqc))).inter
            isOpen_Ioo).mem_nhds (show t ∈ {u | 0 < (q u).1.1.2} ∩ Ioo θ (θ + 2 * π) from
              ⟨hpos, htJ⟩))
        have hin : ∀ u, |u - t| < ε → u ∈ Icc a b := fun u hu => hPab ▸
          ⟨Ioo_subset_Icc_self (hball (show dist u t < ε from hu)).2,
            show (0 : ℝ) ≤ (q u).1.1.2 from le_of_lt (hball (show dist u t < ε from hu)).1⟩
        rcases h with rfl | rfl
        · linarith [(hin (a - ε / 2) (by rw [abs_of_neg] <;> linarith)).1]
        · linarith [(hin (b + ε / 2) (by rw [abs_of_pos] <;> linarith)).2]
    have hlt : a < b := by
      refine hab.lt_of_ne fun e => ?_
      -- else the component would be one zero, but arcs leave the zeros
      have ha : a ∈ P := hPab ▸ left_mem_Icc.2 hab
      have ha0 := (hzero a ha).2 (Or.inl rfl)
      obtain ⟨g, hgc, -, hg0, -, hgp⟩ := hZ.halfArc (pr (q a)).1
        (show φ (q a).1.1.1 = 0 by rw [← (q a).1.2, ha0, abs_zero])
      have hg1 : g 1 ∈ connectedComponent x :=
        ((isPreconnected_Icc.image g hgc).subset_connectedComponent
          ⟨0, left_mem_Icc.2 zero_le_one, hg0⟩).trans_eq (connectedComponent_eq (pr (q a)).2).symm
          (mem_image_of_mem g (right_mem_Icc.2 zero_le_one))
      obtain ⟨d, hd, hdy⟩ := hbij.surjOn (mem_univ ⟨g 1, hg1⟩)
      obtain ⟨t, ht, rfl⟩ := hPq.ge hd
      rw [hPab, ← e, Icc_self, mem_singleton_iff] at ht
      have : φ (g 1) = 0 := by
        have e1 : (q t).1.1.1 = g 1 := congrArg Subtype.val hdy
        rw [← e1, ht]
        show φ (q a).1.1.1 = 0
        rw [← (q a).1.2, ha0, abs_zero]
      linarith [hgp 1 ⟨one_pos, le_rfl⟩]
    have hline : ∀ t ∈ Icc (0 : ℝ) 1, a + t * (b - a) ∈ P := fun t ht => hPab ▸
      ⟨by nlinarith [ht.1], by nlinarith [ht.2]⟩
    let F : Icc (0 : ℝ) 1 → connectedComponent x := fun t => pr (q (a + t.1 * (b - a)))
    have hFc : Continuous F := hπc.comp (hqc.comp (by fun_prop))
    have hFb : Function.Bijective F := by
      refine ⟨fun s t h => ?_, fun y => ?_⟩
      · have := hqi (hPJ (hline _ s.2)) (hPJ (hline _ t.2))
          (hbij.injOn (hline _ s.2).2 (hline _ t.2).2 h)
        exact Subtype.ext (mul_right_cancel₀ (sub_ne_zero.2 hlt.ne') (add_left_cancel this))
      · obtain ⟨d, hd, rfl⟩ := hbij.surjOn (mem_univ y)
        obtain ⟨t, ht, rfl⟩ := hPq.ge hd
        rw [hPab] at ht
        refine ⟨⟨(t - a) / (b - a), div_nonneg (by linarith [ht.1]) (by linarith),
          (div_le_one (by linarith)).2 (by linarith [ht.2])⟩, ?_⟩
        simp [F, div_mul_cancel₀ _ (sub_ne_zero.2 hlt.ne')]
    refine ⟨hFc.homeoOfEquivCompactToT2 (f := Equiv.ofBijective F hFb), fun t => ?_⟩
    have key := hzero _ (hline _ t.2)
    show φ (q (a + t.1 * (b - a))).1.1.1 = 0 ↔ _
    rw [← (q _).1.2, abs_eq_zero, key]
    constructor
    · rintro (h | h)
      · exact Or.inl (by simpa [sub_ne_zero.2 hlt.ne'] using h)
      · exact Or.inr (mul_right_cancel₀ (sub_ne_zero.2 hlt.ne')
          (show t.1 * (b - a) = 1 * (b - a) by linarith))
    · rintro (h | h) <;> simp [h]

end OneManifoldBoundary

end Canon
