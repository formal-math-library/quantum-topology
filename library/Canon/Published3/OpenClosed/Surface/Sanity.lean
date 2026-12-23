/-
Tests for the invariants of the morphisms of 2Cob^ext.
-/
import Canon.Lemmas.Links3.OpenClosed.Surfaces
import Canon.Lemmas.Surface.TypeComponents
import Canon.Lemmas.Topology.UnitInterval
import Canon.Published3.OpenClosed.Surface
import Canon.Surface.Basic.Witnesses.TypeUnique

/-!
# Tests for the invariants of open-closed cobordisms

* The strip, the identity of the interval, has genus zero and no window, and its open boundary
  permutation exchanges the two intervals.
* The annulus whose black boundary is one circle has one window.
* On the boundary of the merging strip the interval of the target comes before the second interval
  of the source, and this before the first one.
* Equivalent cobordisms have the same invariants.
-/

namespace Published3.OpenClosed

open CategoryTheory Set CompactOrientedCurve OpenClosedBordism OpenClosedTFT.MarkedSurface
open scoped Manifold ContDiff

/-- An annulus with a black boundary circle and a window has Euler characteristic zero. -/
theorem eulerChar_connected_annulus :
    (OpenClosedInvariants.connected (Fin 1) (1 : Equiv.Perm (Fin 0)) 1 0).eulerChar () = 0 := by
  simp [OpenClosedInvariants.eulerChar, OpenClosedInvariants.boundaryCount,
    OpenClosedInvariants.connected]

/-- A torus with two windows has Euler characteristic `-2`. -/
theorem eulerChar_connected_torus :
    (OpenClosedInvariants.connected (Fin 0) (1 : Equiv.Perm (Fin 0)) 2 1).eulerChar () = -2 := by
  simp [OpenClosedInvariants.eulerChar, OpenClosedInvariants.boundaryCount,
    OpenClosedInvariants.connected]

/-- A surface of type `(g, k)` has genus `g`. -/
theorem borderedGenus_eq_of_isOfType {M : Type*} [TopologicalSpace M] {g k : ℕ}
    (h : Surface.IsOfType M g k 0) : Surface.borderedGenus M = g := by
  have hset : {g' | ∃ k', Surface.IsOfType M g' k' 0} = {g} := by
    ext g'
    constructor
    · rintro ⟨k', h'⟩
      exact (h'.type_unique h).1
    · rintro rfl
      exact ⟨k, h⟩
  rw [Surface.borderedGenus, hset, csInf_singleton]

/-- The invariants of a connected cobordism of type `(g, k)`. -/
theorem hasInvariants_connected {v w : OpenClosedWord} {W : OpenClosedBordism v.toCurve w.toCurve}
    [ConnectedSpace W.carrier] {g k : ℕ} (hg : Surface.IsOfType W.carrier g k 0)
    {σ : Equiv.Perm (Intervals v ⊕ Intervals w)}
    (hσ : ∀ i, intervalMap W (σ i) 0 ∈ connectedComponentIn W.freeBoundary (intervalMap W i 1)) :
    HasInvariants W (.connected _ σ (windows W).ncard g) := by
  have huniq : ∀ p : W.carrier, connectedComponent p = univ := fun p =>
    PreconnectedSpace.connectedComponent_eq_univ p
  have : Unique (ConnectedComponents W.carrier) :=
    { default := ConnectedComponents.mk (Classical.arbitrary _)
      uniq := fun c => by
        obtain ⟨p, rfl⟩ := ConnectedComponents.surjective_coe c
        exact ConnectedComponents.coe_eq_coe.2 ((huniq _).trans (huniq _).symm) }
  refine ⟨hσ, Equiv.ofUnique _ Unit, fun _ _ => rfl, fun _ _ => rfl, fun p => ⟨?_, ?_⟩⟩
  · rw [huniq p]
    simp only [subset_univ, and_true, ofPred_mem_eq]
    rfl
  · exact borderedGenus_eq_of_isOfType ((Surface.isOfType_connectedComponent_iff p).2 hg)

/-- The strip has no window: the two components of its free boundary are segments. -/
theorem windows_strip : windows strip = ∅ := by
  refine eq_empty_of_forall_notMem fun C ⟨⟨p, hp, hC⟩, ⟨f⟩⟩ => ?_
  have hp' : p.2 ∈ (𝓡∂ 1).boundary OpenClosedWord.interval.toCurve.carrier := by
    rw [cylinder_freeBoundary] at hp
    exact hp.2
  have h : C = range fun s : Icc (0 : ℝ) 1 => ((s, p.2) : strip.carrier) :=
    hC.trans (connectedComponentIn_strip hp')
  exact not_nonempty_homeomorph_circle_unitInterval
    ⟨f.symm.trans ((Homeomorph.setCongr h).trans (isEmbedding_prodMkLeft p.2).toHomeomorph.symm)⟩

/-- The open boundary permutation of the strip exchanges its two intervals. -/
theorem isBoundaryPermutation_strip : IsBoundaryPermutation strip (Equiv.sumComm _ _) := by
  rintro (⟨⟨i, hi⟩, h⟩ | ⟨⟨i, hi⟩, h⟩)
  · obtain rfl : i = 0 := by simpa [OpenClosedWord.interval] using hi
    have h1 : intervalMap strip (Sum.inr ⟨⟨0, hi⟩, h⟩) 0 = (1, pt 0) := cylinder_outEnd _
    have h2 : intervalMap strip (Sum.inl ⟨⟨0, hi⟩, h⟩) 1 = (0, pt (unitInterval.symm 1)) :=
      cylinder_inEnd _
    rw [unitInterval.symm_one] at h2
    rw [h2, connectedComponentIn_strip (boundary_interval ▸ Or.inl rfl)]
    exact ⟨1, h1.symm⟩
  · obtain rfl : i = 0 := by simpa [OpenClosedWord.interval] using hi
    have h1 : intervalMap strip (Sum.inl ⟨⟨0, hi⟩, h⟩) 0 = (0, pt (unitInterval.symm 0)) :=
      cylinder_inEnd _
    have h2 : intervalMap strip (Sum.inr ⟨⟨0, hi⟩, h⟩) 1 = (1, pt 1) := cylinder_outEnd _
    rw [unitInterval.symm_zero] at h1
    rw [h2, connectedComponentIn_strip (boundary_interval ▸ Or.inr rfl)]
    exact ⟨0, h1.symm⟩

/-- The strip has genus zero and no window. -/
theorem hasInvariants_strip : HasInvariants strip (.connected _ (Equiv.sumComm _ _) 0 0) := by
  have : ConnectedSpace strip.carrier := isOfType_strip.connectedSpace
  have h := hasInvariants_connected isOfType_strip isBoundaryPermutation_strip
  rwa [windows_strip, ncard_empty] at h

/-- The annulus whose black boundary is one circle has one window. -/
theorem windows_windowedCap :
    (windows (v := .circle) (w := ⟨[]⟩) windowedCap).ncard = 1 := by
  let X := OpenClosedWord.circle.toCurve
  have e : Circle ≃ₜ X.carrier := (Manifold.OverHalfSpace.diffeomorph 1 Circle ⊤).toHomeomorph.trans
    (Homeomorph.sumEmpty (X := Manifold.OverHalfSpace 1 Circle) (Y := Empty)).symm
  have e' : X.carrier ≃ₜ windowedCap.freeBoundary :=
    (isEmbedding_prodMkRight (1 : Icc (0 : ℝ) 1)).toHomeomorph.trans
      (Homeomorph.setCongr freeBoundary_windowedCap.symm)
  have hc : IsPreconnected windowedCap.freeBoundary := by
    have : ConnectedSpace X.carrier := e.surjective.connectedSpace e.continuous
    rw [freeBoundary_windowedCap]
    exact isPreconnected_range (by fun_prop)
  have h : windows (v := .circle) (w := ⟨[]⟩) windowedCap = {windowedCap.freeBoundary} := by
    ext C
    constructor
    · rintro ⟨⟨p, hp, rfl⟩, -⟩
      exact hc.connectedComponentIn hp
    · rintro rfl
      have hp : ((1, e 1) : windowedCap.carrier) ∈ windowedCap.freeBoundary := by
        rw [freeBoundary_windowedCap]
        exact ⟨_, rfl⟩
      exact ⟨⟨_, hp, (hc.connectedComponentIn hp).symm⟩, ⟨(e.trans e').symm⟩⟩
  rw [h, ncard_singleton]

/-- The annulus whose black boundary is one circle has genus zero and one window. -/
theorem hasInvariants_windowedCap :
    HasInvariants (v := .circle) (w := ⟨[]⟩) windowedCap (.connected _ 1 1 0) := by
  have : ConnectedSpace windowedCap.carrier := isOfType_windowedCap.connectedSpace
  have h := hasInvariants_connected (v := .circle) (w := ⟨[]⟩) (W := windowedCap)
    isOfType_windowedCap (σ := 1) ?_
  · rwa [windows_windowedCap] at h
  · rintro (⟨⟨i, hi⟩, h⟩ | ⟨⟨i, hi⟩, h⟩)
    · obtain rfl : i = 0 := by simpa [OpenClosedWord.circle] using hi
      exact absurd h (by simp [OpenClosedWord.circle])
    · exact absurd hi (Nat.not_lt_zero i)

/-- Equivalent cobordisms have the same invariants. -/
theorem HasInvariants.of_equiv {v w : OpenClosedWord} {W W' : OpenClosedBordism v.toCurve w.toCurve}
    {S : OpenClosedInvariants (Circles v ⊕ Circles w) (Intervals v ⊕ Intervals w)}
    (h : W.Equiv W') (hW : HasInvariants W S) : HasInvariants W' S := by
  obtain ⟨ψ, -, hin, hout⟩ := h
  obtain ⟨hn, e, he1, he2, he3⟩ := hW
  have hc : ∀ i x, circleMap W' i x = ψ (circleMap W i x) := by
    rintro (i | i) x
    exacts [(hin _).symm, (hout _).symm]
  have hi : ∀ i t, intervalMap W' i t = ψ (intervalMap W i t) := by
    rintro (i | i) t
    exacts [(hin _).symm, (hout _).symm]
  let h : W.carrier ≃ₜ W'.carrier := ψ.toHomeomorph
  have hF : h '' W.freeBoundary = W'.freeBoundary := by
    have h1 : h '' Manifold.quarterPlane.boundary W.carrier =
        Manifold.quarterPlane.boundary W'.carrier := by
      rw [← ψ.preimage_boundary (n := ∞) (by simp)]
      exact h.image_preimage _
    have h2 : h '' (W.inEnd '' (𝓡∂ 1).interior v.toCurve.carrier) =
        W'.inEnd '' (𝓡∂ 1).interior v.toCurve.carrier := by
      rw [image_image]
      exact image_congr fun x _ => hin x
    have h3 : h '' (W.outEnd '' (𝓡∂ 1).interior w.toCurve.carrier) =
        W'.outEnd '' (𝓡∂ 1).interior w.toCurve.carrier := by
      rw [image_image]
      exact image_congr fun x _ => hout x
    rw [OpenClosedBordism.freeBoundary, OpenClosedBordism.freeBoundary, image_sdiff h.injective,
      image_union, h1, h2, h3]
  have hk : ∀ p ∈ W.freeBoundary, connectedComponentIn W'.freeBoundary (h p) =
      h '' connectedComponentIn W.freeBoundary p := fun p hp => by
    rw [h.image_connectedComponentIn hp, hF]
  have hC : ∀ p, connectedComponent (h p) = h '' connectedComponent p := fun p => by
    rw [← connectedComponentIn_univ, ← connectedComponentIn_univ,
      h.image_connectedComponentIn (mem_univ p), image_univ, h.range_coe]
  let E : ConnectedComponents W.carrier ≃ ConnectedComponents W'.carrier :=
    (h.isQuotientMap.isCoinducing.connectedComponentsHomeomorph fun y => by
      rw [← h.image_symm, image_singleton]
      exact isConnected_singleton).toEquiv
  have hE : ∀ p, E.symm (.mk (h p)) = .mk p := fun p => E.injective (E.apply_symm_apply _)
  have hwin : windows W' = image h '' windows W := by
    ext C
    constructor
    · rintro ⟨⟨q, hq, rfl⟩, ⟨f⟩⟩
      obtain ⟨p, hp, rfl⟩ := hF ▸ hq
      exact ⟨connectedComponentIn W.freeBoundary p,
        ⟨⟨p, hp, rfl⟩, ⟨((h.image _).trans (Homeomorph.setCongr (hk p hp).symm)).trans f⟩⟩,
        (hk p hp).symm⟩
    · rintro ⟨_, ⟨⟨p, hp, rfl⟩, ⟨f⟩⟩, rfl⟩
      exact ⟨⟨h p, hF ▸ mem_image_of_mem h hp, (hk p hp).symm⟩, ⟨(h.image _).symm.trans f⟩⟩
  refine ⟨fun i => ?_, E.symm.trans e, fun i x => ?_, fun i t => ?_, fun q => ?_⟩
  · rw [hi, hi]
    have hp : intervalMap W i 1 ∈ W.freeBoundary :=
      connectedComponentIn_nonempty_iff.1 ⟨_, hn i⟩
    exact (hk _ hp).symm ▸ mem_image_of_mem h (hn i)
  · rw [hc, Equiv.trans_apply]
    exact (congrArg e (hE _)).trans (he1 i x)
  · rw [hi, Equiv.trans_apply]
    exact (congrArg e (hE _)).trans (he2 i t)
  · obtain ⟨p, rfl⟩ := h.surjective q
    rw [Equiv.trans_apply, hE, ← (he3 p).1, ← (he3 p).2, hC]
    refine ⟨?_, borderedGenus_congr (h.image _).symm⟩
    rw [← ncard_image_of_injective {C | C ∈ windows W ∧ C ⊆ connectedComponent p}
      h.injective.image_injective]
    congr 1
    ext C
    rw [hwin]
    constructor
    · rintro ⟨⟨C, hCW, rfl⟩, hCp⟩
      exact ⟨C, ⟨hCW, (image_subset_image_iff h.injective).1 hCp⟩, rfl⟩
    · rintro ⟨C, ⟨hCW, hCp⟩, rfl⟩
      exact ⟨⟨C, hCW, rfl⟩, image_mono hCp⟩

/-- The two intervals of the strip lie on the same boundary circle: its open boundary permutation is
not the identity. -/
theorem not_isBoundaryPermutation_strip_one : ¬ IsBoundaryPermutation strip 1 := by
  intro h
  have h1 := h (Sum.inl ⟨⟨0, Nat.one_pos⟩, rfl⟩)
  have e0 : intervalMap strip (Sum.inl ⟨⟨0, Nat.one_pos⟩, rfl⟩) 0 = (0, pt (unitInterval.symm 0)) :=
    cylinder_inEnd _
  have e1 : intervalMap strip (Sum.inl ⟨⟨0, Nat.one_pos⟩, rfl⟩) 1 = (0, pt (unitInterval.symm 1)) :=
    cylinder_inEnd _
  rw [unitInterval.symm_zero] at e0
  rw [unitInterval.symm_one] at e1
  rw [Equiv.Perm.one_apply, e0, e1,
    connectedComponentIn_strip (boundary_interval ▸ Or.inl rfl)] at h1
  obtain ⟨s, hs⟩ := h1
  exact zero_ne_one (α := Icc (0 : ℝ) 1) (Sum.inl_injective (congrArg Prod.snd hs))

/-- The strip does not have the invariants of a disc on which each of its intervals follows itself.
-/
theorem not_hasInvariants_strip : ¬ HasInvariants strip (.connected _ 1 0 0) :=
  fun h => not_isBoundaryPermutation_strip_one h.1

/-- A morphism has the invariants of any cobordism which represents it. -/
theorem homHasInvariants_iff {v w : OpenClosedWord} {f : v ⟶ w}
    {W : OpenClosedBordism v.toCurve w.toCurve} (h : OpenClosedWord.forget.map f = Hom.mk W)
    {S : OpenClosedInvariants (Circles v ⊕ Circles w) (Intervals v ⊕ Intervals w)} :
    HomHasInvariants f S ↔ HasInvariants W S := by
  refine ⟨fun ⟨W', h', hW'⟩ => ?_, fun hW => ⟨W, h, hW⟩⟩
  exact hW'.of_equiv (Quotient.exact (h'.symm.trans h))

/-- The identity of the interval in `2Cob^ext` has genus zero and no window, and its open boundary
permutation exchanges the two intervals. -/
theorem homHasInvariants_id :
    HomHasInvariants (𝟙 OpenClosedWord.interval) (.connected _ (Equiv.sumComm _ _) 0 0) :=
  (homHasInvariants_iff (W := strip) rfl).2 hasInvariants_strip

/-- The open boundary permutation of the identity of the interval is not the identity. -/
theorem not_homHasInvariants_id :
    ¬ HomHasInvariants (𝟙 OpenClosedWord.interval) (.connected _ 1 0 0) :=
  fun h => not_hasInvariants_strip ((homHasInvariants_iff (W := strip) rfl).1 h)

/-- The first interval of the source of the merging strip. -/
def first : Intervals ⟨[1, 1]⟩ ⊕ Intervals OpenClosedWord.interval := Sum.inl ⟨0, rfl⟩

/-- The second interval of the source of the merging strip. -/
def second : Intervals ⟨[1, 1]⟩ ⊕ Intervals OpenClosedWord.interval := Sum.inl ⟨1, rfl⟩

/-- The interval of the target of the merging strip. -/
def target : Intervals ⟨[1, 1]⟩ ⊕ Intervals OpenClosedWord.interval :=
  Sum.inr ⟨⟨0, Nat.one_pos⟩, rfl⟩

/-- These are all the intervals of the merging strip. -/
theorem forall_iff {p : Intervals ⟨[1, 1]⟩ ⊕ Intervals OpenClosedWord.interval → Prop} :
    (∀ i, p i) ↔ p first ∧ p second ∧ p target := by
  refine ⟨fun h => ⟨h _, h _, h _⟩, fun ⟨h1, h2, h3⟩ => ?_⟩
  rintro (⟨⟨i, hi⟩, h⟩ | ⟨⟨i, hi⟩, h⟩)
  · have hi' : i < 2 := hi
    interval_cases i
    exacts [h1, h2]
  · obtain rfl : i = 0 := by simpa [OpenClosedWord.interval] using hi
    exact h3

/-- The intervals of the merging strip follow each other on its boundary in the order target,
second, first. -/
theorem isBoundaryPermutation_mergeWord :
    IsBoundaryPermutation mergeWord (Equiv.swap first second * Equiv.swap first target) := by
  obtain ⟨ι, hι⟩ : ∃ ι, IsStandardMerge merge ι := Classical.choose_spec exists_isStandardMerge
  obtain ⟨he, hr, hl, hrt, hout⟩ := id hι
  have h12 : first ≠ second := by
    simp [first, second]
  have h13 : first ≠ target := Sum.inl_ne_inr
  have h23 : second ≠ target := Sum.inl_ne_inr
  have e1 : (Equiv.swap first second * Equiv.swap first target) first = target := by
    rw [Equiv.Perm.mul_apply, Equiv.swap_apply_left, Equiv.swap_apply_of_ne_of_ne h13.symm h23.symm]
  have e2 : (Equiv.swap first second * Equiv.swap first target) second = first := by
    rw [Equiv.Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne h12.symm h23, Equiv.swap_apply_right]
  have e3 : (Equiv.swap first second * Equiv.swap first target) target = second := by
    rw [Equiv.Perm.mul_apply, Equiv.swap_apply_right, Equiv.swap_apply_left]
  refine forall_iff.2 ⟨?_, ?_, ?_⟩
  · rw [e1]
    have p1 : ι (intervalMap mergeWord first 1) = Complex.I := by
      have h : ι (intervalMap mergeWord first 1) = _ := hl (unitInterval.symm 1)
      rw [h, unitInterval.symm_one]
      show ((0 : ℝ) : ℂ) + (1 + ((0 : ℝ) : ℂ)) * Complex.I = _
      simp
    have p2 : ι (intervalMap mergeWord target 0) = 1 := by
      have h : ι (intervalMap mergeWord target 0) = _ := hout (0 : Icc (0 : ℝ) 1)
      rw [h]
      show (1 : ℂ) + ((0 : ℝ) : ℂ) = _
      simp
    have hz : ∀ z ∈ segment ℝ (ι (intervalMap mergeWord first 1))
        (ι (intervalMap mergeWord target 0)),
        z.re + z.im = 1 ∧ 0 ≤ z.im ∧ z.im ≤ 1 := by
      rw [p1, p2, segment_eq_image]
      rintro _ ⟨θ, ⟨h0, h1⟩, rfl⟩
      simp
      refine ⟨?_, ?_⟩ <;> linarith
    refine mem_connectedComponentIn_mergeWord hι (-1 - Complex.I) ?_ ?_ ?_ ?_ ?_
    · intro z h
      obtain ⟨h1, h2, h3⟩ := hz z h
      refine hr.ge ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> linarith
    · intro z h t ht hmem
      obtain ⟨h1, h2, h3⟩ := hz z h
      have := (hr.le hmem).2.2.1
      simp at this
      linarith [ht.1]
    · intro t ht h
      have := (hz _ h).1
      simp at this
      linarith [ht.1]
    · intro t ht h
      have := (hz _ h).1
      simp at this
      linarith [ht.1]
    · intro t ht h
      have := (hz _ h).1
      simp at this
      linarith [ht.1]
  · rw [e2]
    have p1 : ι (intervalMap mergeWord second 1) = 2 + 2 * Complex.I := by
      have h : ι (intervalMap mergeWord second 1) = _ := hrt (unitInterval.symm 1)
      rw [h, unitInterval.symm_one]
      show 2 + ((0 : ℝ) : ℂ) + (2 - ((0 : ℝ) : ℂ)) * Complex.I = _
      simp
    have p2 : ι (intervalMap mergeWord first 0) = 1 + 2 * Complex.I := by
      have h : ι (intervalMap mergeWord first 0) = _ := hl (unitInterval.symm 0)
      rw [h, unitInterval.symm_zero]
      show ((1 : ℝ) : ℂ) + (1 + ((1 : ℝ) : ℂ)) * Complex.I = _
      norm_num
    have hz : ∀ z ∈ segment ℝ (ι (intervalMap mergeWord second 1))
        (ι (intervalMap mergeWord first 0)), z.im = 2 ∧ 1 ≤ z.re ∧ z.re ≤ 2 := by
      rw [p1, p2, segment_eq_image]
      rintro _ ⟨θ, ⟨h0, h1⟩, rfl⟩
      simp
      refine ⟨by ring, ?_, ?_⟩ <;> linarith
    refine mem_connectedComponentIn_mergeWord hι Complex.I ?_ ?_ ?_ ?_ ?_
    · intro z h
      obtain ⟨h1, h2, h3⟩ := hz z h
      refine hr.ge ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> linarith
    · intro z h t ht hmem
      obtain ⟨h1, h2, h3⟩ := hz z h
      have := (hr.le hmem).2.1
      simp at this
      linarith [ht.1]
    · intro t ht h
      have := (hz _ h).1
      simp at this
      linarith [ht.2]
    · intro t ht h
      have := (hz _ h).1
      simp at this
      linarith [ht.1]
    · intro t ht h
      have := (hz _ h).1
      simp at this
  · rw [e3]
    have p1 : ι (intervalMap mergeWord target 1) = 2 := by
      have h : ι (intervalMap mergeWord target 1) = _ := hout (1 : Icc (0 : ℝ) 1)
      rw [h]
      show (1 : ℂ) + ((1 : ℝ) : ℂ) = _
      norm_num
    have p2 : ι (intervalMap mergeWord second 0) = 3 + Complex.I := by
      have h : ι (intervalMap mergeWord second 0) = _ := hrt (unitInterval.symm 0)
      rw [h, unitInterval.symm_zero]
      show 2 + ((1 : ℝ) : ℂ) + (2 - ((1 : ℝ) : ℂ)) * Complex.I = _
      norm_num
    have hz : ∀ z ∈ segment ℝ (ι (intervalMap mergeWord target 1))
        (ι (intervalMap mergeWord second 0)), z.re - z.im = 2 ∧ 0 ≤ z.im ∧ z.im ≤ 1 := by
      rw [p1, p2, segment_eq_image]
      rintro _ ⟨θ, ⟨h0, h1⟩, rfl⟩
      simp
      refine ⟨by ring, ?_, ?_⟩ <;> linarith
    refine mem_connectedComponentIn_mergeWord hι (1 - Complex.I) ?_ ?_ ?_ ?_ ?_
    · intro z h
      obtain ⟨h1, h2, h3⟩ := hz z h
      refine hr.ge ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> linarith
    · intro z h t ht hmem
      obtain ⟨h1, h2, h3⟩ := hz z h
      have := (hr.le hmem).2.2.2.2.2
      simp at this
      linarith [ht.1]
    · intro t ht h
      have := (hz _ h).1
      simp at this
      linarith [ht.1]
    · intro t ht h
      have := (hz _ h).1
      simp at this
      linarith [ht.2]
    · intro t ht h
      have := (hz _ h).1
      simp at this
      linarith [ht.2]

end Published3.OpenClosed
