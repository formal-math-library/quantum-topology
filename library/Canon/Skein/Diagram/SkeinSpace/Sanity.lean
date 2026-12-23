/-
Tests for the maps between diagrams and framed links.
-/
import Canon.Lemmas.Diagram.MarkedImage
import Canon.Lemmas.FurtherNotions.Skein.HalfPlaneEight
import Canon.Lemmas.Skein.HalfFramed.Empty
import Canon.Lemmas.Skein.HalfFramed.Lift
import Canon.Lemmas.Skein.MarkedReidemeister.HardDirection
import Canon.Lemmas.SurfaceDiagram.Bracket
import Canon.Lemmas.SurfaceDiagram.HalfPlane
import Canon.Skein.Diagram.RealizationMap
import Canon.Skein.Diagram.SkeinSpace
import Canon.Skein.HalfFramed.Sanity

/-!
# Tests for the maps between diagrams and framed links

* The empty link is the blackboard-framed link of the empty diagram and of no other diagram, so
  a realization sends the empty diagram to the empty link.
* The marked corners of a figure eight on the half-plane decide the Tait number of its
  blackboard-framed link.
* For an oriented `I`-bundle there is exactly one realization; it is unique as soon as every basic
  diagram has a blackboard-framed link, and it is then independent of the chosen link.
* Numbers of half twists add up along composed steps and change their sign when read backwards.
* The twist factor: `(Ā³)² = -A³`; a blackboard link is sent to the diagram and one with a half
  twist to `Ā³` times it; twists act on classes in the skein module by the same factor.
* Every marked diagram with a framed link gives a blackboard-framed link of a link diagram; the
  diagram of a link class lies in the image of the projection; over the empty surface both maps
  exist.
-/

namespace Kauffman.SkeinSpaceSanity

open scoped Manifold ContDiff Topology

open Skein Skein.HalfSkeinModule

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [T2Space M] [ChartedSpace H M]
  [IsManifold I ∞ M]
  {F : Type*} [TopologicalSpace F] [T2Space F] [ChartedSpace (EuclideanHalfSpace 2) F]
  [IsManifold (𝓡∂ 2) ∞ F]
  {o : Manifold.Orientation I M} {p : M → F} {R : Type*} [CommRing R] {Ab : Rˣ}

/-- **Example.**  In an `I`-bundle the empty link is a blackboard-framed link of the empty
diagram. -/
theorem isBlackboardLink_empty {s : F → M}
    (hps : Manifold.IsIBundleWithZeroSection I (𝓡∂ 2) p s)
    (D : SurfaceDiagram (∅ : Set F)) (hD : D.carrier = ∅) :
    IsBlackboardLink o p D (∅ : HalfSkeinModule.Link I M) := by
  let P : Diagram.MarkedDiagram (𝓡∂ 2) F 0 :=
    { toFun := fun i => i.elim0
      finrank_eq_two' := by simp
      contMDiff' := fun i => i.elim0
      periodic' := fun i => i.elim0
      interior' := fun i => i.elim0
      mfderiv_ne_zero' := fun i => i.elim0
      transversal' := fun i => i.elim0
      no_triple' := fun i => i.elim0
      IsAhead := fun i => i.elim0
      isAhead_periodic' := fun i => i.elim0
      isAhead_crossing' := fun i => i.elim0 }
  refine ⟨0, P, by simp [hD], ?_, fun i => i.elim0, ⟨s, hps⟩, fun i => i.elim0,
    ⟨fun i => i.elim0, fun i => i.elim0, fun i => i.elim0, fun x => x.1.elim0, fun i => i.elim0⟩,
    ?_, fun i => i.elim0, fun i => i.elim0, fun i => i.elim0⟩
  · ext x
    simp only [Set.mem_ofPred_eq, IsEmpty.exists_iff, iff_false]
    intro hx
    obtain ⟨e, -, hxe, he0, himg, -⟩ := hx
    have : e x ∈ e '' (D.carrier ∩ e.source) := by
      rw [himg, he0]
      exact ⟨Or.inl rfl, he0 ▸ e.map_source hxe⟩
    simp [hD] at this
  · rw [Link.coe_empty]
    ext x
    simp only [bandSet, Set.mem_ofPred_eq, Set.mem_empty_iff_false, false_iff]
    rintro ⟨i, -⟩
    exact i.elim0

omit [T2Space F] in
/-- The curves of a diagram are the projection of the cores of each of its blackboard-framed
links: they lie in the projection of the link. -/
theorem carrier_subset_image {D : SurfaceDiagram (∅ : Set F)} {L : HalfSkeinModule.Link I M}
    (h : IsBlackboardLink o p D L) : D.carrier ⊆ p '' (L : Set M) := by
  obtain ⟨n, P, hc, -, -, -, b, -, hL, hcore, -⟩ := h
  rw [hc, hL]
  rintro x ⟨-, ⟨i, rfl⟩, t, rfl⟩
  exact ⟨b i (t, 0), ⟨i, t, 0, by simp, rfl⟩, hcore i t⟩

omit [T2Space F] in
/-- **Non-example.**  The empty link is a blackboard-framed link of no non-empty diagram. -/
theorem not_isBlackboardLink_of_nonempty {D : SurfaceDiagram (∅ : Set F)}
    (hD : D.carrier.Nonempty) : ¬ IsBlackboardLink o p D (∅ : HalfSkeinModule.Link I M) := by
  intro h
  obtain ⟨x, hx⟩ := hD
  obtain ⟨y, hy, -⟩ := carrier_subset_image h hx
  rw [Link.coe_empty] at hy
  exact hy

/-- **Examples.**  A framed link of a marked diagram is a blackboard-framed link of a link
diagram on the same curves. -/
theorem exists_isBlackboardLink_of_isRealization {n : ℕ} (P : Diagram.MarkedDiagram (𝓡∂ 2) F n)
    (L : HalfSkeinModule.Link I M) (h : P.IsRealization o p (L : Set M)) :
    ∃ D : SurfaceDiagram (∅ : Set F),
      D.carrier = (⋃ k, Set.range (P k)) ∧ IsBlackboardLink o p D L := by
  obtain ⟨D, hc, hx, hm⟩ := P.exists_surfaceDiagram ∅
  exact ⟨D, hc, n, P, hc, hx, hm, h⟩

open FurtherNotions.HalfPlaneEight in
/-- **The marks at a crossing.**  Let the link diagram `D` on the half-plane lie on the figure eight
`t ↦ (2 + sin t, sin 2t)`, with the corners above and below its double point marked.  If a
blackboard-framed link of `D` is a framed link of a marked diagram with one component, then this
marked diagram has the Tait number `1`, not `-1`. -/
theorem tait_eq_one_of_above (hE : Module.finrank ℝ E = 3) {p : M → EuclideanHalfSpace 2}
    {s : EuclideanHalfSpace 2 → M} (hps : Manifold.IsIBundleWithZeroSection I (𝓡∂ 2) p s)
    {D : SurfaceDiagram (∅ : Set (EuclideanHalfSpace 2))} (hD : D.carrier = Set.range eight)
    {N : Set (EuclideanHalfSpace 2)}
    (hN : D.mark (above 0) = ((fun q => q ∈ N : EuclideanHalfSpace 2 → Prop) :
      Filter.Germ (𝓝 (above 0)) Prop))
    (ha : ∀ᶠ τ in 𝓝[≠] (0 : ℝ), above τ ∈ N) {L : HalfSkeinModule.Link I M}
    (h : IsBlackboardLink o p D L) (P : Diagram.MarkedDiagram (𝓡∂ 2) (EuclideanHalfSpace 2) 1)
    (hP : P.IsRealization o p (L : Set M)) : P.tait 0 = 1 := by
  obtain ⟨n, Q, hc, hx, hm, hr⟩ := h
  have := Q.t2Space
  obtain ⟨e, -, he⟩ := Diagram.MarkedDiagram.exists_moveEquivalentVia_of_ambientIsotopic hE
    (by simp) o hps hP hr (AmbientIsotopic.refl _)
  obtain rfl : n = 1 := by simpa using (Fintype.card_congr e).symm
  rw [he 0, Subsingleton.elim (e 0) 0]
  have hQ : ∀ i t, Q i t ∈ Set.range eight := fun i t => by
    rw [← hD, hc]
    exact Set.mem_iUnion.2 ⟨i, t, rfl⟩
  -- the double point is a crossing
  have hcr : above 0 ∈ D.crossings := by
    by_contra hn
    have h1 := D.mark_eq (above 0) hn
    rw [hN] at h1
    have h2 := ((contMDiff_above.continuous.tendsto 0).eventually
      (Filter.Germ.coe_eq.1 h1)).filter_mono (nhdsWithin_le_nhds (s := {0}ᶜ))
    obtain ⟨τ, h3, h4⟩ := (ha.and h2).exists
    exact h4.mp h3
  rw [hx] at hcr
  obtain ⟨i, j, s, t, hs, ht, hne⟩ := hcr
  obtain rfl := Subsingleton.elim i 0
  obtain rfl := Subsingleton.elim j 0
  have hst := hs.trans ht.symm
  obtain ⟨c, hc, hmem, hmark, hev⟩ := hm 0 0 s t hst hne
  have hN' : ∀ x, x = above 0 → D.mark x =
      ((fun q => 0 < c q 0 * c q 1 : EuclideanHalfSpace 2 → Prop) : Filter.Germ (𝓝 x) Prop) →
      (fun q => q ∈ N) =ᶠ[𝓝 (above 0)] fun q => 0 < c q 0 * c q 1 := by
    rintro _ rfl h
    exact Filter.Germ.coe_eq.1 (hN.symm.trans h)
  have hsign : ∀ r, Q.aheadSign 0 r ≠ 0 := fun r => by
    unfold Diagram.MarkedDiagram.aheadSign
    split_ifs <;> norm_num
  obtain ⟨τ, h1, h2, h3⟩ := (ha.and ((eventually_above hQ hst hne (hsign s) (hsign t) hc.1 hmem
    hev).and (((contMDiff_above.continuous.tendsto 0).eventually (hN' _ hs hmark)).filter_mono
      nhdsWithin_le_nhds))).exists
  have h4 : 0 < Q.aheadSign 0 s * Q.aheadSign 0 t :=
    pos_of_mul_pos_left h2 (h3.mp h1).le
  have h5 : Q.IsAhead 0 s ↔ Q.IsAhead 0 t := by
    unfold Diagram.MarkedDiagram.aheadSign at h4
    split_ifs at h4 with h5 h6 h6
    · exact iff_of_true h5 h6
    · norm_num at h4
    · norm_num at h4
    · exact iff_of_false h5 h6
  rw [tait_eq_selfSign hQ, Diagram.MarkedDiagram.selfSign, if_pos ⟨s, t, hs, ht, hne, h5⟩]

/-- A realization sends the empty diagram to the empty link. -/
theorem realization_empty {s : F → M}
    (hps : Manifold.IsIBundleWithZeroSection I (𝓡∂ 2) p s)
    {g : diagramSkeinSpace R (crossingUnit Ab) F →ₗ[R] HalfSkeinModule o R Ab}
    (hg : IsDiagramRealization o p R Ab g) (D : SurfaceDiagram (∅ : Set F))
    (hD : D.carrier = ∅) :
    g (diagramSkeinSpace.mk R (crossingUnit Ab) D) =
      HalfSkeinModule.mk o R Ab (∅ : HalfSkeinModule.Link I M) :=
  hg D (SurfaceDiagram.isMulticurve_of_carrier_eq_empty hD) _ (isBlackboardLink_empty hps D hD)

/-- **Uniqueness.**  When every basic diagram has a blackboard-framed link, there is at most one
realization. -/
theorem realization_unique
    (hex : ∀ γ ∈ basicDiagrams F, ∃ L : HalfSkeinModule.Link I M, IsBlackboardLink o p γ L)
    {g g' : diagramSkeinSpace R (crossingUnit Ab) F →ₗ[R] HalfSkeinModule o R Ab}
    (hg : IsDiagramRealization o p R Ab g) (hg' : IsDiagramRealization o p R Ab g') :
    g = g' := by
  obtain ⟨b, hb⟩ := exists_basis_multicurveClass R (crossingUnit Ab)
    (B := (∅ : Set F)) (Set.empty_subset _)
  refine b.ext fun c => ?_
  obtain ⟨D, hD, rfl⟩ := MulticurveClass.exists_of_eq c
  obtain ⟨L, hL⟩ := hex D hD
  rw [hb]
  exact (hg D hD L hL).trans (hg' D hD L hL).symm

/-- **Existence and uniqueness.**  For an oriented `I`-bundle exactly one linear map is a
realization. -/
theorem existsUnique_realization (hE : Module.finrank ℝ E = 3) {s : F → M}
    (hps : Manifold.IsIBundleWithZeroSection I (𝓡∂ 2) p s) :
    ∃! g, IsDiagramRealization o p R Ab g :=
  existsUnique_isDiagramRealization hE hps o R Ab

omit [T2Space F] in
/-- **Degenerate case.**  If `p` is not the projection of an `I`-bundle, no diagram has a framed
link and nothing is asked of a realization. -/
theorem isDiagramRealization_of_forall_not
    (h : ∀ s, ¬ Manifold.IsIBundleWithZeroSection I (𝓡∂ 2) p s)
    (g : diagramSkeinSpace R (crossingUnit Ab) F →ₗ[R] HalfSkeinModule o R Ab) :
    IsDiagramRealization o p R Ab g := by
  rintro γ - L ⟨n, P, -, -, -, ⟨s, hs⟩, -⟩
  exact absurd hs (h s)

omit [T2Space F] in
/-- All blackboard-framed links of a basic diagram have one class in the skein module as soon as
a realization exists. -/
theorem mk_eq_mk_of_realization
    {g : diagramSkeinSpace R (crossingUnit Ab) F →ₗ[R] HalfSkeinModule o R Ab}
    (hg : IsDiagramRealization o p R Ab g) {γ : SurfaceDiagram (∅ : Set F)}
    (hγ : γ ∈ basicDiagrams F) {L L' : HalfSkeinModule.Link I M} (h : IsBlackboardLink o p γ L)
    (h' : IsBlackboardLink o p γ L') :
    HalfSkeinModule.mk o R Ab L = HalfSkeinModule.mk o R Ab L' :=
  (hg γ hγ L h).symm.trans (hg γ hγ L' h')

omit [T2Space F] in
/-- Inserting one positive half twist is one twist, and undoing it brings back none. -/
theorem halfTwists_one {L L' : HalfSkeinModule.Link I M} (h : IsHalfTwist o L L') :
    HalfTwists o 1 L.classOf L'.classOf ∧ HalfTwists o (-1) L'.classOf L.classOf :=
  ⟨by simpa using (HalfTwists.refl (o := o) L.classOf).add h,
    by simpa using (HalfTwists.refl (o := o) L'.classOf).remove h⟩

omit [T2Space F] in
/-- **Additivity.**  `m` half twists followed by `n` half twists are `m + n` half twists. -/
theorem halfTwists_trans {m n : ℤ} {c c' c'' : HalfSkeinModule.LinkClass I M}
    (h : HalfTwists o m c c') (h' : HalfTwists o n c' c'') : HalfTwists o (m + n) c c'' := by
  induction h' with
  | refl => simpa using h
  | add _ ht ih => simpa only [add_assoc] using (ih h).add ht
  | remove _ ht ih => simpa only [add_sub_assoc] using (ih h).remove ht

omit [T2Space F] in
/-- **Symmetry.**  If `n` half twists turn `c` into `c'`, then `-n` half twists turn `c'` into
`c`. -/
theorem halfTwists_symm {n : ℤ} {c c' : HalfSkeinModule.LinkClass I M} (h : HalfTwists o n c c') :
    HalfTwists o (-n) c' c := by
  induction h with
  | refl => simpa using HalfTwists.refl _
  | @add n c L L' _ ht ih =>
    have h1 : HalfTwists o (-1) L'.classOf L.classOf := by
      simpa using (HalfTwists.refl (o := o) L'.classOf).remove ht
    simpa [neg_add_rev, add_comm] using halfTwists_trans h1 ih
  | @remove n c L L' _ ht ih =>
    have h1 : HalfTwists o 1 L'.classOf L.classOf := by
      simpa using (HalfTwists.refl (o := o) L'.classOf).add ht
    simpa [sub_eq_add_neg, add_comm] using halfTwists_trans h1 ih

omit [T2Space F] in
/-- **Non-example.**  The empty link has no twists: the only class reached from its class by
half twists is its own, with none. -/
theorem halfTwists_empty {n : ℤ} {c : HalfSkeinModule.LinkClass I M}
    (h : HalfTwists o n (∅ : HalfSkeinModule.Link I M).classOf c) :
    n = 0 ∧ c = (∅ : HalfSkeinModule.Link I M).classOf := by
  generalize hd : (∅ : HalfSkeinModule.Link I M).classOf = d at h
  induction h with
  | refl c => exact ⟨rfl, rfl⟩
  | @add n c X Y _ hXY ih =>
    have hX := (Link.ambientIsotopic_empty_iff X).1
      (Link.ambientIsotopic_of_classOf_eq ((ih hd).2.trans hd.symm))
    exact absurd hXY.nonempty.1 (by simp [hX])
  | @remove n c X Y _ hYX ih =>
    have hX := (Link.ambientIsotopic_empty_iff X).1
      (Link.ambientIsotopic_of_classOf_eq ((ih hd).2.trans hd.symm))
    exact absurd hYX.nonempty.2 (by simp [hX])

/-- **Example.**  In `ℝ³` a Möbius band is one half twist away from an annulus, and neither is
reached from the empty link. -/
theorem exists_halfTwists_euclidean :
    ∃ L L' : HalfSkeinModule.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)),
      HalfTwists (Manifold.Orientation.euclidean 3) 1 L.classOf L'.classOf ∧
        ∀ n : ℤ, ¬ HalfTwists (Manifold.Orientation.euclidean 3) n
          (∅ : HalfSkeinModule.Link _ _).classOf L'.classOf := by
  obtain ⟨L, L', h⟩ := exists_isHalfTwist_euclidean
  refine ⟨L, L', by simpa using (HalfTwists.refl L.classOf).add h, fun n hn => ?_⟩
  have hX := (Link.ambientIsotopic_empty_iff L').1
    (Link.ambientIsotopic_of_classOf_eq (halfTwists_empty hn).2)
  exact absurd h.nonempty.2 (by simp [hX])

/-- The twist unit is a square root of `-A³`. -/
theorem halfTwistUnit_sq (Ab : Rˣ) :
    ((Ab * Ab * Ab) ^ 2 : Rˣ) = -(crossingUnit Ab) ^ 3 := by
  ext
  simp only [crossingUnit, Units.val_pow_eq_pow_val, Units.val_mul, Units.val_neg]
  ring

/-- Half twists multiply the class in the skein module by powers of `Ā³`, as in the factor of
`ĥ`. -/
theorem mk_eq_of_halfTwists {n : ℤ} {c c' : HalfSkeinModule.LinkClass I M} (h : HalfTwists o n c c')
    (L L' : HalfSkeinModule.Link I M) (hL : L.classOf = c) (hL' : L'.classOf = c') :
    HalfSkeinModule.mk o R Ab L' =
      (((Ab * Ab * Ab) ^ n : Rˣ) : R) • HalfSkeinModule.mk o R Ab L := by
  have hiso : ∀ X Y : HalfSkeinModule.Link I M, X.classOf = Y.classOf →
      HalfSkeinModule.mk o R Ab X = HalfSkeinModule.mk o R Ab Y := fun X Y e => by
    rw [HalfSkeinModule.mk, HalfSkeinModule.mk, e]
  induction h generalizing L' with
  | refl c => simp [hiso L' L (hL'.trans hL.symm)]
  | @add n c X Y _ hXY ih =>
    rw [hiso L' Y hL', mk_halfTwist o R Ab hXY, ih X hL rfl, smul_smul, zpow_add_one,
      Units.val_mul, Units.val_mul, Units.val_mul]
    ring_nf
  | @remove n c X Y _ hYX ih =>
    have h1 := mk_halfTwist o R Ab hYX
    rw [ih X hL rfl] at h1
    rw [← Units.val_mul, ← Units.val_mul] at h1
    rw [hiso L' Y hL', zpow_sub_one, mul_comm, Units.val_mul, ← smul_smul, h1, smul_smul,
      ← Units.val_mul, inv_mul_cancel, Units.val_one, one_smul]

omit [T2Space F] in
/-- The value on a basis element. -/
theorem toSkeinSpace_single (Φ : InverseRealization o p) (c : HalfSkeinModule.LinkClass I M) :
    Φ.toSkeinSpace R Ab (Finsupp.single c 1) =
      (((Ab * Ab * Ab) ^ Φ.halfTwists c : Rˣ) : R) •
        diagramSkeinSpace.mk R (crossingUnit Ab) (Φ.diagram c) := by
  rw [InverseRealization.toSkeinSpace, Finsupp.linearCombination_single, one_smul]

omit [T2Space F] in
/-- A blackboard-framed class goes to its diagram, a class with one half twist more to `Ā³`
times its diagram. -/
theorem toSkeinSpace_zero_one (Φ : InverseRealization o p) {c c' : HalfSkeinModule.LinkClass I M}
    (h : Φ.halfTwists c = 0) (h' : Φ.halfTwists c' = 1) :
    Φ.toSkeinSpace R Ab (Finsupp.single c 1) =
        diagramSkeinSpace.mk R (crossingUnit Ab) (Φ.diagram c) ∧
      Φ.toSkeinSpace R Ab (Finsupp.single c' 1) =
        ((Ab : R) ^ 3) • diagramSkeinSpace.mk R (crossingUnit Ab) (Φ.diagram c') := by
  rw [toSkeinSpace_single, toSkeinSpace_single, h, h']
  simp [pow_succ, pow_zero]

omit [T2Space F] in
/-- A class which needs no twist goes to its diagram. -/
theorem toSkeinSpace_of_halfTwists_zero (Φ : InverseRealization o p)
    (c : HalfSkeinModule.LinkClass I M) (h : Φ.halfTwists c = 0) :
    Φ.toSkeinSpace R Ab (Finsupp.single c 1) =
      diagramSkeinSpace.mk R (crossingUnit Ab) (Φ.diagram c) := by
  rw [toSkeinSpace_single, h, zpow_zero, Units.val_one, one_smul]

omit [T2Space F] in
/-- The diagram of a link class is that of a projection: it lies in the image of `p`. -/
theorem diagram_carrier_subset_range (Φ : InverseRealization o p)
    (c : HalfSkeinModule.LinkClass I M) : (Φ.diagram c).carrier ⊆ Set.range p := by
  obtain ⟨L, hL, -⟩ := Φ.exists_blackboard c
  exact (carrier_subset_image hL).trans (Set.image_subset_range p _)

/-- **Example.**  Over the empty surface both a realization and a choice of regular projections
exist. -/
theorem exists_realizations_of_isEmpty [IsEmpty M] [IsEmpty F] :
    (∃ g, IsDiagramRealization o p R Ab g) ∧ Nonempty (InverseRealization o p) := by
  let D₀ : SurfaceDiagram (∅ : Set F) :=
    SurfaceDiagram.ofArcs ∅ ∅ isCompact_empty fun _ hp => absurd hp (Set.notMem_empty _)
  have hB : IsBlackboardLink o p D₀ (∅ : HalfSkeinModule.Link I M) :=
    isBlackboardLink_empty
      (Manifold.isIBundleWithZeroSection_of_isEmpty p fun x => isEmptyElim x) D₀ rfl
  obtain ⟨b, hb⟩ := exists_basis_multicurveClass R (crossingUnit Ab)
    (B := (∅ : Set F)) (Set.empty_subset _)
  refine ⟨⟨b.constr R fun _ => HalfSkeinModule.mk o R Ab ∅, fun γ hγ L _ => ?_⟩,
    ⟨⟨fun _ => D₀, fun _ => 0, fun c => ?_⟩⟩⟩
  · rw [Link.eq_empty_of_isEmpty L]
    exact (congrArg _ (hb γ hγ).symm).trans (b.constr_basis R _ _)
  · obtain ⟨L, rfl⟩ := Link.exists_classOf c
    rw [Link.eq_empty_of_isEmpty L]
    exact ⟨∅, hB, HalfTwists.refl _⟩

omit [T2Space F] in
/-- **`g ∘ ĥ`.**  For a map that sends every diagram to its blackboard-framed link, `g (ĥ L)` is
the class of `L`. -/
theorem realization_toSkeinSpace (Φ : InverseRealization o p)
    {g : diagramSkeinSpace R (crossingUnit Ab) F →ₗ[R] HalfSkeinModule o R Ab}
    (hg : ∀ (D : SurfaceDiagram (∅ : Set F)) (L : HalfSkeinModule.Link I M), IsBlackboardLink o p D L →
      g (diagramSkeinSpace.mk R (crossingUnit Ab) D) = HalfSkeinModule.mk o R Ab L)
    (L : HalfSkeinModule.Link I M) :
    g (Φ.toSkeinSpace R Ab (Finsupp.single L.classOf 1)) = HalfSkeinModule.mk o R Ab L := by
  obtain ⟨L₀, hB, hT⟩ := Φ.exists_blackboard L.classOf
  rw [toSkeinSpace_single, map_smul, hg _ L₀ hB,
    mk_eq_of_halfTwists hT L₀ L rfl rfl]

end Kauffman.SkeinSpaceSanity
