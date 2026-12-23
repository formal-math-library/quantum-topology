import Canon.Other.Proofs.Lemmas.Manifold.Inward.Reflect
import Canon.Other.Proofs.Lemmas.Manifold.IntervalBundle.Restrict
import Canon.Other.Proofs.Lemmas.Manifold.OpensDifferential
import Canon.Other.Proofs.Lemmas.Skein.SurfaceAlgebra.Components
import Canon.Other.Proofs.Lemmas.Skein.IntervalBundle.BaseValue.Definition
import Canon.Other.Proofs.Lemmas.Skein.IntervalBundle.TrivialCircle
import Canon.Other.Proofs.Lemmas.Skein.RelativeFreeness.PinnedUnion
import Canon.Other.Proofs.Lemmas.Topology.Plane.JordanSchoenflies
import Canon.Other.Proofs.Lemmas.Topology.Plane.Separation

/-!
# Removal of trivial circles of pinned links

A link of the zero section is considered, pinned outside an open set. Among its components whose
shadows bound discs inside the open set one is innermost: its disc meets the shadow of no other.
Over the complement of the other shadows it is a trivial circle of a smaller interval bundle, so a
pinned invariant takes at the link a multiple of its value at the link without it.

## Main results

* `exists_isEmbedding_disc_of_range_subset`: a closed curve inside a disc bounds a disc there;
* `Canon.FramedLink.IsPinnedSkeinInvariant.mem_span_of_subset_section`: removal of trivial circles.
-/

noncomputable section

open Set Filter Bundle Topology Function Module Metric
open scoped Manifold ContDiff

namespace Canon

/-- An embedded closed curve in the open part of an embedded disc bounds a disc there. -/
theorem exists_isEmbedding_disc_of_range_subset {X : Type*} [TopologicalSpace X] [T2Space X]
    {f : closedBall (0 : ℂ) 1 → X} (hf : IsEmbedding f) {γ : ℝ → X} (hγ : Continuous γ)
    (hper : Periodic γ 1) (hinj : ∀ s t, γ s = γ t → ∃ k : ℤ, t = s + k)
    (h : range γ ⊆ f '' {z | ‖(z : ℂ)‖ < 1}) :
    ∃ f' : closedBall (0 : ℂ) 1 → X, IsEmbedding f' ∧
      range f' ⊆ f '' {z | ‖(z : ℂ)‖ < 1} ∧ f' '' {z | ‖(z : ℂ)‖ = 1} = range γ := by
  choose z hz hzγ using fun t => h (mem_range_self t)
  have hzc : Continuous z := hf.continuous_iff.2 ((funext hzγ : f ∘ z = γ) ▸ hγ)
  set c : ℝ → ℂ := fun t => z t
  have hcper : Periodic c 1 := fun t =>
    congrArg Subtype.val (hf.injective ((hzγ _).trans ((hper t).trans (hzγ t).symm)))
  set e := (AddCircle.homeomorphCircle one_ne_zero : AddCircle (1 : ℝ) ≃ₜ Circle)
  set δ : Circle → ℂ := fun x => hcper.lift (e.symm x) with hδ
  have hδc : Continuous δ := (continuous_coinduced_dom.2
    (by exact continuous_subtype_val.comp hzc)).comp e.symm.continuous
  have hlift : Injective hcper.lift := fun x y => by
    induction x using QuotientAddGroup.induction_on with
    | H s =>
      induction y using QuotientAddGroup.induction_on with
      | H t =>
        intro hst
        rw [hcper.lift_coe, hcper.lift_coe] at hst
        obtain ⟨k, rfl⟩ := hinj s t
          ((hzγ s).symm.trans ((congrArg f (Subtype.ext hst)).trans (hzγ t)))
        exact QuotientAddGroup.eq_iff_sub_mem.2 ⟨-k, by simp⟩
  have hrange : range δ = range c := by
    refine subset_antisymm ?_ ?_
    · rintro _ ⟨x, rfl⟩
      show hcper.lift (e.symm x) ∈ range c
      induction e.symm x using QuotientAddGroup.induction_on with
      | H s => exact ⟨s, (hcper.lift_coe s).symm⟩
    · rintro _ ⟨t, rfl⟩
      exact ⟨e t, by simp [hδ]⟩
  obtain ⟨r, hr, hcr⟩ := exists_lt_subset_ball (isCompact_range hδc).isClosed
    (hrange.subset.trans (range_subset_iff.2 fun t => mem_ball_zero_iff.2 (hz t)))
  obtain ⟨G, hGc, hGi, hGS, hGo, hGb, -, hGf⟩ :=
    exists_jordan_disc hδc (hlift.comp e.symm.injective)
  have hG : ∀ q : closedBall (0 : ℂ) 1, G q ∈ closedBall (0 : ℂ) r := fun q => by
    rcases (mem_closedBall.1 q.2).lt_or_eq with hq | hq
    · exact closure_subset_of_frontier_subset isBounded_closedBall
        (isPreconnected_compl_closedBall 0 r) hGo hGb
        (hGf.subset.trans (hcr.trans ball_subset_closedBall))
        (subset_closure (mem_image_of_mem G (mem_ball.2 hq)))
    · exact ball_subset_closedBall (hcr (hGS.subset (mem_image_of_mem G (mem_sphere.2 hq))))
  have hG1 : ∀ q : closedBall (0 : ℂ) 1, ‖G q‖ < 1 := fun q =>
    (mem_closedBall_zero_iff.1 (hG q)).trans_lt hr
  let g : closedBall (0 : ℂ) 1 → closedBall (0 : ℂ) 1 := fun q =>
    ⟨G q, mem_closedBall_zero_iff.2 (hG1 q).le⟩
  have : CompactSpace (closedBall (0 : ℂ) 1) :=
    isCompact_iff_compactSpace.1 (isCompact_closedBall _ _)
  refine ⟨f ∘ g, hf.comp (((hGc.domRestrict).subtype_mk _).isClosedEmbedding fun a b e =>
      hGi.injective (congrArg Subtype.val e :)).isEmbedding,
    range_subset_iff.2 fun q => ⟨g q, hG1 q, rfl⟩, ?_⟩
  ext x
  constructor
  · rintro ⟨q, hq, rfl⟩
    obtain ⟨t, ht⟩ := (hGS.trans hrange).subset
      ⟨q.1, mem_sphere_zero_iff_norm.2 hq, rfl⟩
    exact ⟨t, (hzγ t).symm.trans (congrArg f (Subtype.ext ht))⟩
  · rintro ⟨t, rfl⟩
    obtain ⟨q, hq, hqt⟩ := (hGS.trans hrange).superset ⟨t, rfl⟩
    exact ⟨⟨q, sphere_subset_closedBall hq⟩, mem_sphere_zero_iff_norm.1 hq,
      (congrArg f (Subtype.ext hqt)).trans (hzγ t)⟩

namespace FramedLink

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {F : Type*} [TopologicalSpace F] [ChartedSpace H F] [IsManifold I ∞ F] [T2Space F]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  {H' : Type*} [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'}
  {M : Type*} [TopologicalSpace M] [T2Space M] [ChartedSpace H' M] [IsManifold J ∞ M]
  {o : ManifoldOrientation J M} {p : M → F} {s : F → M} {U : Set F}
  {K : Set (TangentBundle J M)} {R : Type*} [CommRing R] {A : Rˣ}
  {V : Type*} [AddCommGroup V] [Module R V] {g : FramedLink J M → V} {L : FramedLink J M}

omit [FiniteDimensional ℝ E'] [T2Space M] in
/-- Of the components with shadows that bound discs in the open set one is innermost. -/
lemma exists_innermost_disc (hF : finrank ℝ E = 2)
    (hps : IsIntervalBundleWithZeroSection I J p s)
    (hsec : ∀ i t, L.curve i t = s (p (L.curve i t))) {i : Fin L.numComponents}
    {f : closedBall (0 : ℂ) 1 → F} (hf : IsEmbedding f) (hfU : range f ⊆ U)
    (hfi : f '' {z | ‖(z : ℂ)‖ = 1} = L.shadowRange p i) :
    ∃ (i' : Fin L.numComponents) (f' : closedBall (0 : ℂ) 1 → F), IsEmbedding f' ∧ range f' ⊆ U ∧
      f' '' {z | ‖(z : ℂ)‖ = 1} = L.shadowRange p i' ∧
      ∀ j, j ≠ i' → Disjoint (L.shadowRange p j) (range f') := by
  classical
  induction hn : {j | j ≠ i ∧ ¬ Disjoint (L.shadowRange p j) (range f)}.ncard
    using Nat.strong_induction_on generalizing i f with
  | _ n ih =>
  by_cases h : ∀ j, j ≠ i → Disjoint (L.shadowRange p j) (range f)
  · exact ⟨i, f, hf, hfU, hfi, h⟩
  push Not at h
  obtain ⟨j, hji, hj⟩ := h
  have hone : ∀ a b t u, p (L.curve a t) = p (L.curve b u) → L.curve a t = L.curve b u :=
    fun a b t u e => by rw [hsec a t, hsec b u, e]
  have : CompactSpace (closedBall (0 : ℂ) 1) :=
    isCompact_iff_compactSpace.1 (isCompact_closedBall _ _)
  -- the open disc is open in the surface
  let f₁ : ℂ → F := fun z => if hz : z ∈ closedBall (0 : ℂ) 1 then f ⟨z, hz⟩ else f ⟨0, by simp⟩
  have hf₁ : ∀ q : closedBall (0 : ℂ) 1, f₁ q = f q := fun q => dif_pos q.2
  have hopen : IsOpen (f₁ '' ball 0 1) :=
    (isOpen_image_and_interior_of_injOn (I := I) (by rw [Complex.finrank_real_complex, hF])
      isOpen_ball
      ((continuousOn_iff_continuous_domRestrict.2
        (show Continuous fun q : closedBall (0 : ℂ) 1 => f₁ q from
          hf.continuous.congr fun q => (hf₁ q).symm)).mono ball_subset_closedBall)
      fun a ha b hb e => congrArg Subtype.val (hf.injective
        ((hf₁ ⟨a, ball_subset_closedBall ha⟩).symm.trans
          (e.trans (hf₁ ⟨b, ball_subset_closedBall hb⟩))))).1
  rw [show f₁ '' ball 0 1 = f '' {z | ‖(z : ℂ)‖ < 1} by
    ext x
    constructor
    · rintro ⟨z, hz, rfl⟩
      exact ⟨⟨z, ball_subset_closedBall hz⟩, mem_ball_zero_iff.1 hz, (hf₁ _).symm⟩
    · rintro ⟨q, hq, rfl⟩
      exact ⟨q, mem_ball_zero_iff.2 hq, hf₁ q⟩] at hopen
  have hcirc : ∀ t q, f q = p (L.curve j t) → ‖(q : ℂ)‖ < 1 := fun t q hq => by
    refine (mem_closedBall_zero_iff.1 q.2).lt_of_ne fun h1 => ?_
    obtain ⟨u, hu⟩ : f q ∈ L.shadowRange p i := hfi ▸ mem_image_of_mem f h1
    exact hji (L.isFramedLinkBand.injective j i t u (hone _ _ _ _ (hq.symm.trans hu.symm))).1
  have hc : Continuous fun t => p (L.curve j t) := hps.1.continuous.comp (L.continuous_curve j)
  have hin : L.shadowRange p j ⊆ f '' {z | ‖(z : ℂ)‖ < 1} := by
    obtain ⟨_, ⟨t, rfl⟩, q, hq⟩ := not_disjoint_iff.1 hj
    refine (isPreconnected_range hc).subset_left_of_subset_union hopen
      (isCompact_range hf.continuous).isClosed.isOpen_compl
      (disjoint_compl_right.mono_left (image_subset_range _ _)) ?_
      ⟨_, mem_range_self t, q, hcirc t q hq, hq⟩
    rintro _ ⟨u, rfl⟩
    by_cases hu : p (L.curve j u) ∈ range f
    · obtain ⟨w, hw⟩ := hu
      exact .inl ⟨w, hcirc u w hw, hw⟩
    · exact .inr hu
  obtain ⟨f', hf', hf'f, hf'j⟩ := exists_isEmbedding_disc_of_range_subset hf hc
    (fun t => congrArg p (L.periodic_curve j t))
    (fun t u e => (L.isFramedLinkBand.injective j j t u (hone _ _ _ _ e)).2) hin
  have hsub : range f' ⊆ range f := hf'f.trans (image_subset_range _ _)
  refine ih _ ?_ hf' (hsub.trans hfU) hf'j rfl
  rw [← hn]
  refine Set.ncard_lt_ncard ((Set.ssubset_iff_of_subset ?_).2
    ⟨j, ⟨hji, hj⟩, fun hj' => hj'.1 rfl⟩) (Set.toFinite _)
  rintro k ⟨-, hk⟩
  refine ⟨?_, fun hd => hk (hd.mono_right hsub)⟩
  rintro rfl
  obtain ⟨x, hx, hx'⟩ := not_disjoint_iff.1 hk
  obtain ⟨a, ha, rfl⟩ := hf'f hx'
  obtain ⟨b, hb, hab⟩ := hfi.superset hx
  obtain rfl := hf.injective hab
  exact (show ‖(b : ℂ)‖ < 1 from ha).ne hb

variable (hF : finrank ℝ E = 2) (hps : IsIntervalBundleWithZeroSection I J p s) (hU : IsOpen U)
  (hg : IsPinnedSkeinInvariant o p U K A g)
include hF hps hU hg

/-- A component in the section whose disc in the open set misses the other shadows may be
omitted. -/
theorem IsPinnedSkeinInvariant.exists_eq_smul_omitComponent (hL : L.IsPinned p U K)
    (hsec : ∀ i t, L.curve i t = s (p (L.curve i t))) {i : Fin L.numComponents}
    (himm : ∀ t, L.shadowVelocity I p i t ≠ 0)
    {f : closedBall (0 : ℂ) 1 → F} (hf : IsEmbedding f) (hfU : range f ⊆ U)
    (hfi : f '' {z | ‖(z : ℂ)‖ = 1} = L.shadowRange p i)
    (hfd : ∀ j, j ≠ i → Disjoint (L.shadowRange p j) (range f)) :
    (L.omitComponent i).IsPinned p U K ∧ ∃ r : R, g L = r • g (L.omitComponent i) := by
  classical
  obtain ⟨hp, hs, hproj, -⟩ := id hps
  have hshadow : ∀ j, IsClosed (L.shadowRange p j) := fun j =>
    ((show Periodic (fun t => p (L.curve j t)) 1 from fun t =>
      congrArg p (L.periodic_curve j t)).compact_of_continuous one_ne_zero
      (hp.continuous.comp (L.continuous_curve j))).isClosed
  let O : TopologicalSpace.Opens F := ⟨U \ ⋃ j : {j // j ≠ i}, L.shadowRange p j,
    hU.sdiff (isClosed_iUnion_of_finite fun j => hshadow j)⟩
  have hfO : ∀ q, f q ∈ O := fun q => ⟨hfU (mem_range_self q), fun hq => by
    obtain ⟨j, hj⟩ := mem_iUnion.1 hq
    exact (hfd j j.2).notMem_of_mem_left hj (mem_range_self q)⟩
  have hiO : ∀ t, p (L.curve i t) ∈ O := fun t => by
    obtain ⟨q, -, hq⟩ := hfi.superset ⟨t, rfl⟩
    exact (show f q = p (L.curve i t) from hq) ▸ hfO q
  -- the rest is pinned and away from the sub-bundle
  have hmem : ∀ a, a ∈ (L.omitComponent i).support ↔ ∃ j, j ≠ i ∧ ∃ t, L.band j t = a :=
    fun a => by
    simp only [support, mem_iUnion, mem_range]
    constructor
    · rintro ⟨j, t, rfl⟩
      exact ⟨_, ((Fintype.equivFin {j : Fin L.numComponents // j ≠ i}).symm j).2, t, rfl⟩
    · rintro ⟨j, hj, t, rfl⟩
      exact ⟨Fintype.equivFin {j : Fin L.numComponents // j ≠ i} ⟨j, hj⟩, t,
        by simp [omitComponent]⟩
  have h₀ : (L.omitComponent i).IsPinned p U K := by
    rw [IsPinned, ← hL]
    ext a
    rw [mem_ofPred_eq, mem_ofPred_eq, hmem]
    simp only [support, mem_iUnion, mem_range]
    refine ⟨fun ⟨⟨j, _, t, e⟩, ha⟩ => ⟨⟨j, t, e⟩, ha⟩, fun ⟨⟨j, t, e⟩, ha⟩ => ⟨?_, ha⟩⟩
    refine ⟨j, ?_, t, e⟩
    rintro rfl
    exact ha (e ▸ (hiO t).1)
  refine ⟨h₀, ?_⟩
  let P : TopologicalSpace.Opens M := ⟨p ⁻¹' O, O.isOpen.preimage hp.continuous⟩
  have hd : Disjoint (L.omitComponent i).image (range (Subtype.val : P → M)) :=
    disjoint_left.2 fun y hy ⟨x, hx⟩ => by
      obtain ⟨j, hj, t, rfl⟩ := mem_image_omitComponent.1 hy
      exact (show p (L.curve j t) ∈ O from hx ▸ x.2).2 (mem_iUnion.2 ⟨⟨j, hj⟩, t, rfl⟩)
  have ho := o.isOrientationPreserving_restrict P
  obtain ⟨h, hh⟩ := hg.exists_linearMap_union h₀ contMDiff_subtype_val Subtype.val_injective ho
    (by rw [Subtype.range_val]; exact fun y hy => hy.1) hd
  -- the circle as a link of the sub-bundle
  obtain ⟨N, hN⟩ := (L.sublink ⟨fun _ : Fin 1 => i,
    fun a b _ => Subsingleton.elim a b⟩).exists_map_subtypeVal_eq P fun y hy => by
      obtain ⟨_, t, rfl⟩ := mem_image.1 hy
      exact hiO t
  obtain ⟨n, b, hb⟩ := N
  have hN' := hN Subtype.val_injective ho.injective_mfderiv
  simp only [map, sublink, FramedLink.mk.injEq] at hN'
  obtain ⟨rfl, hN'⟩ := hN'
  have hband : ∀ t, tangentMap J J (Subtype.val : P → M) (b 0 t) = L.band i t := fun t =>
    congrFun (congrFun (eq_of_heq hN') 0) t
  let N : FramedLink J P := ⟨1, b, hb⟩
  have hcurve : ∀ t, (N.curve 0 t : M) = L.curve i t := fun t =>
    congrArg TotalSpace.proj (hband t)
  let c : SimpleClosedCurve I O :=
    { toFun := fun t => ⟨p (L.curve i t), hiO t⟩
      contMDiff_toFun := fun t => (ContMDiffWithinAt.subtypeVal_comp_iff _ _ univ t).1
        ((hp.comp (L.contMDiff_curve i)) t)
      periodic := fun t => Subtype.ext (congrArg p (L.periodic_curve i t))
      injective_mod := fun t u e => (L.isFramedLinkBand.injective i i t u (by
        show L.curve i t = L.curve i u
        rw [hsec i t, hsec i u, show p (L.curve i t) = p (L.curve i u) from
          congrArg Subtype.val e])).2
      immersion := fun t h0 => by
        have hc : ContMDiffAt 𝓘(ℝ) I ∞ (fun u => (⟨p (L.curve i u), hiO u⟩ : O)) t :=
          (ContMDiffWithinAt.subtypeVal_comp_iff _ _ univ t).1
            ((hp.comp (L.contMDiff_curve i)) t)
        have hcomp := mfderiv_comp t ((contMDiff_subtype_val (n := ∞)).mdifferentiableAt
          (by simp) : MDifferentiableAt I I (Subtype.val : O → F) _)
          (hc.mdifferentiableAt (by simp))
        refine himm t ((congrArg (fun l => l (1 : ℝ)) hcomp).trans ?_)
        exact (congrArg (mfderiv I I (Subtype.val : O → F) _) h0).trans (_root_.map_zero _) }
  have hcd : c.BoundsDisc := by
    refine ⟨Set.codRestrict f O hfO, hf.codRestrict _ hfO, ?_⟩
    refine Subtype.val_injective.image_injective ?_
    rw [image_image]
    refine hfi.trans (Eq.trans ?_ (image_comp _ _ _).symm)
    simp only [SimpleClosedCurve.range, shadowRange]
    rw [image_id', ← range_comp]
    rfl
  have hE : finrank ℝ E' = 3 := by rw [hps.finrank_eq (p (L.curve i 0)), hF]
  obtain ⟨k, hk⟩ := Skein.mk_boundsDisc_isFramingMultiple (o := o.restrict P) (A' := R) (A := A)
    (L := N) (i := (0 : Fin 1)) (hps.restrict O hp.continuous hproj) hF hE
    (fun j hj => absurd (Subsingleton.elim (α := Fin 1) j 0) hj) c hcd
    fun t => Subtype.ext ((hcurve t).trans (hsec i t))
  have hL' : g L = h (SkeinModule.mk (o.restrict P) R A N) := by
    rw [hh]
    refine hg.step _ _ hL (isPinnedStep_of_support_eq ?_)
    rw [support_union]
    ext a
    simp only [mem_union, hmem]
    simp only [support, mem_iUnion, mem_range]
    constructor
    · rintro ⟨j, t, rfl⟩
      by_cases hj : j = i
      · exact .inl ⟨(0 : Fin 1), t, hj ▸ hband t⟩
      · exact .inr ⟨j, hj, t, rfl⟩
    · rintro (⟨j, t, rfl⟩ | ⟨j, -, t, rfl⟩)
      · exact ⟨i, t, (by rw [Subsingleton.elim (α := Fin 1) j 0]; exact (hband t).symm)⟩
      · exact ⟨j, t, rfl⟩
  have h0 : h (SkeinModule.mk (o.restrict P) R A (N.omitComponent (0 : Fin 1))) =
      g (L.omitComponent i) := by
    rw [hh]
    refine (hg.step _ _ h₀ (isPinnedStep_of_support_eq ?_)).symm
    rw [support_union, eq_comm, union_eq_right]
    intro a ha
    simp only [support, mem_iUnion, mem_range] at ha
    obtain ⟨j, -⟩ := ha
    exact absurd (Subsingleton.elim (α := Fin 1)
      ((Fintype.equivFin {j : Fin 1 // j ≠ 0}).symm j).1 0)
      ((Fintype.equivFin {j : Fin 1 // j ≠ 0}).symm j).2
  exact ⟨_, by rw [hL', hk, map_smul, map_smul, h0, smul_smul]⟩

/-- **Trivial circles.** At a pinned link of the zero section a pinned invariant is a combination
of its values at such links in which no shadow of a component bounds a disc in the open set. -/
theorem IsPinnedSkeinInvariant.mem_span_of_subset_section (hL : L.IsPinned p U K)
    (hsec : ∀ i t, L.curve i t = s (p (L.curve i t))) (hr : L.IsRegularShadow I p) :
    g L ∈ Submodule.span R (g '' {L₀ | L₀.IsPinned p U K ∧ L₀.IsRegularShadow I p ∧
      (∀ i t, L₀.curve i t = s (p (L₀.curve i t))) ∧
      ∀ i (f : closedBall (0 : ℂ) 1 → F), IsEmbedding f → range f ⊆ U →
        f '' {z | ‖(z : ℂ)‖ = 1} ≠ L₀.shadowRange p i}) := by
  induction hn : L.numComponents using Nat.strong_induction_on generalizing L with
  | _ n ih =>
  by_cases h : ∀ i (f : closedBall (0 : ℂ) 1 → F), IsEmbedding f → range f ⊆ U →
      f '' {z | ‖(z : ℂ)‖ = 1} ≠ L.shadowRange p i
  · exact Submodule.subset_span ⟨L, ⟨hL, hr, hsec, h⟩, rfl⟩
  push Not at h
  obtain ⟨i₀, f₀, hf₀, hf₀U, hf₀i⟩ := h
  obtain ⟨i, f, hf, hfU, hfi, hfd⟩ :=
    exists_innermost_disc hF hps hsec hf₀ hf₀U hf₀i
  obtain ⟨h₀, r, hgL⟩ :=
    hg.exists_eq_smul_omitComponent hF hps hU hL hsec (hr.immersed i) hf hfU hfi hfd
  rw [hgL]
  refine Submodule.smul_mem _ _ (ih _ ?_ h₀ (fun j t => hsec _ t)
    ⟨fun j t => hr.isInteriorPoint _ t, fun j t => hr.immersed _ t,
      fun a b t u e hne => absurd ?_ hne, fun y hy z hz w _ e _ => .inl ?_⟩ rfl)
  · calc (L.omitComponent i).numComponents
        < Fintype.card (Fin L.numComponents) :=
          Fintype.card_subtype_lt (p := fun j => j ≠ i) (x := i) fun h => h rfl
      _ = n := by simp [hn]
  · rw [show (L.omitComponent i).curve a t = s (p _) from hsec _ t,
      show (L.omitComponent i).curve b u = s (p _) from hsec _ u]
    exact congrArg s e
  · obtain ⟨j, -, t, rfl⟩ := mem_image_omitComponent.1 hy
    obtain ⟨j', -, u, rfl⟩ := mem_image_omitComponent.1 hz
    rw [hsec j t, hsec j' u, e]

end FramedLink

end Canon

end
