import Canon.Other.Proofs.Lemmas.Skein.BoxAlgebra.SimpleValue

/-!
# Links without crossings that differ in discs

In the skein module of an interval bundle a change of a link without crossing inside disjoint
discs, with framings along the fibres, multiplies the class by one loop value for each circle
over the discs. Hence two such links that agree outside the discs and join the points of each rim
alike have classes proportional with powers of the loop value.

## Main results

* `Canon.FramedLink.IsDiscChange.mk_eq_pow_smul`
* `Canon.FramedLink.pow_smul_mk_eq_of_sameJoins`
-/

noncomputable section

open Set Function Bundle Module
open scoped Manifold ContDiff

namespace Canon

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {F : Type*} [TopologicalSpace F] [ChartedSpace H F] [IsManifold I ∞ F] [T2Space F]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  {H' : Type*} [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H' M] [IsManifold J ∞ M] [T2Space M]
  {o : ManifoldOrientation J M} {p : M → F}

namespace FramedLink

variable {k : ℕ} {W : Fin k → FibreWindow I o p} {L L' : FramedLink J M}

omit [FiniteDimensional ℝ E] [IsManifold I ∞ F] in
/-- Removing from a link without crossing its circles over some discs leaves the rims and their
pairings and the shadow outside smaller discs. -/
theorem exists_sublink_without_circles (hp : ContMDiff J I ∞ p) (W : Fin k → FibreWindow I o p)
    (hdisj : Pairwise (Disjoint on fun j => (W j).closedDisc 1))
    (ht : ∀ j, (W j).IsTransverseToRim L) (r : ℝ) :
    ∃ L₁ : FramedLink J M, L₁.support ⊆ L.support ∧
      (∀ j, (W j).IsTransverseToRim L₁ ∧ (W j).discCircles L₁ = 0 ∧ (W j).rim L₁ = (W j).rim L ∧
        (W j).HasSamePairing L L₁) ∧
      ∃ r' : ℝ, |r| ≤ r' ∧ (r ^ 2 < 1 → r' < 1) ∧
        p '' L.image \ ⋃ j, (W j).closedDisc r' = p '' L₁.image \ ⋃ j, (W j).closedDisc r' := by
  classical
  set keep := {i : Fin L.numComponents // ∀ j, ¬range (L.curve i) ⊆ (W j).openTube 1}
  let e : Fin (Fintype.card keep) ≃ keep := (Fintype.equivFin keep).symm
  let L₁ : FramedLink J M :=
    { numComponents := Fintype.card keep
      band := fun a => L.band (e a).1
      isFramedLinkBand :=
        ⟨fun a => L.isFramedLinkBand.smooth _, fun a => L.isFramedLinkBand.periodic _,
          fun a b u v h => ⟨e.injective (Subtype.ext (L.isFramedLinkBand.injective _ _ u v h).1),
            (L.isFramedLinkBand.injective _ _ u v h).2⟩,
          fun a => L.isFramedLinkBand.independent _⟩ }
  have hsupp : L₁.support ⊆ L.support :=
    iUnion_subset fun a => range_subset_iff.2 fun t => mem_iUnion.2 ⟨(e a).1, t, rfl⟩
  have hsub : L₁.image ⊆ L.image := image_mono hsupp
  have hkeep : ∀ {i}, (∀ j, ¬range (L.curve i) ⊆ (W j).openTube 1) → ∀ t, L.curve i t ∈ L₁.image :=
    fun {i} hi t => mem_image_iff.2 ⟨e.symm ⟨i, hi⟩, t, by
      show L.curve (e (e.symm ⟨i, hi⟩)).1 t = _
      rw [e.apply_symm_apply]⟩
  have hrimkeep : ∀ {j i t}, L.curve i t ∈ (W j).rim L →
      ∀ j', ¬range (L.curve i) ⊆ (W j').openTube 1 := fun {j i t} hy j' hi => by
    rcases eq_or_ne j' j with rfl | hne
    · exact (((W j').rim_eq L).subset hy).2 (hi ⟨t, rfl⟩)
    · exact (hdisj hne).notMem_of_mem_left
        (((W j').tube_eq_preimage 1).subset ((W j').openTube_subset_tube 1 (hi ⟨t, rfl⟩)))
        (((W j).tube_eq_preimage 1).subset ((W j).rim_subset L hy).2)
  have hrim : ∀ j, (W j).rim L₁ = (W j).rim L := fun j => by
    refine (inter_subset_inter_left _ hsub).antisymm fun y hy => ?_
    obtain ⟨i, t, rfl⟩ := mem_image_iff.1 hy.1
    exact ⟨hkeep (hrimkeep hy) t, hy.2⟩
  refine ⟨L₁, hsupp, fun j => ⟨fun a t h => ht j (e a).1 t ((hrim j).subset h), ?_, hrim j,
    fun y hy z _ => ?_⟩, ?_⟩
  · rw [FibreWindow.discCircles, ncard_eq_zero, eq_empty_iff_forall_notMem]
    exact fun a ha => (e a).2 j ha
  · obtain ⟨i, t₀, σ, u₁, -, -, -, rfl, -, -, hcomp⟩ := (W j).exists_rimArc hp.continuous (ht j) hy
    have hmem := mem_connectedComponentIn (F := L.image ∩ (W j).tube 1) ((W j).rim_subset L hy)
    refine ⟨fun h => ?_, fun h => connectedComponentIn_mono _ (inter_subset_inter_left _ hsub) h⟩
    refine (isPreconnected_connectedComponentIn (x := L.curve i t₀)
      (F := L.image ∩ (W j).tube 1)).subset_connectedComponentIn hmem ?_ h
    refine fun v hv => ⟨?_, (connectedComponentIn_subset _ _ hv).2⟩
    obtain ⟨u, -, rfl⟩ := hcomp.subset hv
    exact hkeep (hrimkeep hy) _
  -- the circles stay over smaller discs
  have hcirc : ∃ r₀ : ℝ, 0 ≤ r₀ ∧ r₀ < 1 ∧
      ∀ j i, range (L.curve i) ⊆ (W j).openTube 1 → range (L.curve i) ⊆ (W j).tube r₀ := by
    have h : ∀ q : Fin k × Fin L.numComponents, ∃ a : ℝ, 0 ≤ a ∧ a < 1 ∧
        (range (L.curve q.2) ⊆ (W q.1).openTube 1 → range (L.curve q.2) ⊆ (W q.1).tube a) :=
      fun q => by
      set g := fun u => axisDistSq ((W q.1).coord L q.2 u)
      by_cases hq : range (L.curve q.2) ⊆ (W q.1).openTube 1
      · have hm : ∀ u, p (L.curve q.2 u) ∈ range (W q.1).base := fun u =>
          (W q.1).proj_mem_range_of_mem_tube ((W q.1).openTube_subset_tube 1 (hq ⟨u, rfl⟩))
        have hg : Continuous g := continuous_iff_continuousAt.2 fun u =>
          contDiff_axisDistSq.continuous.continuousAt.comp
            ((W q.1).contDiffAt_coord L (hm u)).continuousAt
        obtain ⟨u₀, -, hu₀⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.2 (zero_le_one' ℝ))
          hg.continuousOn
        have hmax : ∀ u, g u ≤ g u₀ := fun u => by
          obtain ⟨v, hv, ev⟩ := Periodic.exists_mem_Ico₀
            (show Periodic g 1 from fun u =>
              congrArg axisDistSq ((W q.1).periodic_coord L q.2 u)) one_pos u
          exact ev ▸ hu₀ (Ico_subset_Icc_self hv)
        have h0 : g u₀ < 1 := by
          obtain ⟨x, hx, ex⟩ := hq ⟨u₀, rfl⟩
          rw [← (W q.1).space_coord L (hm u₀)] at ex
          simpa [g, (W q.1).isPositiveEmbedding.1.injective ex] using hx
        have hg0 : 0 ≤ g u₀ := by simp only [g, axisDistSq]; positivity
        refine ⟨Real.sqrt (g u₀), Real.sqrt_nonneg _, ?_, fun _ => ?_⟩
        · rw [Real.sqrt_lt' one_pos]; simpa using h0
        · rintro _ ⟨u, rfl⟩
          exact ⟨_, by simpa [Real.sq_sqrt hg0] using hmax u, (W q.1).space_coord L (hm u)⟩
      · exact ⟨0, le_rfl, one_pos, fun h => absurd h hq⟩
    choose a ha0 ha1 hasub using h
    obtain ⟨b, hb, hb'⟩ : ∃ b : ℝ, (0 ≤ b ∧ b < 1) ∧ ∀ q, a q ≤ b := by
      rcases isEmpty_or_nonempty (Fin k × Fin L.numComponents) with h | h
      · exact ⟨0, ⟨le_rfl, one_pos⟩, fun q => h.elim q⟩
      · obtain ⟨q, hq⟩ := Finite.exists_max a
        exact ⟨a q, ⟨ha0 q, ha1 q⟩, hq⟩
    exact ⟨b, hb.1, hb.2, fun j i hi => (hasub (j, i) hi).trans
      ((W j).tube_mono (pow_le_pow_left₀ (ha0 _) (hb' _) 2))⟩
  obtain ⟨r₀, hr₀0, hr₀1, hr₀⟩ := hcirc
  refine ⟨max |r| r₀, le_max_left _ _, fun hr => max_lt ((sq_lt_one_iff_abs_lt_one r).1 hr) hr₀1,
    Subset.antisymm ?_ (sdiff_subset_sdiff_left (image_mono hsub))⟩
  rintro _ ⟨⟨y, hy, rfl⟩, hn⟩
  obtain ⟨i, t, rfl⟩ := mem_image_iff.1 hy
  refine ⟨⟨_, hkeep (fun j hi => hn (mem_iUnion.2 ⟨j, ?_⟩)) t, rfl⟩, hn⟩
  exact ((W j).tube_eq_preimage _).subset ((W j).tube_mono
    (pow_le_pow_left₀ hr₀0 (le_max_right |r| r₀) 2) (hr₀ j i hi ⟨t, rfl⟩))

variable [SecondCountableTopology M] {s : F → M} {R : Type*} [CommRing R] {A : Rˣ}

open Skein in
/-- A change of a link without crossing in discs multiplies its class by one loop value for each
circle over the discs, if both links are framed along the fibres. -/
theorem IsDiscChange.mk_eq_pow_smul (h : IsDiscChange W L L')
    (hps : IsIntervalBundleWithZeroSection I J p s) (hE : finrank ℝ E = 2) (x : F)
    (hL : L.IsRegularShadow I p) (hL' : L'.IsRegularShadow I p) (hc : L.shadowCrossings p = ∅)
    (hv : ∀ z ∈ L.support, differential J I p z.proj z.2 = 0)
    (hv' : ∀ z ∈ L'.support, differential J I p z.proj z.2 = 0) :
    SkeinModule.mk o R A L =
      (-(A : R) ^ 2 - (↑A⁻¹ : R) ^ 2) ^ (∑ j, (W j).discCircles L) •
        SkeinModule.mk o R A L' := by
  obtain ⟨w⟩ := nonempty_turnForms (by rw [hps.finrank_eq x, hE] : finrank ℝ E' = 3) o
  have hb := isBracketBase_baseValue hps hE A w
  obtain ⟨f, hinj, hf⟩ := hb.exists_injective_linearMap hE hps
  refine hinj ?_
  have := hb W L L' (fun _ => subset_univ _) hL hL' hc h
  rw [changeFactor, halfTurns_eq_zero_of_vertical hps.isLineFibred w hv,
    halfTurns_eq_zero_of_vertical hps.isLineFibred w hv'] at this
  rw [map_smul, hf _ hL, hf _ hL', bracket_of_shadowCrossings_eq_empty hc,
    bracket_of_shadowCrossings_eq_empty (h.crossings ▸ hc)]
  simpa using this

/-- Two links without crossing that agree outside disjoint discs, join the points of each rim
alike and are framed along the fibres have classes that become equal after multiplying each by
the loop values of the circles of the other. -/
theorem pow_smul_mk_eq_of_sameJoins (hps : IsIntervalBundleWithZeroSection I J p s)
    (hE : finrank ℝ E = 2) (x : F) (hdisj : Pairwise (Disjoint on fun j => (W j).closedDisc 1))
    {r : ℝ} (hr : r ^ 2 < 1)
    (hsh : p '' L.image \ ⋃ j, (W j).closedDisc r = p '' L'.image \ ⋃ j, (W j).closedDisc r)
    (hL : L.IsRegularShadow I p) (hL' : L'.IsRegularShadow I p)
    (hc : L.shadowCrossings p = ∅) (hc' : L'.shadowCrossings p = ∅)
    (hv : ∀ z ∈ L.support, differential J I p z.proj z.2 = 0)
    (hv' : ∀ z ∈ L'.support, differential J I p z.proj z.2 = 0)
    (ht : ∀ j, (W j).IsTransverseToRim L) (ht' : ∀ j, (W j).IsTransverseToRim L')
    (hpair : ∀ j, ∀ y ∈ (W j).rim L, ∀ z ∈ (W j).rim L, ∀ y' ∈ (W j).rim L',
      ∀ z' ∈ (W j).rim L', p y = p y' → p z = p z' →
      ((W j).IsJoined L y z ↔ (W j).IsJoined L' y' z')) :
    (-(A : R) ^ 2 - (↑A⁻¹ : R) ^ 2) ^ (∑ j, (W j).discCircles L') • SkeinModule.mk o R A L =
      (-(A : R) ^ 2 - (↑A⁻¹ : R) ^ 2) ^ (∑ j, (W j).discCircles L) •
        SkeinModule.mk o R A L' := by
  have hp := hps.isLineFibred.contMDiff
  obtain ⟨L₁, hsupp, hW₁, r', hrr', hr'1, hsh₁⟩ :=
    exists_sublink_without_circles hp W hdisj ht' r
  have hsub : L₁.image ⊆ L'.image := image_mono hsupp
  have hc₁ : L₁.shadowCrossings p = ∅ := eq_empty_of_forall_notMem
    fun _ ⟨y, hy, z, hz, hne, ey, ez⟩ =>
      hne (injOn_of_shadowCrossings_eq_empty hc' (hsub hy) (hsub hz) (ey.trans ez.symm))
  have hreg₁ := hL'.of_image_subset hp hsub
  have hsimple : ∀ {T : FramedLink J M}, T.shadowCrossings p = ∅ →
      ∀ j, (W j).IsSimpleOverDisc T := fun hT j =>
    (injOn_of_shadowCrossings_eq_empty hT).mono inter_subset_left
  have hr' : r' ^ 2 < 1 := by
    rw [sq_lt_one_iff_abs_lt_one, abs_of_nonneg ((abs_nonneg r).trans hrr')]; exact hr'1 hr
  have hmono : (⋃ j, (W j).closedDisc r) ⊆ ⋃ j, (W j).closedDisc r' :=
    iUnion_mono fun j => (W j).closedDisc_mono
      (sq_abs r ▸ pow_le_pow_left₀ (abs_nonneg r) hrr' 2)
  have h' : IsDiscChange W L' L₁ :=
    ⟨hdisj, ⟨r', hr', hsh₁⟩, hc'.trans hc₁.symm, fun y hy => absurd hy (hc' ▸ id),
      fun j => ⟨hsimple hc' j, hsimple hc₁ j, ht' j, (hW₁ j).1, fun y hy z hz y' hy' z' hz' ey ez =>
        by
        have hinj := injOn_of_shadowCrossings_eq_empty hc'
        rw [hinj hy.1 (hsub hy'.1) ey, hinj hz.1 (hsub hz'.1) ez]
        exact (hW₁ j).2.2.2 y' ((hW₁ j).2.2.1.subset hy') z' ((hW₁ j).2.2.1.subset hz'),
        (hW₁ j).2.1⟩⟩
  have h : IsDiscChange W L L₁ := by
    refine ⟨hdisj, ⟨r', hr', ?_⟩, hc.trans hc₁.symm, fun y hy => absurd hy (hc ▸ id), fun j =>
      ⟨hsimple hc j, hsimple hc₁ j, ht j, (hW₁ j).1, fun y hy z hz y' hy' z' hz' ey ez => ?_,
        (hW₁ j).2.1⟩⟩
    · rw [← hsh₁, ← union_eq_self_of_subset_left hmono, ← sdiff_sdiff, ← sdiff_sdiff, hsh]
    · exact (hpair j y hy z hz y' ((hW₁ j).2.2.1.subset hy') z' ((hW₁ j).2.2.1.subset hz')
        ey ez).trans
        ((hW₁ j).2.2.2 y' ((hW₁ j).2.2.1.subset hy') z' ((hW₁ j).2.2.1.subset hz'))
  have hv₁ : ∀ z ∈ L₁.support, differential J I p z.proj z.2 = 0 := fun z hz => hv' z (hsupp hz)
  rw [h.mk_eq_pow_smul hps hE x hL hreg₁ hc hv hv₁, h'.mk_eq_pow_smul hps hE x hL' hreg₁ hc' hv'
    hv₁, smul_comm]

end FramedLink

end Canon
