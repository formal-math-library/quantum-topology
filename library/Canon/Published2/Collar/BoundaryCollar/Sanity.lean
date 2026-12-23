import Canon.Lemmas.BordismPresentation.Signature.FourBound.Interior
import Canon.Lemmas.Links2.Collar.BoundaryCollar
import Canon.Lemmas.Manifold.LocalDiffeomorphCodRestrict
import Canon.Lemmas.Skein.CollarActionHeegaard
import Canon.Published2.Collar.BoundaryCollar
import Canon.Published3.Topology.CollarAtInfinity
import Canon.Surface.Torus

/-!
# Tests for collars of the boundary

A collar of the boundary of a compact manifold gives one in the interior, and every collar in this
sense arises so. The collar of the boundary surface of a handlebody in a Heegaard splitting of the
3-sphere is an example. The thickened surface, which has two ends, has an end collar that is not a
collar of the boundary. The collars of the boundary are the smooth collars at infinity that preserve
the orientation. A collar of the boundary fills the manifold above every height, up to a compact
set, and runs out of every compact set; for the empty surface this says that the manifold is
compact.
-/

namespace Published2.Collar.BoundaryCollarSanity

open Set Function Filter Topology
open scoped Manifold ContDiff

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {F : Type*} [TopologicalSpace F]
  [ChartedSpace H F] [IsManifold I ∞ F]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] {H' : Type*} [TopologicalSpace H']
  {I' : ModelWithCorners ℝ E' H'} {M : Type*} [TopologicalSpace M] [ChartedSpace H' M]
  [IsManifold I' ∞ M] {oF : Manifold.Orientation I F} {o : Manifold.Orientation I' M}
  {e : F × ℝ → M}

/-- **The interior of a compact manifold.**  A collar `[0, ∞) × F → W` of the boundary of a compact
manifold `W`, with a boundary `F` of even dimension, gives a collar of the boundary in this sense in
the interior of `W`.  The point at the distance `exp (-t)` from the boundary gets the height `t`. -/
theorem exists_isBoundaryCollar_interior {E H F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] (hE : Even (Module.finrank ℝ E)) [TopologicalSpace H]
    {I : ModelWithCorners ℝ E H} [TopologicalSpace F] [ChartedSpace H F] [IsManifold I ∞ F]
    {oF : Manifold.Orientation I F} (W : BordismB.Bounding I F oF) :
    ∃ (V : TopologicalSpace.Opens W.carrier) (e : F × ℝ → V),
      (V : Set W.carrier) = ((𝓡∂ 1).prod I).interior W.carrier ∧
        (∀ x t, (e (x, t) : W.carrier) = W.collar (Manifold.halfLineMk (Real.exp (-t)), x)) ∧
          IsBoundaryCollar oF (W.orientation.restrictOpens V) e := by
  have := W.compactSpace_boundary
  let V : TopologicalSpace.Opens W.carrier :=
    ⟨((𝓡∂ 1).prod I).interior W.carrier, ModelWithCorners.isOpen_interior (n := ∞) (by simp)⟩
  let g (p : F × ℝ) : EuclideanHalfSpace 1 × F := (Manifold.halfLineMk (Real.exp (-p.2)), p.1)
  have hg (p : F × ℝ) : Manifold.halfLineCoord (g p).1 = Real.exp (-p.2) :=
    Manifold.halfLineCoord_mk_of_nonneg (Real.exp_pos _).le
  have hV (q : EuclideanHalfSpace 1 × F) : W.collar q ∈ V ↔ 0 < Manifold.halfLineCoord q.1 := by
    rw [(Manifold.halfLineCoord_nonneg _).lt_iff_ne', Ne, ← W.collar_mem_boundary_iff _ q.2,
      ← ModelWithCorners.compl_interior, notMem_compl_iff]
    rfl
  have hgV (p : F × ℝ) : W.collar (g p) ∈ V := (hV _).2 (hg p ▸ Real.exp_pos _)
  let e (p : F × ℝ) : V := ⟨W.collar (g p), hgV p⟩
  have he (x : V) {q : EuclideanHalfSpace 1 × F} (h : W.collar q = x) :
      ∃ p, e p = x ∧ Manifold.halfLineCoord q.1 = Real.exp (-p.2) := by
    have h0 := Real.exp_log ((hV q).1 (h ▸ x.2))
    refine ⟨(q.2, -Real.log (Manifold.halfLineCoord q.1)), Subtype.ext ?_, by rw [neg_neg, h0]⟩
    rw [← h]
    refine congrArg W.collar (Prod.ext ?_ rfl)
    simp only [g, neg_neg, h0, Manifold.halfLineMk_coord]
  have hgd : IsLocalDiffeomorph (I.prod 𝓘(ℝ, ℝ)) ((𝓡∂ 1).prod I) ∞ g := fun p =>
    ((Diffeomorph.prodComm I 𝓘(ℝ, ℝ) F ℝ ∞).isLocalDiffeomorph p).comp _ _
      (BordismPresentation.Signature.isLocalDiffeomorph_prod_halfLineMk_exp_neg _)
  have hcd : IsLocalDiffeomorph (I.prod 𝓘(ℝ, ℝ)) ((𝓡∂ 1).prod I) ∞ fun p => W.collar (g p) :=
    fun p => (hgd p).comp _ _ (W.isLocalDiffeomorph_collar _)
  refine ⟨V, e, rfl, fun _ _ => rfl, ⟨Manifold.isLocalDiffeomorph_codRestrict_opens hcd V hgV,
    fun p q h => ?_, ?_, ?_⟩, ?_⟩
  · have h1 := W.injective_collar (congrArg Subtype.val h)
    refine Prod.ext (congrArg Prod.snd h1) (neg_injective (Real.exp_injective ?_))
    rw [← hg, ← hg, h1]
  · have hs : (Manifold.lineOrientation.prod oF).Preserves (-(BordismB.halfLine.prod oF))
        fun p : ℝ × F => (Manifold.halfLineMk (Real.exp (-p.1)), p.2) := by
      rw [← Manifold.Orientation.neg_prod]
      exact BordismPresentation.Signature.reverses_halfLineMk_exp_neg.prodMap (.id _)
        (fun t => MDifferentiableAt.comp (g := Manifold.halfLineMk) (f := fun s => Real.exp (-s)) t
          (Manifold.hasMFDerivAt_halfLineMk (Real.exp_pos _)).mdifferentiableAt
          (Real.differentiable_exp.comp differentiable_neg).differentiableAt.mdifferentiableAt)
        mdifferentiable_id
    have hW := Manifold.Orientation.preserves_neg_neg_iff.2 W.reverses_collar
    rw [Manifold.Orientation.neg_neg] at hW
    intro p
    have hgp : (oF.prod Manifold.lineOrientation).PreservesAt (-(BordismB.halfLine.prod oF)) g p :=
      (hs p.swap).comp (Manifold.Orientation.preserves_prod_swap_of_even oF
        Manifold.lineOrientation (hE.mul_right _) p)
        ((BordismPresentation.Signature.isLocalDiffeomorph_prod_halfLineMk_exp_neg (I := I)
          p.swap).mdifferentiableAt (by simp))
        ((Diffeomorph.prodComm I 𝓘(ℝ, ℝ) F ℝ ∞).mdifferentiable (by simp) p)
    exact .of_comp_left (W.orientation.restrictOpens_preserves V _)
      ((hW _).comp hgp ((W.isLocalDiffeomorph_collar _).mdifferentiableAt (by simp))
        ((hgd p).mdifferentiableAt (by simp)))
      ((contMDiff_subtype_val (n := 1)).mdifferentiable one_ne_zero _)
      ((Manifold.isLocalDiffeomorph_codRestrict_opens hcd V hgV p).mdifferentiableAt (by simp))
  · have hc := W.isOpenEmbedding_collar.continuous
    convert (Manifold.isClosed_image_halfLineCoord_le hc 1).preimage
      (continuous_subtype_val (p := (· ∈ V))) using 1
    ext x
    constructor
    · rintro ⟨p, hp, rfl⟩
      exact ⟨g p, (hg p).trans_le (Real.exp_le_one_iff.2 (neg_nonpos.2 hp)), rfl⟩
    · rintro ⟨q, hq, hqx⟩
      obtain ⟨p, hp, hqp⟩ := he x hqx
      exact ⟨p, neg_nonpos.1 (Real.exp_le_one_iff.1 (hqp.symm.trans_le hq)), hp⟩
  · have h : Subtype.val '' (e '' {p | 0 < p.2})ᶜ =
        (W.collar '' {q | Manifold.halfLineCoord q.1 < 1})ᶜ := by
      ext w
      constructor
      · rintro ⟨x, hx, rfl⟩ ⟨q, hq, hqx⟩
        obtain ⟨p, hp, hqp⟩ := he x hqx
        exact hx ⟨p, neg_lt_zero.1 (Real.exp_lt_one_iff.1 (hqp.symm.trans_lt hq)), hp⟩
      · intro hw
        have hwV : w ∈ V := by
          refine (ModelWithCorners.isInteriorPoint_or_isBoundaryPoint w).resolve_right fun hb =>
            hw ?_
          obtain ⟨q, hq, rfl⟩ := W.boundary_eq.subset hb
          exact ⟨q, (show Manifold.halfLineCoord q.1 = 0 from hq).trans_lt one_pos, rfl⟩
        refine ⟨⟨w, hwV⟩, fun ⟨p, hp, hpw⟩ => hw ⟨g p, ?_, congrArg Subtype.val hpw⟩, rfl⟩
        exact (hg p).trans_lt (Real.exp_lt_one_iff.2 (neg_lt_zero.2 hp))
    rw [Topology.IsEmbedding.subtypeVal.isCompact_iff, h]
    exact (W.isOpenEmbedding_collar.isOpenMap _ (isOpen_lt (Manifold.continuous_halfLineCoord.comp
      continuous_fst) continuous_const)).isClosed_compl.isCompact

/-- **Collars at infinity.** The collars of the boundary are the collars at infinity of `M` that are
smooth and preserve the orientation. -/
theorem isBoundaryCollar_iff_isCollarAtInfinity [T2Space M] :
    IsBoundaryCollar oF o e ↔ Published3.IsCollarAtInfinity e ∧
      IsLocalDiffeomorph (I.prod 𝓘(ℝ, ℝ)) I' ∞ e ∧
        (Skein.thickenedOrientation oF).Preserves o e := by
  refine ⟨fun h => ⟨⟨h.1.isOpenEmbedding, fun t => ?_, h.isCompact_compl⟩, h.1.1, h.1.2.2.1⟩,
    fun h => ⟨⟨h.2.1, h.1.isOpenEmbedding.injective, h.2.2, h.1.isClosed_tail 0⟩,
      h.1.isCompact_compl_tail 0⟩⟩
  have := h.compactSpace
  rcases le_total t 0 with ht | ht
  · have h1 : e '' {p | t ≤ p.2} = e '' {p | 0 ≤ p.2} ∪ e '' (univ ×ˢ Icc t 0) := by
      rw [← image_union]
      congr 1
      ext p
      refine ⟨fun hp => (le_total 0 p.2).imp id fun h0 => ⟨trivial, hp, h0⟩, ?_⟩
      rintro (hp | hp)
      exacts [ht.trans hp, hp.2.1]
    rw [h1]
    exact h.1.2.2.2.union
      ((isCompact_univ.prod isCompact_Icc).image h.1.1.contMDiff.continuous).isClosed
  · have h1 : e '' {p | t ≤ p.2} = e '' {p | 0 ≤ p.2} \ e '' {p | p.2 < t} := by
      rw [← image_sdiff h.1.2.1]
      congr 1
      ext p
      change t ≤ p.2 ↔ 0 ≤ p.2 ∧ ¬ p.2 < t
      rw [not_lt]
      exact ⟨fun hp => ⟨ht.trans hp, hp⟩, And.right⟩
    rw [h1]
    exact h.1.2.2.2.sdiff (h.1.1.isOpenMap _ (isOpen_lt continuous_snd continuous_const))

/-- **The compact manifold.** Every collar of the boundary in this sense is the part in the interior
of a collar of a compact boundary. The part `N` of `M` up to the height `0` is compact, its interior
is a copy `i M` of `M`, and `c` is a homeomorphism of `F × [0, 1)` onto an open neighbourhood of the
boundary of `N`, which is `c (F × {0})`. The point of `i M` at the distance `s` from the boundary
has the height `1 / s - 2` in `M`. -/
theorem exists_compact_collar [T2Space M] (h : IsBoundaryCollar oF o e) :
    ∃ (N : Set M) (i : M → M) (c : F × Ico (0 : ℝ) 1 → N), IsCompact N ∧
      (IsOpenEmbedding i ∧ range i = interior N) ∧ (IsOpenEmbedding c ∧
        ∀ x : N, (x : M) ∈ frontier N ↔ ∃ y, c (y, ⟨0, by simp⟩) = x) ∧
          ∀ y (s : Ico (0 : ℝ) 1), 0 < (s : ℝ) → i (e (y, (s : ℝ)⁻¹ - 2)) = c (y, s) := by
  replace h := (isBoundaryCollar_iff_isCollarAtInfinity.1 h).1
  have he := h.isOpenEmbedding
  have hinj := he.injective
  -- the heights, pushed below zero
  let f : ℝ → ℝ := fun t => if t ≤ -1 then t else -(t + 2)⁻¹
  have hf1 : ∀ {t}, t ≤ -1 → f t = t := fun {t} ht => if_pos ht
  have hf2 : ∀ {t}, -1 < t → f t = -(t + 2)⁻¹ := fun {t} ht => if_neg (not_le.2 ht)
  have hf3 : ∀ {t}, -1 < t → -1 < f t := fun {t} ht => by
    rw [hf2 ht, neg_lt_neg_iff]
    exact inv_lt_one_of_one_lt₀ (by linarith)
  have hf0 : ∀ t, f t < 0 := fun t => by
    rcases le_or_gt t (-1) with ht | ht
    · exact (hf1 ht).trans_lt (by linarith)
    · rw [hf2 ht, neg_lt_zero, inv_pos]
      linarith
  have hmono : StrictMono f := fun s t hst => by
    rcases le_or_gt t (-1) with ht | ht
    · rwa [hf1 ht, hf1 (hst.le.trans ht)]
    · rcases le_or_gt s (-1) with hs | hs
      · exact (hf1 hs).trans_lt (hs.trans_lt (hf3 ht))
      · rw [hf2 ht, hf2 hs, neg_lt_neg_iff]
        exact inv_strictAnti₀ (by linarith) (by linarith)
  have hrange : range f = Iio 0 := by
    refine Subset.antisymm (range_subset_iff.2 hf0) fun s hs => ?_
    rcases le_or_gt s (-1) with h1 | h1
    · exact ⟨s, hf1 h1⟩
    · have h2 : 1 < (-s)⁻¹ := one_lt_inv₀ (neg_pos.2 hs) |>.2 (by linarith)
      refine ⟨(-s)⁻¹ - 2, ?_⟩
      rw [hf2 (by linarith), sub_add_cancel, inv_inv, neg_neg]
  have hfe : IsOpenEmbedding f := by
    have : OrdConnected (range f) := hrange ▸ ordConnected_Iio
    exact ⟨hmono.isEmbedding_of_ordConnected this, hrange ▸ isOpen_Iio⟩
  -- the manifold, pushed below the height zero
  let i : M → M := extend e (fun p => e (p.1, f p.2)) id
  have hie : ∀ p : F × ℝ, i (e p) = e (p.1, f p.2) := fun p => hinj.extend_apply _ _ _
  have hid : ∀ {x}, x ∉ e '' {p | -1 ≤ p.2} → i x = x := fun {x} hx => by
    by_cases h1 : ∃ p, e p = x
    · obtain ⟨p, rfl⟩ := h1
      rw [hie, hf1 (not_le.1 fun h2 => hx ⟨p, h2, rfl⟩).le]
    · exact extend_apply' _ _ _ h1
  have hmem : ∀ x, i x ∈ range e ↔ x ∈ range e := fun x => by
    refine ⟨fun h1 => ?_, ?_⟩
    · by_contra h2
      rw [hid fun ⟨p, _, h3⟩ => h2 ⟨p, h3⟩] at h1
      exact h2 h1
    · rintro ⟨p, rfl⟩
      exact ⟨_, (hie p).symm⟩
  have hnhds : ∀ x, map i (𝓝 x) = 𝓝 (i x) := fun x => by
    by_cases hx : x ∈ e '' {p | -1 ≤ p.2}
    · obtain ⟨p, -, rfl⟩ := hx
      rw [← he.map_nhds_eq, map_map, hie]
      have h1 : i ∘ e = e ∘ Prod.map id f := funext hie
      rw [h1, (he.comp (IsOpenEmbedding.id.prodMap hfe)).map_nhds_eq]
      rfl
    · have h1 : i =ᶠ[𝓝 x] id :=
        mem_of_superset ((h.isClosed_tail (-1)).isOpen_compl.mem_nhds hx) fun y hy => hid hy
      rw [map_congr h1, map_id, h1.eq_of_nhds]
      rfl
  have hi : Injective i := fun x y hxy => by
    by_cases hx : x ∈ range e
    · have hy := (hmem y).1 (hxy ▸ (hmem x).2 hx)
      obtain ⟨⟨p, rfl⟩, q, rfl⟩ := And.intro hx hy
      rw [hie, hie] at hxy
      have h1 := hinj hxy
      rw [Prod.mk.injEq] at h1
      rw [Prod.ext h1.1 (hmono.injective h1.2)]
    · have hy := fun h1 => hx ((hmem x).1 (hxy ▸ (hmem y).2 h1))
      rwa [hid fun ⟨p, _, h3⟩ => hx ⟨p, h3⟩, hid fun ⟨p, _, h3⟩ => hy ⟨p, h3⟩] at hxy
  have hcl : closure (e '' {p | 0 < p.2}) = e '' {p | 0 ≤ p.2} := by
    refine Subset.antisymm (closure_minimal (image_mono fun p (hp : 0 < p.2) => hp.le)
      (h.isClosed_tail 0)) ?_
    have h1 : {p : F × ℝ | 0 ≤ p.2} = closure {p | 0 < p.2} := by
      have := (isOpenMap_snd (X := F) (Y := ℝ)).preimage_closure_eq_closure_preimage
        continuous_snd (Ioi 0)
      rwa [closure_Ioi] at this
    rw [h1]
    exact image_closure_subset_closure_image he.continuous
  have hop : IsOpen (e '' {p | 0 < p.2}) :=
    he.isOpenMap _ (isOpen_lt continuous_const continuous_snd)
  let c : F × Ico (0 : ℝ) 1 → ↥(e '' {p | 0 < p.2})ᶜ := fun p => ⟨e (p.1, -p.2), by
    rintro ⟨q, hq, h1⟩
    rw [hinj h1] at hq
    exact (neg_nonpos.2 p.2.2.1).not_gt hq⟩
  refine ⟨(e '' {p | 0 < p.2})ᶜ, i, c, h.isCompact_compl_tail 0,
    ⟨.of_continuous_injective_isOpenMap (continuous_iff_continuousAt.2 fun x => (hnhds x).le) hi
      (isOpenMap_iff_nhds_le.2 fun x => (hnhds x).ge), ?_⟩, ⟨⟨?_, ?_⟩, fun x => ?_⟩,
    fun y s hs => ?_⟩
  · rw [interior_compl, hcl]
    refine Subset.antisymm (range_subset_iff.2 fun x => ?_) fun x hx => ?_
    · rintro ⟨q, hq, h1⟩
      obtain ⟨p, rfl⟩ := (hmem x).1 ⟨q, h1⟩
      rw [hie] at h1
      rw [hinj h1] at hq
      exact (hf0 p.2).not_ge hq
    · by_cases h1 : x ∈ range e
      · obtain ⟨p, rfl⟩ := h1
        have h2 : p.2 < 0 := not_le.1 fun h2 => hx ⟨p, h2, rfl⟩
        obtain ⟨t, ht⟩ : p.2 ∈ range f := hrange ▸ h2
        exact ⟨e (p.1, t), by rw [hie, ht]⟩
      · exact ⟨x, hid fun ⟨p, _, h3⟩ => h1 ⟨p, h3⟩⟩
  · have h1 : IsEmbedding fun s : Ico (0 : ℝ) 1 => -(s : ℝ) :=
      (Homeomorph.neg ℝ).isEmbedding.comp .subtypeVal
    have h2 : IsEmbedding (Subtype.val ∘ c) := he.isEmbedding.comp (IsEmbedding.id.prodMap h1)
    exact .of_comp (continuous_induced_rng.2 h2.continuous) continuous_subtype_val h2
  · have h1 : range c = Subtype.val ⁻¹' (e '' {p | -1 < p.2}) := by
      ext x
      constructor
      · rintro ⟨p, rfl⟩
        exact ⟨(p.1, -p.2), neg_lt_neg p.2.2.2, rfl⟩
      · rintro ⟨p, hp, h1⟩
        have h2 : p.2 ≤ 0 := not_lt.1 fun h2 => x.2 ⟨p, h2, h1⟩
        exact ⟨(p.1, ⟨-p.2, neg_nonneg.2 h2, neg_lt.1 hp⟩), Subtype.ext (by simpa [c] using h1)⟩
    rw [h1]
    exact (he.isOpenMap _ (isOpen_lt continuous_const continuous_snd)).preimage
      continuous_subtype_val
  · rw [frontier_compl, frontier, hcl, hop.interior_eq]
    refine (and_iff_left x.2).trans ?_
    constructor
    · rintro ⟨p, hp, h1⟩
      have h2 : p.2 = 0 := le_antisymm (not_lt.1 fun h2 => x.2 ⟨p, h2, h1⟩) hp
      have h3 : (p.1, -(0 : ℝ)) = p := Prod.ext rfl (neg_zero.trans h2.symm)
      exact ⟨p.1, Subtype.ext ((congrArg e h3).trans h1)⟩
    · rintro ⟨y, rfl⟩
      exact ⟨(y, 0), le_refl (0 : ℝ), by simp [c]⟩
  · have h1 : 1 < (s : ℝ)⁻¹ := (one_lt_inv₀ hs).2 s.2.2
    change _ = e (y, -(s : ℝ))
    rw [hie, hf2 (by linarith), sub_add_cancel, inv_inv]

/-- **A handlebody.**  The collar of the boundary surface inside the open handlebody of a Heegaard
splitting of the 3-sphere is a collar of the boundary. -/
theorem isBoundaryCollar_heegaard {g : ℕ} (s : WRT.HeegaardSplitting oF g) :
    IsBoundaryCollar oF s.lowerOrientation s.collar := by
  refine ⟨s.isCollarOfEnd_collar, ?_⟩
  have hdisj : Disjoint (s.lower : Set (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1))
      s.upper := by
    have h := s.range_union_range
    rw [s.range_fstEmbedding, s.range_sndEmbedding, ← compl_inter, compl_univ_iff] at h
    rw [disjoint_iff_inter_eq_empty, inter_comm, h]
  have hopen : IsOpen (s.bicollar '' (univ ×ˢ Ioo (-1 / 2 : ℝ) (1 / 2))) :=
    s.isLocalDiffeomorph.isOpenMap _ (isOpen_univ.prod isOpen_Ioo)
  rw [Topology.IsInducing.subtypeVal.isCompact_iff]
  convert (s.upper.isOpen.union hopen).isClosed_compl.isCompact using 1
  ext y
  constructor
  · rintro ⟨q, hq, rfl⟩ (hy | ⟨⟨x, u⟩, ⟨-, hu⟩, hxu⟩)
    · exact disjoint_left.1 hdisj q.2 hy
    · have hu0 : u < 0 := by
        rw [← s.isSplittingCollar.mem_left_iff x u, hxu]
        exact q.2
      obtain ⟨t, rfl⟩ := WRT.exists_lowerCollar_eq (by linarith [hu.1]) hu0
      refine hq ⟨(x, t), ?_, Subtype.ext hxu⟩
      by_contra ht
      rcases (not_lt.1 ht : t ≤ 0).lt_or_eq with h0 | rfl
      · linarith [WRT.lowerCollar_lt_neg_half h0, hu.1]
      · norm_num [WRT.lowerCollar] at hu
  · intro hy
    have hlow : y ∈ s.lower := by
      by_contra hlow
      have h0 : y ∈ s.bicollar '' (univ ×ˢ {0}) := by
        rw [s.image_zero]
        exact fun h => h.elim hlow fun h => hy (Or.inl h)
      obtain ⟨⟨x, u⟩, ⟨-, rfl⟩, hxu⟩ := h0
      exact hy (Or.inr ⟨(x, 0), ⟨mem_univ _, by norm_num⟩, hxu⟩)
    refine ⟨⟨y, hlow⟩, ?_, rfl⟩
    rintro ⟨⟨x, t⟩, ht, hxt⟩
    exact hy (Or.inr ⟨(x, WRT.lowerCollar t), ⟨mem_univ _, WRT.neg_half_lt_lowerCollar ht,
      (WRT.lowerCollar_neg t).trans (by norm_num)⟩, congrArg Subtype.val hxt⟩)

/-- **A solid torus.**  The collar of the boundary torus inside the first solid torus of a splitting
of genus one of the 3-sphere is a collar of the boundary. -/
theorem isBoundaryCollar_solidTorus (s : WRT.HeegaardSplitting Surface.torusOrientation 1) :
    IsBoundaryCollar Surface.torusOrientation s.lowerOrientation s.collar :=
  isBoundaryCollar_heegaard s

/-- The thickened surface has two ends, so that the identity, which is an end collar, is not a
collar of the boundary. -/
theorem not_isBoundaryCollar_id [Nonempty F] (oF : Manifold.Orientation I F) :
    Skein.IsCollarOfEnd oF (Skein.thickenedOrientation oF) (id : F × ℝ → F × ℝ) ∧
      ¬ IsBoundaryCollar oF (Skein.thickenedOrientation oF) (id : F × ℝ → F × ℝ) := by
  refine ⟨Skein.isCollarOfEnd_id oF, fun h => ?_⟩
  obtain ⟨x⟩ := ‹Nonempty F›
  obtain ⟨b, hb⟩ := (h.2.image continuous_snd).bddBelow
  have h1 : min b 0 - 1 ∈ Prod.snd '' (id '' {p : F × ℝ | 0 < p.2})ᶜ := by
    refine ⟨(x, min b 0 - 1), ?_, rfl⟩
    rw [image_id]
    exact not_lt.2 (by linarith [min_le_right b 0] : min b 0 - 1 ≤ 0)
  linarith [hb h1, min_le_left b 0]

/-- The thickened torus has two ends and no collar of the boundary of this kind: the identity, an
end collar, leaves the lower end out. -/
theorem not_isBoundaryCollar_thickenedTorus :
    ¬ IsBoundaryCollar Surface.torusOrientation
      (Skein.thickenedOrientation Surface.torusOrientation)
      (id : (Circle × Circle) × ℝ → (Circle × Circle) × ℝ) :=
  (not_isBoundaryCollar_id Surface.torusOrientation).2

/-- A collar of the boundary for one orientation is none for the opposite orientation. -/
theorem not_isBoundaryCollar_neg [Nonempty F] (h : IsBoundaryCollar oF o e) :
    ¬ IsBoundaryCollar oF (-o) e := by
  intro h'
  obtain ⟨x⟩ := ‹Nonempty F›
  exact (h.1.2.2.1 (x, 0)).not_neg (h'.1.2.2.1 (x, 0))

/-- The manifolds with a collar of the empty boundary are the compact ones. -/
theorem isBoundaryCollar_iff_compactSpace [IsEmpty F] :
    IsBoundaryCollar oF o e ↔ CompactSpace M := by
  have he : ∀ s : Set (F × ℝ), e '' s = ∅ := fun s => by
    rw [image_eq_empty]
    exact eq_empty_of_isEmpty s
  refine ⟨fun h => ⟨by simpa [he] using h.2⟩, fun h => ?_⟩
  exact ⟨⟨fun p => isEmptyElim p.1, fun p => isEmptyElim p.1, fun p => isEmptyElim p.1,
    by rw [he]; exact isClosed_empty⟩, by rw [he, compl_empty]; exact isCompact_univ⟩

/-- Above every height, a collar of the boundary is all of the manifold but for a compact set, and
it runs out of every compact set; this characterises the collars of the boundary. -/
theorem isBoundaryCollar_iff_heights [T2Space M] [LocallyCompactSpace M] [CompactSpace F] :
    IsBoundaryCollar oF o e ↔
      (IsLocalDiffeomorph (I.prod 𝓘(ℝ, ℝ)) I' ∞ e ∧ Injective e ∧
        (Skein.thickenedOrientation oF).Preserves o e) ∧
      (∀ t : ℝ, IsCompact (e '' {p | t < p.2})ᶜ) ∧
      ∀ K : Set M, IsCompact K → ∃ t : ℝ, Disjoint K (e '' {p | t < p.2}) :=
  isBoundaryCollar_iff

end Published2.Collar.BoundaryCollarSanity
