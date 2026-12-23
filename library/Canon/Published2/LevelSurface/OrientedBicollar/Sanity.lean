/-
Tests for oriented bicollars of the zero set of a function.
-/
import Canon.Lemmas.Links2.LevelSurface.ExpRadial
import Canon.Lemmas.Manifold.Orientation.Diffeomorph
import Canon.Manifold.BicollarSide
import Canon.Published2.LevelSurface.OrientedBicollar
import Canon.Topology.ThreeManifold.TwoSided

/-!
# Tests for oriented bicollars

* Example: the unit sphere of `ℝ³`, the zero set of `‖y‖² - 1`, with the bicollar `(x, t) ↦ eᵗ • x`.
* Non-examples: the same bicollar with the sphere oriented inwards, for a function with one further
  zero, and for a function that does not change its sign.
* Properties: the zero set is the image of `F × {0}`; it is compact exactly when `F` is; reversing
  the bicollar.
* For a continuous function, the link with the library's smooth bicollars that bound a region and
  with two-sided embeddings.
-/

namespace Published2.LevelSurface.Sanity

open Function Set Topology
open scoped ContDiff Manifold

/-- Example.  The map `(x, t) ↦ eᵗ • x` is an oriented bicollar of the unit sphere of `ℝ³`, given as
the zero set of `‖y‖² - 1` and oriented by the outward normal. -/
theorem isOrientedBicollar_sphere :
    IsOrientedBicollar (Manifold.sphereOrientation 2) (Manifold.Orientation.euclidean 3)
      (fun y => ‖y‖ ^ 2 - 1) expRadial := by
  refine ⟨isLocalDiffeomorph_expRadial, injective_expRadial, preserves_expRadial two_pos even_two,
    sign_expRadial, fun y (hy : ‖y‖ ^ 2 - 1 = 0) => range_expRadial.symm.subset ?_⟩
  rintro rfl
  simp at hy

/-- Non-example.  With the sphere oriented by the inward normal it is no oriented bicollar. -/
theorem not_isOrientedBicollar_neg_sphere :
    ¬ IsOrientedBicollar (-Manifold.sphereOrientation 2) (Manifold.Orientation.euclidean 3)
      (fun y => ‖y‖ ^ 2 - 1) expRadial := by
  rintro ⟨-, -, h, -⟩
  let q : Metric.sphere (0 : EuclideanSpace ℝ (Fin (2 + 1))) 1 × ℝ :=
    (⟨EuclideanSpace.single 0 1, by simp⟩, 0)
  rw [Manifold.Orientation.neg_prod] at h
  exact (h q).not_neg
    (Manifold.Orientation.preserves_neg_neg_iff.2 (preserves_expRadial two_pos even_two) q)

/-- Non-example.  The function `(‖y‖² - 1) * ‖y‖²` has a further zero at the origin, which the
bicollar of the sphere misses. -/
theorem not_isOrientedBicollar_of_further_zero :
    ¬ IsOrientedBicollar (Manifold.sphereOrientation 2) (Manifold.Orientation.euclidean 3)
      (fun y => (‖y‖ ^ 2 - 1) * ‖y‖ ^ 2) expRadial := by
  rintro ⟨-, -, -, -, h⟩
  exact range_expRadial.subset (h (by simp : (0 : EuclideanSpace ℝ (Fin 3)) ∈ _)) rfl

/-- Non-example.  The function `(‖y‖² - 1)²` has the same zeros as `‖y‖² - 1`, but does not change
its sign there. -/
theorem not_isOrientedBicollar_sq :
    ¬ IsOrientedBicollar (Manifold.sphereOrientation 2) (Manifold.Orientation.euclidean 3)
      (fun y => (‖y‖ ^ 2 - 1) ^ 2) expRadial := by
  rintro ⟨-, -, -, h, -⟩
  have := h ⟨EuclideanSpace.single 0 1, by simp⟩ (-1)
  rw [sign_neg neg_one_lt_zero, sign_eq_neg_one_iff] at this
  exact this.not_ge (sq_nonneg _)

section General

variable {EF HF EM HM : Type*} [NormedAddCommGroup EF] [NormedSpace ℝ EF] [FiniteDimensional ℝ EF]
  [TopologicalSpace HF] {J : ModelWithCorners ℝ EF HF}
  [NormedAddCommGroup EM] [NormedSpace ℝ EM] [TopologicalSpace HM] {I : ModelWithCorners ℝ EM HM}
  {F : Type*} [TopologicalSpace F] [ChartedSpace HF F] [IsManifold J 1 F]
  {M : Type*} [TopologicalSpace M] [ChartedSpace HM M] [IsManifold I 1 M]
  {oF : Manifold.Orientation J F} {oM : Manifold.Orientation I M} {h : M → ℝ} {c : F × ℝ → M}

/-- Property.  The bicollar is an open embedding. -/
theorem isOpenEmbedding (hc : IsOrientedBicollar oF oM h c) : IsOpenEmbedding c :=
  .of_continuous_injective_isOpenMap hc.1.contMDiff.continuous hc.2.1
    hc.1.isLocalHomeomorph.isOpenMap

/-- Property.  A point `c (x, t)` of the bicollar is a zero exactly when `t = 0`. -/
theorem apply_eq_zero_iff (hc : IsOrientedBicollar oF oM h c) {x : F} {t : ℝ} :
    h (c (x, t)) = 0 ↔ t = 0 := by
  rw [← sign_eq_zero_iff, hc.2.2.2.1 x t, sign_eq_zero_iff]

/-- Property.  The zero set is the hypersurface `c (F × {0})`. -/
theorem zeroSet_eq (hc : IsOrientedBicollar oF oM h c) : h ⁻¹' {0} = c '' (univ ×ˢ {0}) := by
  refine Subset.antisymm (fun y hy => ?_) ?_
  · obtain ⟨⟨x, t⟩, rfl⟩ := hc.2.2.2.2 hy
    exact ⟨(x, t), ⟨mem_univ _, (apply_eq_zero_iff hc).1 hy⟩, rfl⟩
  · rintro _ ⟨⟨x, t⟩, ⟨-, ht⟩, rfl⟩
    exact (apply_eq_zero_iff hc).2 ht

/-- Property.  The zero set is embedded in `M` by the map `x ↦ c (x, 0)`. -/
theorem range_eq (hc : IsOrientedBicollar oF oM h c) :
    range (fun x => c (x, 0)) = h ⁻¹' {0} := by
  rw [zeroSet_eq hc]
  ext y
  simp

/-- Property.  The level surface is compact exactly when the abstract surface `F` is. -/
theorem isCompact_zeroSet_iff (hc : IsOrientedBicollar oF oM h c) :
    IsCompact (h ⁻¹' {0}) ↔ CompactSpace F := by
  have he : IsEmbedding fun x : F => c (x, 0) :=
    (isOpenEmbedding hc).isEmbedding.comp (isEmbedding_prodMkLeft 0)
  rw [← range_eq hc, ← image_univ, ← he.isCompact_iff, isCompact_univ_iff]

/-- Property.  The function changes its sign: one that is nowhere negative, but has a zero, has no
oriented bicollar. -/
theorem not_isOrientedBicollar_of_nonneg (h0 : ∀ y, 0 ≤ h y) {y : M} (hy : h y = 0) :
    ¬ IsOrientedBicollar oF oM h c := by
  rintro ⟨-, -, -, hs, hz⟩
  obtain ⟨⟨x, t⟩, -⟩ := hz hy
  have := hs x (-1)
  rw [sign_neg neg_one_lt_zero, sign_eq_neg_one_iff] at this
  exact this.not_ge (h0 _)

/-- Property.  The reversed bicollar is one of the function `-h`, with the hypersurface oriented the
other way. -/
theorem reverse (hc : IsOrientedBicollar oF oM h c) :
    IsOrientedBicollar (-oF) oM (-h) fun q => c (q.1, -q.2) := by
  have hneg : IsLocalDiffeomorph (J.prod 𝓘(ℝ, ℝ)) (J.prod 𝓘(ℝ, ℝ)) ∞
      (Prod.map (id : F → F) fun t : ℝ => -t) :=
    (Diffeomorph.prodCongr (Diffeomorph.refl J F ∞)
      (LinearIsometryEquiv.neg ℝ (E := ℝ)).toContinuousLinearEquiv.toDiffeomorph).isLocalDiffeomorph
  have ho : ((-oF).prod Manifold.lineOrientation).Preserves (oF.prod Manifold.lineOrientation)
      (Prod.map (id : F → F) fun t : ℝ => -t) := by
    have := Manifold.Orientation.Preserves.prodMap ((-oF).preservesAt_id) preserves_neg_line
      mdifferentiable_id (mdifferentiable_id.neg)
    rwa [Manifold.Orientation.neg_prod_neg] at this
  refine ⟨fun q => (hneg q).comp I _ (hc.1 (q.1, -q.2)), fun p q hpq => ?_, fun q => ?_,
    fun x t => ?_, fun y hy => ?_⟩
  · have := hc.2.1 hpq
    exact Prod.ext (Prod.ext_iff.1 this).1 (neg_injective (Prod.ext_iff.1 this).2)
  · exact Manifold.Orientation.PreservesAt.comp (hc.2.2.1 _) (ho q)
      ((hc.1.contMDiff _).mdifferentiableAt (by simp))
      ((hneg.contMDiff _).mdifferentiableAt (by simp))
  · change SignType.sign (-h (c (x, -t))) = SignType.sign t
    rw [Left.sign_neg, hc.2.2.2.1 x (-t), Left.sign_neg, neg_neg]
  · obtain ⟨⟨x, t⟩, rfl⟩ := hc.2.2.2.2 (neg_eq_zero.1 hy : h y = 0)
    exact ⟨(x, -t), congrArg (fun s => c (x, s)) (neg_neg t)⟩

/-- Link.  For a continuous function, an oriented bicollar of the zero set is a smooth bicollar
that bounds the region `h < 0`, has the zeros as its middle level, and preserves orientation. -/
theorem isOrientedBicollar_iff (hh : Continuous h) :
    IsOrientedBicollar oF oM h c ↔ Manifold.IsBicollarBounding J I c {y | h y < 0} ∧
      h ⁻¹' {0} = c '' (univ ×ˢ {0}) ∧ (oF.prod Manifold.lineOrientation).Preserves oM c := by
  constructor
  · intro hc
    have hneg : ∀ x t, c (x, t) ∈ {y | h y < 0} ↔ t < 0 := fun x t => by
      rw [mem_ofPred, ← sign_eq_neg_one_iff, hc.2.2.2.1 x t, sign_eq_neg_one_iff]
    refine ⟨⟨hc.1, hc.2.1, isOpen_lt hh continuous_const, ?_, hneg⟩, zeroSet_eq hc, hc.2.2.1⟩
    rw [← zeroSet_eq hc]
    refine Subset.antisymm (frontier_lt_subset_eq hh continuous_const) fun y hy => ?_
    refine ⟨?_, fun hi => (interior_subset hi).ne hy⟩
    obtain ⟨⟨x, t⟩, rfl⟩ := hc.2.2.2.2 hy
    obtain rfl : t = 0 := (apply_eq_zero_iff hc).1 hy
    have hs : Continuous fun s : ℝ => c (x, s) :=
      (isOpenEmbedding hc).continuous.comp (continuous_const.prodMk continuous_id)
    exact mem_closure_of_tendsto (b := 𝓝[<] 0) ((hs.tendsto 0).mono_left nhdsWithin_le_nhds)
      (eventually_nhdsWithin_of_forall fun s hs => (hneg x s).2 hs)
  · rintro ⟨⟨h1, h2, -, -, h5⟩, h6, h7⟩
    have h0 : ∀ x t, h (c (x, t)) = 0 ↔ t = 0 := fun x t => by
      rw [← mem_singleton_iff (b := (0 : ℝ)), ← mem_preimage, h6]
      exact ⟨fun ⟨q, hq, he⟩ => (congrArg Prod.snd (h2 he)).symm.trans hq.2,
        fun ht => ⟨(x, t), ⟨mem_univ _, ht⟩, rfl⟩⟩
    refine ⟨h1, h2, h7, fun x t => ?_, h6.subset.trans (image_subset_range _ _)⟩
    rcases lt_trichotomy t 0 with ht | rfl | ht
    · rw [sign_neg ht, sign_neg ((h5 x t).2 ht)]
    · rw [(h0 x 0).2 rfl]
    · rw [sign_pos ht, sign_pos (lt_of_le_of_ne (not_lt.1 fun hlt => ht.not_gt ((h5 x t).1 hlt))
        (Ne.symm fun he => ht.ne' ((h0 x t).1 he)))]

/-- Link.  For a continuous function, the hypersurface `x ↦ c (x, 0)` is two-sided. -/
theorem isTwoSided (hc : IsOrientedBicollar oF oM h c) (hh : Continuous h) :
    ContinuousMap.IsTwoSided (⟨fun x => c (x, 0), (isOpenEmbedding hc).continuous.comp
      (continuous_id.prodMk continuous_const)⟩ : C(F, M)) := by
  refine ⟨⟨(isOpenEmbedding hc).isEmbedding.comp (isEmbedding_prodMkLeft 0), ?_⟩,
    ⟨⟨c, (isOpenEmbedding hc).continuous⟩, isOpenEmbedding hc, fun _ => rfl⟩⟩
  exact range_eq hc ▸ isClosed_singleton.preimage hh

end General

end Published2.LevelSurface.Sanity
