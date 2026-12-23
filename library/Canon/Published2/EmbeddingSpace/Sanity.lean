import Canon.FactorizationHomology.SurfaceOperad
import Canon.Lemmas.Links2.EmbeddingSpace.LocalSign
import Canon.Published2.EmbeddingSpace

/-!
# Tests of the spaces of embeddings
-/

namespace Published2.EmbeddingSpace.Sanity

open Topology
open scoped Manifold ContDiff
open Manifold (Orientation)

variable {n : ℕ} {H₁ H₂ H₃ : Type*} [TopologicalSpace H₁] [TopologicalSpace H₂]
  [TopologicalSpace H₃] {I₁ : ModelWithCorners ℝ (EuclideanSpace ℝ (Fin n)) H₁}
  {I₂ : ModelWithCorners ℝ (EuclideanSpace ℝ (Fin n)) H₂}
  {I₃ : ModelWithCorners ℝ (EuclideanSpace ℝ (Fin n)) H₃}
  {P N M : Type*} [TopologicalSpace P] [ChartedSpace H₁ P] [IsManifold I₁ 1 P]
  [TopologicalSpace N] [ChartedSpace H₂ N] [IsManifold I₂ 1 N]
  [TopologicalSpace M] [ChartedSpace H₃ M] [IsManifold I₃ 1 M]
  {K L : Type*} [TopologicalSpace K] [TopologicalSpace L]
  {oP : Orientation I₁ P} {oN : Orientation I₂ N} {oM : Orientation I₃ M}

/-- An open embedding of copies of `ℝⁿ` preserves orientation exactly when it has local degree one
at every point. -/
theorem isOrientedEmbedding_euclidean_iff {e : K × EuclideanSpace ℝ (Fin n) → M} :
    IsOrientedEmbedding (Orientation.euclidean n) oM e ↔
      IsOpenEmbedding e ∧ ∀ k y, oM.HasLocalSign (fun z => e (k, z)) y 1 :=
  ⟨fun h => ⟨h.1, fun k y => h.2 k id y continuousAt_id (hasLocalSign_id y)⟩,
    fun h => ⟨h.1, fun k _ _ hf hs => hasLocalSign_comp hf hs (h.2 k _)⟩⟩

/-- The same for copies of an open subset `D` of `ℝⁿ`, for instance of the unit ball: near each
point of `D` the embedding is the restriction of a map of local degree one. -/
theorem isOrientedEmbedding_opens_iff {D : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin n))}
    {e : K × D → M} :
    IsOrientedEmbedding ((Orientation.euclidean n).restrictOpens D) oM e ↔
      IsOpenEmbedding e ∧ ∀ (k : K) (y : D), ∃ g : EuclideanSpace ℝ (Fin n) → M,
        (∀ z : D, g z = e (k, z)) ∧ oM.HasLocalSign g y 1 := by
  classical
  refine ⟨fun h => ⟨h.1, fun k y => ?_⟩, fun h => ⟨h.1, fun k f y hf hs => ?_⟩⟩
  · let f : EuclideanSpace ℝ (Fin n) → D := fun z => if hz : z ∈ D then ⟨z, hz⟩ else y
    have hf : ∀ z : D, f z = z := fun z => dif_pos z.2
    have hfe : (fun z => (f z : EuclideanSpace ℝ (Fin n))) =ᶠ[𝓝 y.1] id :=
      Filter.mem_of_superset (D.isOpen.mem_nhds y.2) fun z hz => congrArg Subtype.val (hf ⟨z, hz⟩)
    exact ⟨fun z => e (k, f z), fun z => congrArg (fun w => e (k, w)) (hf z), h.2 k f y
      (IsInducing.subtypeVal.continuousAt_iff.2 (continuousAt_id.congr hfe.symm))
      ((hasLocalSign_id _).congr hfe.symm)⟩
  · obtain ⟨g, hg, hs'⟩ := h.2 k (f y)
    exact (hasLocalSign_comp (f := fun z => (f z : EuclideanSpace ℝ (Fin n)))
      (continuous_subtype_val.continuousAt.comp hf) hs hs').congr
        (Filter.Eventually.of_forall fun z => hg (f z))

/-- Different copies have disjoint images. -/
theorem disjoint_range (e : EmbeddingSpace K oN oM) {k l : K} (h : k ≠ l) :
    Disjoint (Set.range fun x => e.1 (k, x)) (Set.range fun x => e.1 (l, x)) := by
  rw [Set.disjoint_left]
  rintro _ ⟨x, rfl⟩ ⟨y, hy⟩
  exact h (Prod.ext_iff.1 (e.2.1.injective hy)).1.symm

/-- A family of embeddings is continuous exactly when it is continuous in the parameter and the
point together. -/
theorem continuous_iff [DiscreteTopology K] {T : Type*} [TopologicalSpace T]
    (F : T → EmbeddingSpace K oN oM) :
    Continuous F ↔ Continuous fun p : T × (K × N) => (F p.1).1 p.2 := by
  have := Manifold.locallyCompact_of_finiteDimensional (M := N) I₂
  constructor
  · intro h
    exact continuous_eval.comp
      ((continuous_subtype_val.comp (h.comp continuous_fst)).prodMk continuous_snd)
  · intro h
    exact Continuous.subtype_mk (ContinuousMap.continuous_of_continuous_uncurry _ h) _

/-- The open unit ball of `ℝⁿ`. -/
def unitBall (n : ℕ) : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin n)) :=
  ⟨Metric.ball 0 1, Metric.isOpen_ball⟩

/-- Round discs of the same radius, with centres that are far enough from each other: each is the
image of the open unit ball under a homothety and a translation. -/
theorem isOrientedEmbedding_roundDiscs [DiscreteTopology K] {r : ℝ} (hr : 0 < r)
    {c : K → EuclideanSpace ℝ (Fin n)} (hc : ∀ k l, k ≠ l → 2 * r ≤ dist (c k) (c l)) :
    IsOrientedEmbedding ((Orientation.euclidean n).restrictOpens (unitBall n))
      (Orientation.euclidean n) fun p : K × unitBall n => c p.1 + r • p.2.1 := by
  refine ⟨.of_continuous_injective_isOpenMap (by fun_prop) ?_ ?_, fun k f y hf hs => ?_⟩
  · rintro ⟨k, x⟩ ⟨l, y⟩ h
    have h' : c k + r • x.1 = c l + r • y.1 := h
    obtain rfl : k = l := by
      by_contra hkl
      have h1 := hc k l hkl
      have h2 : c k - c l = r • (y.1 - x.1) := by
        rw [smul_sub, sub_eq_sub_iff_add_eq_add, h', add_comm]
      have h3 : ‖y.1 - x.1‖ < 1 + 1 :=
        (norm_sub_le _ _).trans_lt (add_lt_add (mem_ball_zero_iff.1 y.2) (mem_ball_zero_iff.1 x.2))
      rw [dist_eq_norm, h2, norm_smul, Real.norm_of_nonneg hr.le] at h1
      nlinarith
    exact Prod.ext rfl (Subtype.ext (smul_right_injective _ hr.ne' (add_left_cancel h')))
  · exact isOpenMap_prod_of_discrete_left.2 fun k => (Homeomorph.addLeft (c k)).isOpenMap.comp
      ((Homeomorph.smulOfNeZero r hr.ne').isOpenMap.comp Metric.isOpen_ball.isOpenMap_subtype_val)
  · exact hasLocalSign_comp (f := fun z => (f z : EuclideanSpace ℝ (Fin n)))
      (continuous_subtype_val.continuousAt.comp hf) hs (hasLocalSign_homothety hr (c k) _)

/-- A linear automorphism of `ℝⁿ` is an orientation-preserving embedding exactly when its
determinant is positive. -/
theorem linear_isOrientedEmbedding_iff
    (L : EuclideanSpace ℝ (Fin n) ≃L[ℝ] EuclideanSpace ℝ (Fin n)) :
    IsOrientedEmbedding (Orientation.euclidean n) (Orientation.euclidean n)
      (fun p : Unit × EuclideanSpace ℝ (Fin n) => L p.2) ↔
        0 < LinearMap.det L.toLinearEquiv.toLinearMap := by
  have hL : IsOpenEmbedding fun p : Unit × EuclideanSpace ℝ (Fin n) => L p.2 :=
    (L.toHomeomorph.isOpenEmbedding).comp (Homeomorph.punitProd _).isOpenEmbedding
  refine isOrientedEmbedding_euclidean_iff.trans
    ⟨fun h => ?_, fun h => ⟨hL, fun _ y => Orientation.hasLocalSign_of_det_pos L.toLinearEquiv y h⟩⟩
  by_contra hdet
  have hneg := (not_lt.1 hdet).lt_of_ne L.toLinearEquiv.isUnit_det'.ne_zero
  have h1 := Orientation.HasLocalSign.comp_linear_add (y := 0) L 0 (Or.inr ⟨rfl, hneg⟩)
    (hasLocalSign_id (L 0 + 0))
  have h2 : (Orientation.euclidean n).HasLocalSign L 0 (-1 * 1) :=
    h1.congr (Filter.Eventually.of_forall fun w => add_zero _)
  exact absurd ((h.2 () 0).unique isOpen_univ L.continuous.continuousOn L.injective.injOn
    (Set.mem_univ _) h2) (by norm_num)

section select

variable [DiscreteTopology K] [DiscreteTopology L]

/-- The disc numbered `l` of the restricted embedding is the disc of the embedding numbered
`ι l`. -/
theorem select_apply (ι : L ↪ K) (e : EmbeddingSpace K oN oM) (l : L) (x : N) :
    (select ι e).1 (l, x) = e.1 (ι l, x) :=
  rfl

/-- Keeping all copies changes nothing. -/
theorem select_refl (e : EmbeddingSpace K oN oM) : select (.refl K) e = e :=
  rfl

/-- A disc that is not kept is disjoint from the image of the restricted embedding. -/
theorem disjoint_range_select (ι : L ↪ K) (e : EmbeddingSpace K oN oM) {k : K}
    (hk : k ∉ Set.range ι) :
    Disjoint (Set.range (select ι e).1) (Set.range fun x => e.1 (k, x)) := by
  rw [Set.disjoint_left]
  rintro _ ⟨⟨l, x⟩, rfl⟩ ⟨y, hy⟩
  exact hk ⟨l, (Prod.ext_iff.1 (e.2.1.injective hy)).1.symm⟩

end select

section substitute

variable [DiscreteTopology K] {J : K → Type*} [∀ k, TopologicalSpace (J k)]
  [∀ k, DiscreteTopology (J k)]

/-- The inner disc numbered `j` in the outer disc numbered `k` is embedded by first the inner and
then the outer embedding. -/
theorem substitute_apply (e : EmbeddingSpace K oN oM) (c : ∀ k, EmbeddingSpace (J k) oP oN) (k : K)
    (j : J k) (x : P) : (substitute (e, c)).1 (⟨k, j⟩, x) = e.1 (k, (c k).1 (j, x)) :=
  rfl

end substitute

/-- The composite with an embedding of the target is taken pointwise. -/
theorem pushforward_apply (g : EmbeddingSpace Unit oN oM) (e : EmbeddingSpace K oP oN) (k : K)
    (x : P) : (pushforward g e).1 (k, x) = g.1 ((), e.1 (k, x)) :=
  rfl

/-- The inclusion of an open subset with the restricted orientation is an embedding, so that an
embedding in the open subset is one in the manifold. -/
theorem isOrientedEmbedding_subtypeVal (U : TopologicalSpace.Opens M) :
    IsOrientedEmbedding (oM.restrictOpens U) oM fun p : Unit × U => (p.2 : M) :=
  ⟨U.isOpen.isOpenEmbedding_subtypeVal.comp (Homeomorph.punitProd U).isOpenEmbedding,
    fun _ _ _ _ hs => hs⟩

/-- An oriented embedding of oriented surfaces, which is smooth, is an orientation-preserving
embedding when its source has no boundary. -/
theorem isOrientedEmbedding_surface {N M : FactorizationHomology.Surface.{0} false}
    [BoundarylessManifold N.corners N] (e : N.OrientedEmbedding M) :
    IsOrientedEmbedding N.orientation M.orientation fun p : Unit × N => e.1 p.2 := by
  have he : IsLocalDiffeomorph N.corners M.corners ∞ e.1 := e.2.1.2
  refine ⟨(IsOpenEmbedding.of_continuous_injective_isOpenMap e.1.continuous e.2.1.1
    he.isOpenMap).comp (Homeomorph.punitProd N).isOpenEmbedding, fun _ f y hf hs => ?_⟩
  have hx := BoundarylessManifold.isInteriorPoint (I := N.corners) (x := f y)
  refine hs.comp_differentiable hf hx (e.2.1.mdifferentiableAt _) ?_ (e.2.2 (f y))
  have hT : (extChartAt N.corners (f y)).target ∈ 𝓝 (extChartAt N.corners (f y) (f y)) := by
    rw [← nhdsWithin_eq_nhds.2 (range_mem_nhds_isInteriorPoint hx)]
    exact extChartAt_target_mem_nhdsWithin _
  have hc : ∀ᶠ w in 𝓝 (extChartAt N.corners (f y) (f y)),
      ContinuousAt (e.1 ∘ (extChartAt N.corners (f y)).symm) w := by
    filter_upwards [eventually_mem_nhds_iff.2 hT] with w hw
    exact e.1.continuous.continuousAt.comp ((continuousOn_extChartAt_symm (f y)).continuousAt hw)
  have hS : ∀ᶠ w in 𝓝 (extChartAt N.corners (f y) (f y)),
      (e.1 ∘ (extChartAt N.corners (f y)).symm) w ∈ (extChartAt M.corners (e.1 (f y))).source :=
    hc.self_of_nhds.preimage_mem_nhds (by
      simpa using extChartAt_source_mem_nhds (I := M.corners) (e.1 (f y)))
  filter_upwards [hc, hS] with w hw hw'
  exact ((continuousOn_extChartAt _).continuousAt
    ((isOpen_extChartAt_source _).mem_nhds hw')).comp hw

/-- Two copies of the plane that are mapped onto each other are not embedded. -/
theorem not_isOrientedEmbedding_fold :
    ¬ IsOrientedEmbedding (Orientation.euclidean 2) (Orientation.euclidean 2)
      fun p : Bool × EuclideanSpace ℝ (Fin 2) => p.2 := fun h =>
  absurd (Prod.ext_iff.1 (h.1.injective (a₁ := (true, 0)) (a₂ := (false, 0)) rfl)).1 (by simp)

/-- The reflection of the line is an embedding that does not preserve orientation. -/
theorem not_isOrientedEmbedding_neg :
    ¬ IsOrientedEmbedding (Orientation.euclidean 1) (Orientation.euclidean 1)
      fun p : Unit × EuclideanSpace ℝ (Fin 1) => -p.2 := fun h => by
  have h1 := (linear_isOrientedEmbedding_iff (.neg ℝ)).1 h
  have h2 : (ContinuousLinearEquiv.neg ℝ : EuclideanSpace ℝ (Fin 1) ≃L[ℝ]
      EuclideanSpace ℝ (Fin 1)).toLinearEquiv.toLinearMap = (-1 : ℝ) • LinearMap.id :=
    LinearMap.ext fun x => (neg_one_smul ℝ x).symm
  rw [h2, LinearMap.det_smul, LinearMap.det_id, finrank_euclideanSpace_fin] at h1
  norm_num at h1

/-- The translations of the line form a continuous path of embeddings. -/
theorem exists_continuous_translation :
    ∃ F : ℝ → EmbeddingSpace Unit (Orientation.euclidean 1) (Orientation.euclidean 1),
      Continuous F ∧ ∀ t x i, ((F t).1 ((), x)) i = t + x i := by
  let F (t : ℝ) : EmbeddingSpace Unit (Orientation.euclidean 1) (Orientation.euclidean 1) :=
    ⟨⟨_, (translation_spec (WithLp.toLp 2 fun _ => t)).1.continuous⟩, translation_spec _⟩
  exact ⟨F, (continuous_iff F).2 (by dsimp [F]; fun_prop), fun t x i => rfl⟩

/-- Distinct embeddings of the line in itself have disjoint neighbourhoods. -/
theorem t2Space_line :
    T2Space (EmbeddingSpace Unit (Orientation.euclidean 1) (Orientation.euclidean 1)) :=
  inferInstanceAs (T2Space {_e : C(Unit × EuclideanSpace ℝ (Fin 1), EuclideanSpace ℝ (Fin 1)) // _})

/-- An embedding of two disjoint lines sends their origins to different points. -/
theorem apply_true_ne_apply_false
    (e : EmbeddingSpace Bool (Orientation.euclidean 1) (Orientation.euclidean 1)) :
    e (true, 0) ≠ e (false, 0) := fun h => by
  simpa using congrArg Prod.fst (e.2.1.injective h)

/-- The restriction to all copies is the embedding itself. -/
theorem select_refl_line
    (e : EmbeddingSpace Unit (Orientation.euclidean 1) (Orientation.euclidean 1)) :
    select (.refl Unit) e = e :=
  rfl

/-- Substitution of one embedding of the line in another is composition. -/
theorem substitute_line
    (e c : EmbeddingSpace Unit (Orientation.euclidean 1) (Orientation.euclidean 1))
    (x : EuclideanSpace ℝ (Fin 1)) :
    (substitute (e, fun _ : Unit => c)).1 (⟨(), ()⟩, x) = e.1 ((), c.1 ((), x)) :=
  rfl

/-- The composite of two embeddings of the line in itself. -/
theorem pushforward_line
    (g e : EmbeddingSpace Unit (Orientation.euclidean 1) (Orientation.euclidean 1))
    (x : EuclideanSpace ℝ (Fin 1)) : (pushforward g e).1 ((), x) = g.1 ((), e.1 ((), x)) :=
  rfl

end Published2.EmbeddingSpace.Sanity
