/-
Tests for transversal sections and cross-sections of a vector field.
-/
import Canon.Published3.Dynamics.CrossSection
import Canon.Published3.Dynamics.StableSet
import Canon.Lemmas.Links2.Morse.LevelSurface
import Canon.Lemmas.Links3.Dynamics.EmbeddedSection
import Canon.Lemmas.Links3.Dynamics.Regions
import Mathlib.Dynamics.Flow
import Mathlib.Geometry.Manifold.ContMDiffMFDeriv
import Mathlib.Geometry.Manifold.IntegralCurve.ExistUnique
import Mathlib.Geometry.Manifold.IntegralCurve.Transform

/-!
# Tests for transversal sections and cross-sections

* Near each of its points a transversal section is a cross-section: a trajectory has to leave the
  neighbourhood before it can return.
* In a tube, where each trajectory meets the section at exactly one small time, a transversal
  section is a cross-section.
* The image of an embedding is a transversal section exactly when the embedding is one in the sense
  of `Published2.VectorField.IsTransversalSection`.
* A level surface of a function that the field increases is a cross-section.
* A cross-section of the complement of stable and unstable sets is one of the whole region that
  avoids these sets.
* Examples for the constant field in the plane: a line that the field crosses is a cross-section;
  two such lines are a transversal section, but no cross-section of the plane; a line along the
  field and a point are no transversal sections.
-/

namespace Published3.Dynamics

open Filter Set
open scoped Manifold Topology ContDiff

section General

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {M : Type*} [TopologicalSpace M]
  [ChartedSpace E M] {v : ∀ x : M, TangentSpace 𝓘(ℝ, E) x} {U S : Set M}

/-- The derivative of a smooth function along a continuous field is continuous. -/
theorem continuousAt_mfderiv_apply [IsManifold 𝓘(ℝ, E) 1 M] {g : M → ℝ} {x : M}
    (hg : ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ, ℝ) 1 g x)
    (hv : ContinuousAt (fun x => (⟨x, v x⟩ : TangentBundle 𝓘(ℝ, E) M)) x) :
    ContinuousAt (fun y => (show ℝ from mfderiv 𝓘(ℝ, E) 𝓘(ℝ, ℝ) g y (v y))) x := by
  obtain ⟨u, hu, h1⟩ := (contMDiffAt_iff_contMDiffOn_nhds (by simp)).1 hg
  obtain ⟨o, ho, h2, h3⟩ := mem_nhds_iff.1 hu
  have h4 := (h1.mono ho).continuousOn_tangentMapWithin le_rfl h2.uniqueMDiffOn
  have h5 : ContinuousAt (tangentMapWithin 𝓘(ℝ, E) 𝓘(ℝ, ℝ) g o) ⟨x, v x⟩ :=
    h4.continuousAt ((h2.preimage (FiberBundle.continuous_proj E _)).mem_nhds h3)
  have h6 := ContinuousAt.comp (f := fun x => (⟨x, v x⟩ : TangentBundle 𝓘(ℝ, E) M)) h5 hv
  have h7 := (continuous_snd.comp
    (tangentBundleModelSpaceHomeomorph 𝓘(ℝ, ℝ)).continuous).continuousAt.comp h6
  refine ContinuousAt.congr h7 ?_
  filter_upwards [h2.mem_nhds h3] with y hy
  simp only [Function.comp_apply, tangentMapWithin, mfderivWithin_of_isOpen h2 hy]
  rfl

/-- **Local uniqueness**: each point of a transversal section of a continuous field has an open
neighbourhood in which the section is a cross-section. -/
theorem exists_isCrossSection_of_isTransversalSection [IsManifold 𝓘(ℝ, E) 1 M]
    (hv : Continuous (fun x => (⟨x, v x⟩ : TangentBundle 𝓘(ℝ, E) M)))
    (hS : IsTransversalSection v S) {x : M} (hx : x ∈ S) :
    ∃ W, IsOpen W ∧ x ∈ W ∧ IsCrossSection v W (S ∩ W) := by
  obtain ⟨g, h1, h2, h3⟩ := hS x hx
  -- replace `g` by `-g` if the field decreases it
  wlog h4 : (0 : ℝ) < mfderiv 𝓘(ℝ, E) 𝓘(ℝ, ℝ) g x (v x) generalizing g
  · have h5 : (show ℝ from mfderiv 𝓘(ℝ, E) 𝓘(ℝ, ℝ) (-g) x (v x)) =
        -(show ℝ from mfderiv 𝓘(ℝ, E) 𝓘(ℝ, ℝ) g x (v x)) := by
      rw [mfderiv_neg]
      rfl
    refine this (-g) (contDiff_neg.contMDiff.contMDiffAt.comp x h1) ?_ ?_ ?_
    · exact h5.trans_ne (neg_ne_zero.2 h2)
    · exact h3.mono fun y hy => hy.trans neg_eq_zero.symm
    · exact (neg_pos.2 (lt_of_le_of_ne (not_lt.1 h4) h2)).trans_eq h5.symm
  have h5 := (continuousAt_mfderiv_apply (h1.of_le (by norm_num)) hv.continuousAt).eventually
    (lt_mem_nhds h4)
  obtain ⟨u, hu, k1⟩ := (contMDiffAt_iff_contMDiffOn_nhds (n := 1) (by simp)).1
    (h1.of_le (by norm_num))
  have h6 : ∀ᶠ y in 𝓝 x, MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, ℝ) g y :=
    (eventually_mem_nhds_iff.2 hu).mono fun y hy =>
      (k1.contMDiffAt hy).mdifferentiableAt (by simp)
  obtain ⟨W, h7, h8, h9⟩ := mem_nhds_iff.1 (h3.and (h5.and h6))
  refine ⟨W, h8, h9, fun y hy => ?_, inter_subset_right, fun γ a b hab hγ hW ha hb => ?_⟩
  · obtain ⟨f, k1, k2, k3⟩ := hS y hy.1
    refine ⟨f, k1, k2, ?_⟩
    filter_upwards [k3, h8.mem_nhds hy.2] with z hz hz'
    rw [← hz]
    exact and_iff_left hz'
  · exact eq_of_increasing (fun y hy => (h7 hy).2.2) (fun y hy => (h7 hy).2.1) hab hγ hW
      (((h7 ha.2).1.1 ha.1).trans ((h7 hb.2).1.1 hb.1).symm)

/-- **Level surfaces**: if the field increases a smooth function in an open region, the part of a
level surface in the region is a cross-section.  So the level surfaces of a Morse function between
its critical levels are cross-sections of its gradient. -/
theorem isCrossSection_level {f : M → ℝ} (hU : IsOpen U) (hf : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, ℝ) ∞ f)
    (hv : ∀ x ∈ U, (0 : ℝ) < mfderiv 𝓘(ℝ, E) 𝓘(ℝ, ℝ) f x (v x)) (c : ℝ) :
    IsCrossSection v U {x ∈ U | f x = c} := by
  refine ⟨fun x hx => ⟨fun y => f y - c, ?_, ?_, ?_⟩, fun x hx => hx.1,
    fun γ a b hab hγ hW ha hb => eq_of_increasing (fun x _ => hf.mdifferentiable (by simp) x) hv
      hab hγ hW (ha.2.trans hb.2.symm)⟩
  · exact (contDiff_id.sub contDiff_const).contMDiff.contMDiffAt.comp x (hf x)
  · have h1 : mfderiv 𝓘(ℝ, E) 𝓘(ℝ, ℝ) (fun y => f y - c) x = mfderiv 𝓘(ℝ, E) 𝓘(ℝ, ℝ) f x := by
      exact ((hf.mdifferentiable (by simp) x).hasMFDerivAt.sub
        (hasMFDerivAt_const c x)).mfderiv.trans (sub_zero _)
    rw [h1]
    exact (hv x hx.1).ne'
  · filter_upwards [hU.mem_nhds hx.1] with y hy
    rw [sub_eq_zero]
    exact and_iff_right hy

/-- A trajectory that reaches the stable set of `p` was in it before. -/
theorem mem_stableSet_of_trajectory {p : M} {γ : ℝ → M} {a b : ℝ} (hab : a ≤ b)
    (hγ : IsMIntegralCurveOn γ v (Icc a b)) (hU : ∀ t ∈ Icc a b, γ t ∈ U)
    (hb : γ b ∈ stableSet v U p) : γ a ∈ stableSet v U p := by
  obtain ⟨δ, h1, h2, h3, h4⟩ := hb
  refine ⟨_, isMIntegralCurveOn_glue (c := b - a) ((hγ.comp_add a).mono fun t ht => ?_)
    ((h1.comp_add (-(b - a))).mono fun t ht => ?_) (by simp [h2]), ?_, fun t ht => ?_, ?_⟩
  · have h5 := ht.1
    have h6 := ht.2
    simp only [mem_Ici, mem_Iic, mem_Icc, mem_ofPred_eq] at h5 h6 ⊢
    constructor <;> linarith
  · have h6 := ht.2
    simp only [mem_Ici, mem_ofPred_eq] at h6 ⊢
    linarith
  · simp [hab]
  · split_ifs with h5
    · exact hU _ ⟨by linarith, by linarith⟩
    · exact h3 _ (by linarith)
  · refine (h4.comp (tendsto_atTop_add_const_right _ (-(b - a)) tendsto_id)).congr'
      ((eventually_gt_atTop (b - a)).mono fun t ht => (if_neg (not_le.2 ht)).symm)

/-- A trajectory that starts in the unstable set of `p` stays in it. -/
theorem mem_unstableSet_of_trajectory {p : M} {γ : ℝ → M} {a b : ℝ} (hab : a ≤ b)
    (hγ : IsMIntegralCurveOn γ v (Icc a b)) (hU : ∀ t ∈ Icc a b, γ t ∈ U)
    (ha : γ a ∈ unstableSet v U p) : γ b ∈ unstableSet v U p := by
  obtain ⟨δ, h1, h2, h3, h4⟩ := ha
  refine ⟨_, isMIntegralCurveOn_glue (c := a - b) ((h1.comp_add (b - a)).mono fun t ht => ?_)
    ((hγ.comp_add b).mono fun t ht => ?_) (by simp [h2]), ?_, fun t ht => ?_, ?_⟩
  · have h6 := ht.2
    simp only [mem_Iic, mem_ofPred_eq] at h6 ⊢
    linarith
  · have h5 := ht.1
    have h6 := ht.2
    simp only [mem_Ici, mem_Iic, mem_Icc, mem_ofPred_eq] at h5 h6 ⊢
    constructor <;> linarith
  · rcases hab.eq_or_lt with rfl | hab
    · simp [h2]
    · simp [hab]
  · split_ifs with h5
    · exact h3 _ (by linarith)
    · exact hU _ ⟨by linarith, by linarith⟩
  · refine (h4.comp (tendsto_atBot_add_const_right _ (b - a) tendsto_id)).congr'
      ((eventually_le_atBot (a - b)).mono fun t ht => (if_pos ht).symm)

/-- **Avoiding stable and unstable sets**: a cross-section of the complement of the stable sets of
the points `p i` and the unstable sets of the points `q j` is a cross-section of the whole region
that is disjoint from these sets. -/
theorem isCrossSection_diff_iff {ι κ : Type*} (p : ι → M) (q : κ → M) :
    IsCrossSection v (U \ ((⋃ i, stableSet v U (p i)) ∪ ⋃ j, unstableSet v U (q j))) S ↔
      IsCrossSection v U S ∧
        Disjoint S ((⋃ i, stableSet v U (p i)) ∪ ⋃ j, unstableSet v U (q j)) := by
  constructor
  · intro h
    refine ⟨⟨h.isTransversalSection, h.subset.trans sdiff_subset,
      fun γ a b hab hγ hU ha hb => h.eq_of_mem γ a b hab hγ (fun t ht => ⟨hU t ht, ?_⟩) ha hb⟩,
      disjoint_left.2 fun x hx => (h.subset hx).2⟩
    intro h1
    rcases (mem_union _ _ _).1 h1 with h1 | h1
    · obtain ⟨i, h1⟩ := mem_iUnion.1 h1
      exact (h.subset ha).2 (mem_union_left _ (mem_iUnion.2 ⟨i, mem_stableSet_of_trajectory ht.1
        (hγ.mono (Icc_subset_Icc_right ht.2)) (fun r hr => hU r ⟨hr.1, hr.2.trans ht.2⟩) h1⟩))
    · obtain ⟨i, h1⟩ := mem_iUnion.1 h1
      exact (h.subset hb).2 (mem_union_right _ (mem_iUnion.2 ⟨i, mem_unstableSet_of_trajectory ht.2
        (hγ.mono (Icc_subset_Icc_left ht.1)) (fun r hr => hU r ⟨ht.1.trans hr.1, hr.2⟩) h1⟩))
  · rintro ⟨h, h1⟩
    exact ⟨h.isTransversalSection, fun x hx => ⟨h.subset hx, disjoint_left.1 h1 hx⟩,
      fun γ a b hab hγ hU => h.eq_of_mem γ a b hab hγ fun t ht => (hU t ht).1⟩

end General

section Tube

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {M : Type*}
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) 1 M] [T2Space M]
  {v : ∀ x : M, TangentSpace 𝓘(ℝ, E) x} {U S : Set M}

/-- **Tubes**: let each trajectory in `U` meet `S` at exactly one time of modulus less than `δ`, as
in a flow box. A trajectory that stays in `U` then meets `S` once at most, so that a transversal
section `S` is a cross-section in `U`. -/
theorem isCrossSection_of_tube (hv : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, E).tangent 1
      (fun x => (⟨x, v x⟩ : TangentBundle 𝓘(ℝ, E) M)))
    (φ : Flow ℝ M) (hφ : ∀ x, IsMIntegralCurve (φ · x) v) {δ : ℝ} (hS : IsTransversalSection v S)
    (hSU : S ⊆ U) (hU : ∀ x ∈ U, ∃! t, |t| < δ ∧ φ t x ∈ S) : IsCrossSection v U S := by
  refine ⟨hS, hSU, fun γ a b hab hγ hW ha hb => ?_⟩
  rcases hab.eq_or_lt with h | hlt
  · exact h
  -- the trajectory is one of the flow
  have h1 : ∀ t ∈ Icc a b, γ t = φ (t - (a + b) / 2) (γ ((a + b) / 2)) := by
    have h2 := isMIntegralCurveOn_Ioo_eqOn_of_contMDiff_boundaryless (a := a) (b := b)
      (t₀ := (a + b) / 2) ⟨by linarith, by linarith⟩ hv (hγ.mono Ioo_subset_Icc_self)
      (((hφ (γ ((a + b) / 2))).comp_add (-((a + b) / 2))).isMIntegralCurveOn _) (by simp)
    exact h2.of_subset_closure hγ.continuousOn (Continuous.continuousOn (by fun_prop))
      Ioo_subset_Icc_self (closure_Ioo hlt.ne).ge
  choose! r hr hr' using hU
  have h2 : ∀ t ∈ Icc a b, r (γ t) + t = r (γ a) + a := by
    have : PreconnectedSpace (Icc a b) := Subtype.preconnectedSpace isPreconnected_Icc
    have h3 : IsLocallyConstant fun t : Icc a b => r (γ t) + t := by
      refine (IsLocallyConstant.iff_eventually_eq _).2 fun t => ?_
      have h4 : ∀ᶠ u : Icc a b in 𝓝 t, |r (γ t) - (u - t)| < δ :=
        (Continuous.tendsto (by fun_prop) t).eventually_lt_const (by
          simpa using (hr _ (hW t t.2)).1)
      filter_upwards [h4] with u hu
      have h5 := hr' _ (hW u u.2) _ ⟨hu, ?_⟩
      · linarith
      · have h6 := congrArg (φ (r (γ t))) (h1 t t.2)
        rw [← φ.map_add] at h6
        rw [h1 u u.2, ← φ.map_add, show r (γ t) - (u - t) + (u - (a + b) / 2) =
          r (γ t) + (t - (a + b) / 2) by ring, ← h6]
        exact (hr _ (hW t t.2)).2
    exact fun t ht => h3.apply_eq_of_preconnectedSpace ⟨t, ht⟩ ⟨a, left_mem_Icc.2 hab⟩
  have h3 (t : ℝ) (ht : t ∈ Icc a b) (h : γ t ∈ S) : r (γ t) = 0 := by
    refine (hr' _ (hW t ht) 0 ⟨?_, by simpa using h⟩).symm
    simpa using (abs_nonneg _).trans_lt (hr _ (hW t ht)).1
  have h4 := h2 b (right_mem_Icc.2 hab)
  rw [h3 b (right_mem_Icc.2 hab) hb, h3 a (left_mem_Icc.2 hab) ha] at h4
  linarith

end Tube

section Embeddings

variable {E E' N M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace N] [ChartedSpace E N] [NormedAddCommGroup E'] [NormedSpace ℝ E']
  [FiniteDimensional ℝ E'] [TopologicalSpace M] [ChartedSpace E' M] [IsManifold 𝓘(ℝ, E') ∞ M]
  {κ : N → M} {v : ∀ x : M, TangentSpace 𝓘(ℝ, E') x}

/-- **Sections given by maps**: the image of an embedding of codimension one is a transversal
section exactly when the embedding is one, in the sense of
`Published2.VectorField.IsTransversalSection`. -/
theorem isTransversalSection_range_iff (he : Topology.IsEmbedding κ)
    (hκ : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, E') ∞ κ)
    (hi : ∀ s, Function.Injective (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E') κ s))
    (hd : Module.finrank ℝ E + 1 = Module.finrank ℝ E') :
    IsTransversalSection v (range κ) ↔
      Published2.VectorField.IsTransversalSection 𝓘(ℝ, E) 𝓘(ℝ, E') κ v := by
  constructor
  · refine fun h => Published2.Morse.isTransversalSection_of_eventually_eq_zero (fun s => ?_) hκ hi
      hd
    obtain ⟨g, h1, h2, h3⟩ := h (κ s) (mem_range_self s)
    exact ⟨g, h1.mdifferentiableAt (by simp), h2,
      (hκ.continuous.continuousAt.eventually h3).mono fun y hy => hy.1 (mem_range_self y)⟩
  · rintro h _ ⟨s, rfl⟩
    obtain ⟨g, h1, h2, h3⟩ := exists_eventually_mem_range_iff h he s
    exact ⟨g, h1, fun h0 => one_ne_zero (α := ℝ) (h2.symm.trans h0), h3⟩

end Embeddings

section Examples

/-- A line that the constant field crosses is a cross-section of the plane. -/
theorem isCrossSection_line :
    IsCrossSection (M := ℝ × ℝ) (fun _ => ((1, 0) : ℝ × ℝ)) univ {x | x.1 = 0} := by
  have h := isCrossSection_level (M := ℝ × ℝ) (v := fun _ => ((1, 0) : ℝ × ℝ)) isOpen_univ
    (f := Prod.fst) contDiff_fst.contMDiff (fun x _ => ?_) 0
  · simpa using h
  · rw [mfderiv_eq_fderiv, fderiv_fst]
    exact one_pos (α := ℝ)

/-- Two lines that the constant field crosses are a transversal section. -/
theorem isTransversalSection_lines :
    IsTransversalSection (M := ℝ × ℝ) (fun _ => ((1, 0) : ℝ × ℝ)) {x | x.1 ^ 2 = 1} := fun x hx =>
  ⟨fun x => x.1 ^ 2 - 1, ContDiff.contMDiff (by fun_prop) x, mfderiv_lines_ne_zero hx,
    Eventually.of_forall fun y => sub_eq_zero.symm⟩

/-- A trajectory of the constant field meets both lines: they are no cross-section of the plane. -/
theorem not_isCrossSection_lines :
    ¬ IsCrossSection (M := ℝ × ℝ) (fun _ => ((1, 0) : ℝ × ℝ)) univ {x | x.1 ^ 2 = 1} := by
  intro h
  have h1 : IsMIntegralCurveOn (I := 𝓘(ℝ, ℝ × ℝ)) (fun t : ℝ => ((t, 0) : ℝ × ℝ))
      (fun _ => ((1, 0) : ℝ × ℝ)) (Icc (-1) 1) :=
    isMIntegralCurveOn_iff_hasDerivWithinAt.2 fun t _ =>
      (hasDerivWithinAt_id t _).prodMk (hasDerivWithinAt_const t _ (0 : ℝ))
  have h2 := h.eq_of_mem _ (-1) 1 (by norm_num) h1 (fun _ _ => mem_univ _) (by simp) (by simp)
  norm_num at h2

/-- The derivative of a function along the constant field at the origin. -/
theorem hasDerivAt_of_contMDiffAt {g : ℝ × ℝ → ℝ} (hg : ContMDiffAt 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ) ∞ g 0) :
    HasDerivAt (fun t : ℝ => g (t, 0))
      (show ℝ from mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ) g 0 ((1, 0) : ℝ × ℝ)) 0 := by
  have h1 : HasDerivAt (fun t : ℝ => ((t, 0) : ℝ × ℝ)) (1, 0) 0 :=
    (hasDerivAt_id 0).prodMk (hasDerivAt_const 0 (0 : ℝ))
  rw [mfderiv_eq_fderiv]
  exact (hg.contDiffAt.differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt_of_eq 0 h1 rfl

/-- A line along the constant field is not a transversal section. -/
theorem not_isTransversalSection_axis :
    ¬ IsTransversalSection (M := ℝ × ℝ) (fun _ => ((1, 0) : ℝ × ℝ)) {x | x.2 = 0} := by
  intro h
  obtain ⟨g, h1, h2, h3⟩ := h 0 rfl
  have h4 : Tendsto (fun t : ℝ => ((t, 0) : ℝ × ℝ)) (𝓝 0) (𝓝 0) :=
    Continuous.tendsto' (by fun_prop) _ _ rfl
  have h5 : (fun t : ℝ => g (t, 0)) =ᶠ[𝓝 0] fun _ => 0 :=
    (h4.eventually h3).mono fun t ht => ht.1 rfl
  exact h2 ((hasDerivAt_of_contMDiffAt h1).unique
    ((hasDerivAt_const 0 (0 : ℝ)).congr_of_eventuallyEq h5))

/-- A point of the plane is not a transversal section. -/
theorem not_isTransversalSection_singleton :
    ¬ IsTransversalSection (M := ℝ × ℝ) (fun _ => ((1, 0) : ℝ × ℝ)) {0} := by
  intro h
  obtain ⟨g, h1, h2, h3⟩ := h 0 rfl
  have h4 := hasDerivAt_of_contMDiffAt h1
  set c : ℝ := (show ℝ from mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ) g 0 ((1, 0) : ℝ × ℝ))
  have h5 : ∀ᶠ t in 𝓝[≠] (0 : ℝ), 0 < g (t, 0) / t * c := by
    have := ((hasDerivAt_iff_tendsto_slope.1 h4).mul_const c).eventually
      (lt_mem_nhds (mul_self_pos.2 h2))
    refine this.mono fun t ht => ?_
    have h6 : g (0, 0) = 0 := h3.self_of_nhds.1 rfl
    simpa [slope_def_field, h6] using ht
  -- in a small ball, `g` is continuous and vanishes at the origin only
  obtain ⟨u, hu, h6⟩ := (contMDiffAt_iff_contMDiffOn_nhds (n := 1) (by simp)).1
    (h1.of_le (by norm_num))
  obtain ⟨ε, hε, h7⟩ := Metric.mem_nhds_iff.1 (inter_mem hu h3)
  obtain ⟨δ, hδ, h8⟩ := Metric.mem_nhdsWithin_iff.1 h5
  set t : ℝ := min ε δ / 2
  have ht : 0 < t := half_pos (lt_min hε hδ)
  have h9 : t < min ε δ := half_lt_self (lt_min hε hδ)
  have k0 : ∀ r : ℝ, |r| = t → 0 < g (r, 0) / r * c := fun r hr => h8
    ⟨by simpa [hr] using h9.trans_le (min_le_right _ _), abs_pos.1 (hr ▸ ht)⟩
  have k1 := k0 t (abs_of_pos ht)
  have k2 := k0 (-t) (by rw [abs_neg, abs_of_pos ht])
  -- a path round the origin, on which `g` changes its sign
  set p : ℝ → ℝ × ℝ := fun s => (s * t, (1 - |s|) * t)
  have k3 : MapsTo p (Icc (-1) 1) (Metric.ball 0 ε) := fun s hs => by
    have k4 : |s| ≤ 1 := abs_le.2 hs
    have k5 : 0 ≤ |s| := abs_nonneg s
    rw [mem_ball_zero_iff, Prod.norm_def]
    refine max_lt ?_ ?_ <;> rw [Real.norm_eq_abs, abs_mul, abs_of_pos ht]
    · nlinarith [min_le_left ε δ]
    · rw [abs_of_nonneg (by linarith)]
      nlinarith [min_le_left ε δ]
  have k4 : ContinuousOn (fun s => g (p s) * c) (Icc (-1) 1) :=
    ((h6.continuousOn.mono fun x hx => (h7 hx).1).comp
      (Continuous.continuousOn (by fun_prop)) k3).mul continuousOn_const
  have k5 : g (p (-1)) * c ≤ 0 := by
    have : g (-t, 0) / -t * c = -(g (-t, 0) * c / t) := by ring
    rw [this, neg_pos, div_neg_iff] at k2
    rcases k2 with k2 | k2
    exacts [absurd k2.2 ht.le.not_gt, by simpa [p] using k2.1.le]
  have k6 : 0 ≤ g (p 1) * c := by
    have : g (t, 0) / t * c = g (t, 0) * c / t := by ring
    rw [this, div_pos_iff] at k1
    rcases k1 with k1 | k1
    exacts [by simpa [p] using k1.1.le, absurd k1.2 ht.le.not_gt]
  obtain ⟨s, hs, k7⟩ := intermediate_value_Icc (by norm_num) k4 ⟨k5, k6⟩
  have k8 : p s = 0 := (h7 (k3 hs)).2.2 ((mul_eq_zero.1 k7).resolve_right h2)
  have k9 : s = 0 := (mul_eq_zero.1 (congrArg Prod.fst k8)).resolve_right ht.ne'
  have := congrArg Prod.snd k8
  simp [p, k9, ht.ne'] at this

/-- So it is not a cross-section, although a trajectory meets it once at most. -/
theorem not_isCrossSection_singleton :
    ¬ IsCrossSection (M := ℝ × ℝ) (fun _ => ((1, 0) : ℝ × ℝ)) univ {0} := fun h =>
  not_isTransversalSection_singleton h.isTransversalSection

/-- A line outside a half-plane is not a cross-section of the half-plane. -/
theorem not_isCrossSection_outside :
    ¬ IsCrossSection (M := ℝ × ℝ) (fun _ => ((1, 0) : ℝ × ℝ)) {x | x.1 < 0} {x | x.1 = 0} :=
  fun h => lt_irrefl (0 : ℝ) (h.subset (a := (0, 0)) rfl)

end Examples

end Published3.Dynamics
