/-
Tests for canonical neighbourhoods.
-/
import Canon.Lemmas.Links3.RicciFlow.RoundComponent
import Canon.Lemmas.Links3.RicciFlow.ScaledDiameter
import Canon.Lemmas.Links3.RicciFlow.ScaledMetric
import Canon.Lemmas.Links3.RicciFlow.StandardCapRegion
import Canon.Lemmas.Links3.Riemannian.SelfCloseness
import Canon.Published3.RicciFlow.CanonicalNeighbourhood
import Canon.Published3.RicciFlow.Neck.Sanity
import Canon.Riemannian.SphericalSpaceForm.Sanity
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Topology.Compactification.OnePoint.Basic

/-!
# Tests for canonical neighbourhoods

* Caps: a ball about the tip of the standard cap is an `(ε, C)`-cap for all large `C`, and every
  point of the standard cap has a canonical neighbourhood. A closed manifold with a fundamental
  group of more than two elements is no cap after a point has been removed.
* `C`-components: the unit sphere is one for `C > √6 π`, projective space for `C > 6`. A quotient of
  the sphere by a group of order four is none for any `C`, although its curvature is one.
* `ε`-round components: compact components of constant positive curvature. No metric on the
  three-torus is `ε`-round.
* On the unit sphere without a point, which is not compact, no point has a canonical neighbourhood,
  if `ε` is small.
* All these notions do not see the scale of the metric.
-/

namespace Published3.RicciFlow.CanonicalNeighbourhoodSanity

set_option maxSynthPendingDepth 3

open scoped Manifold ContDiff Topology
open Bundle Set TopologicalSpace Topology
open _root_.Riemannian (HasConstantCurvature IsPullbackMetric scaleMetric)
open _root_.Riemannian.StandardCap (capMetric)
open Published3.Riemannian (SectionalCurvatureIn diameter roundMetric scalarCurvatureAt)

/-- Euclidean three-space. -/
private abbrev E3 : Type := EuclideanSpace ℝ (Fin 3)

section Cap

/-- For every quality `ε ≤ 1` a ball about the tip of the standard cap is an `(ε, C)`-cap, for all
large constants `C`. Its core is a smaller ball, and its end is a neck of the cylindrical part. -/
theorem exists_isCap_standardCap {ε : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1) :
    ∃ (ρ : ℝ) (φ : E3 → E3) (C₀ : ℝ), ∃ r ≥ Real.exp (1 / (√2 * ε)),
      capCore ε ⟨Metric.ball 0 ρ, Metric.isOpen_ball⟩ φ = Metric.ball 0 r ∧
      ∀ C ≥ C₀, IsCap (capMetric 3) ε C ⟨Metric.ball 0 ρ, Metric.isOpen_ball⟩ φ := by
  set a := Real.exp (1 / (√2 * ε)) with ha
  obtain ⟨r, hr, h⟩ := exists_closure_ball_subset hε hε1
  have ha0 : 0 < a := Real.exp_pos _
  have ha1 : 1 < a := Real.one_lt_exp_iff.2 (by positivity)
  have hr0 : 0 < r := ha0.trans_le hr
  have hinv : Real.exp (-(1 / (√2 * ε))) = a⁻¹ := Real.exp_neg _
  have hρ : Metric.closedBall (0 : E3) r ⊆ Metric.ball 0 (r * a ^ 2) :=
    Metric.closedBall_subset_ball (lt_mul_of_one_lt_right hr0 (one_lt_pow₀ ha1 two_ne_zero))
  obtain ⟨C₀, hC⟩ := exists_forall_cap_bounds (capMetric 3) (U := Metric.ball (0 : E3) (r * a ^ 2))
    (K := Metric.ball 0 r) (Metric.nonempty_ball.2 (by positivity))
    (Metric.isBounded_ball.isCompact_closure)
    (fun y _ => by
      rw [scalarCurvatureAt_cap_eq_scal]
      exact _root_.Riemannian.StandardCap.scal_capCoord_pos le_rfl y)
    (diameter_ball_cap_ne_top _) (Metric.ball_subset_closedBall.trans hρ) h
  have hN : (fun y : E3 => (r * a) • y) '' standardNeck ε =
      Metric.ball 0 (r * a ^ 2) \ Metric.closedBall 0 r := by
    rw [smul_image_standardNeck (by positivity), hinv, ← ha, mul_inv_cancel_right₀ ha0.ne', sq,
      ← mul_assoc]
    ext x
    simp [and_comm]
  have hclosed : closedCapCore ε ⟨Metric.ball 0 (r * a ^ 2), Metric.isOpen_ball⟩
      (fun y : E3 => (r * a) • y) = Metric.closedBall 0 r := by
    rw [closedCapCore, hN]
    exact sdiff_sdiff_right_self.trans (inter_eq_right.2 hρ)
  have hcore : capCore ε ⟨Metric.ball 0 (r * a ^ 2), Metric.isOpen_ball⟩
      (fun y : E3 => (r * a) • y) = Metric.ball 0 r := by
    rw [capCore, hclosed, interior_closedBall _ hr0.ne']
  refine ⟨r * a ^ 2, fun y => (r * a) • y, C₀, r, hr, hcore, fun C hCC => ?_⟩
  obtain ⟨h1, h2, h3, h4, h5⟩ := hC C hCC
  exact
    { diffeomorphic := Or.inl (nonempty_diffeomorph_ball (by positivity))
      exists_isNeck := ⟨1, isNeck_smul_cap hε (hr.trans (le_mul_of_one_le_right hr0.le ha1.le))⟩
      image_subset := hN ▸ sdiff_subset
      isCompact_closedCapCore := hclosed ▸ isCompact_closedBall 0 r
      closure_capCore := by rw [hcore, hclosed, closure_ball _ hr0.ne']
      exists_frontier_eq := ⟨1, fun y => r • y, isNeck_smul_cap hε hr, by
        rw [smul_image_standardNeck hr0, ← ha]
        rintro x ⟨-, hx⟩
        exact mem_ball_zero_iff.2 (hx.trans (by nlinarith [mul_pos hr0 ha0])), by
        rw [hclosed, frontier_closedBall _ hr0.ne', image_smul, smul_sphere _ _ zero_le_one,
          smul_zero, mul_one, Real.norm_eq_abs, abs_of_pos hr0]⟩
      curvature_pos := fun y _ => by
        rw [scalarCurvatureAt_cap_eq_scal]
        exact _root_.Riemannian.StandardCap.scal_capCoord_pos le_rfl y
      diameter_lt := h1
      curvature_le := h2
      volume_lt := h3
      le_volume := by rwa [hcore]
      derivative_le := h5 }

/-- Let `ε ≤ 1`. For large constants `C` the tip of the standard cap lies in the core of an
`(ε, C)`-cap. -/
theorem exists_isCapPoint_standardCap {ε : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1) :
    ∃ C₀ : ℝ, ∀ C ≥ C₀, IsCapPoint (capMetric 3) ε C 0 := by
  obtain ⟨ρ, φ, C₀, r, hr, hcore, h⟩ := exists_isCap_standardCap hε hε1
  have hr0 : 0 < r := (Real.exp_pos _).trans_le hr
  refine ⟨C₀, fun C hC => ⟨_, φ, h C hC, ?_⟩⟩
  rw [hcore]
  exact Metric.mem_ball_self hr0

/-- Let `ε ≤ 1`. For large constants `C` every point of the standard cap has an `(ε, C)`-canonical
neighbourhood: a cap at the tip, and necks in the cylindrical part. -/
theorem exists_isCanonicalAt_standardCap {ε : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1) :
    ∃ C₀ : ℝ, ∀ C ≥ C₀, ∀ x, IsCanonicalAt (capMetric 3) ε C x := by
  obtain ⟨ρ, φ, C₀, r, hr, hcore, h⟩ := exists_isCap_standardCap hε hε1
  have hr0 : 0 < r := (Real.exp_pos _).trans_le hr
  refine ⟨C₀, fun C hC x => ?_⟩
  rcases lt_or_ge ‖x‖ r with hx | hx
  · refine Or.inr (Or.inl ⟨_, _, h C hC, ?_⟩)
    rw [hcore]
    exact mem_ball_zero_iff.2 hx
  · have hx0 : ‖x‖ ≠ 0 := (hr0.trans_le hx).ne'
    exact Or.inl ⟨1, _, isNeck_smul_cap hε (hr.trans hx), ‖x‖⁻¹ • x,
      by rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hx0], smul_inv_smul₀ hx0 x⟩

variable {M : Type*} [TopologicalSpace M] [ChartedSpace E3 M] [IsManifold (𝓡 3) ∞ M]
  {g : ContMDiffRiemannianMetric (𝓡 3) ∞ E3 (fun x : M => TangentSpace (𝓡 3) x)} {ε C : ℝ}
  {U : Opens M} {φ : E3 → M}

/-- The end of a cap of quality `ε ≤ 1` is an open subset that its parametrisation `φ` identifies
with the standard neck. -/
theorem isOpenEmbedding_end (h : IsCap g ε C U φ) (hε : ε ≤ 1) :
    IsOpenEmbedding ((standardNeck ε).domRestrict φ) := by
  obtain ⟨Q, hQ⟩ := h.exists_isNeck
  refine .of_continuous_injective_isOpenMap hQ.contMDiffOn.continuousOn.domRestrict
    hQ.injOn.injective (isOpenMap_iff_nhds_le.2 fun y => ?_)
  have h2 : √2 * ε < 2 := by
    nlinarith [hQ.quality_pos, (Real.sqrt_lt' two_pos).2 (by norm_num : (2 : ℝ) < 2 ^ 2)]
  have hs : IsOpen (standardNeck ε) :=
    standardNeck_eq_shell ▸ _root_.Riemannian.Surgery.isOpen_shell 3 _
  change 𝓝 (φ y) ≤ Filter.map (φ ∘ Subtype.val) (𝓝 y)
  rw [← Filter.map_map, hs.isOpenEmbedding_subtypeVal.map_nhds_eq,
    hQ.surgery.map_nhds h2 (standardNeck_eq_shell ▸ y.2)]

/-- A closed three-manifold in which the complement of a point is a cap is homeomorphic to the
sphere or to projective space. So its fundamental group has at most two elements. -/
theorem card_fundamentalGroup_le_two_of_isCap [T2Space M] [CompactSpace M] {p : M}
    (h : IsCap g ε C ⟨{p}ᶜ, isOpen_compl_singleton⟩ φ) (x : M) :
    Nat.card (FundamentalGroup M x) ≤ 2 := by
  refine RoundSphere.card_fundamentalGroup_le_two (n := 3) (by norm_num) ?_ x
  have key {Y Z : Type} [TopologicalSpace Y] [TopologicalSpace Z] [CompactSpace Z] [T2Space Z]
      (e : (⟨{p}ᶜ, isOpen_compl_singleton⟩ : Opens M) ≃ₜ Y) {f : Y → Z} (hf : IsEmbedding f)
      {z : Z} (hz : range f = {z}ᶜ) : Nonempty (M ≃ₜ Z) := by
    have he : range (fun y => (e.symm y : M)) = {p}ᶜ := by
      rw [← Function.comp_def, EquivLike.range_comp]
      exact Subtype.range_coe
    exact ⟨(OnePoint.equivOfIsEmbeddingOfRangeEq p _
      (IsEmbedding.subtypeVal.comp e.symm.isEmbedding) he).symm.trans
        (OnePoint.equivOfIsEmbeddingOfRangeEq z f hf hz)⟩
  refine h.diffeomorphic.imp (fun ⟨e⟩ => ?_) fun ⟨z, ⟨e⟩⟩ =>
    key e.toHomeomorph IsEmbedding.subtypeVal Subtype.range_coe
  have _ : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 4)) = 3 + 1) :=
    ⟨finrank_euclideanSpace_fin⟩
  let v : Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 := ⟨EuclideanSpace.single 0 1, by simp⟩
  have hv := (Manifold.isLocalDiffeomorph_sphereBall (n := 3) v).isLocalHomeomorph
  exact key e.toHomeomorph
    (hv.isOpenEmbedding_of_injective (Manifold.injective_sphereBall v)).isEmbedding
    (Manifold.range_sphereBall v)

end Cap

section Component

variable {M : Type*} [TopologicalSpace M] [ChartedSpace E3 M] [IsManifold (𝓡 3) ∞ M]
  {g : ContMDiffRiemannianMetric (𝓡 3) ∞ E3 (fun x : M => TangentSpace (𝓡 3) x)} {ε C κ : ℝ}
  {x : M}

/-- The three-sphere is connected. -/
private theorem connectedSpace_sphere :
    ConnectedSpace (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :=
  Subtype.connectedSpace
    (isConnected_sphere (by rw [← Module.finrank_eq_rank]; simp) 0 zero_le_one)

omit [IsManifold (𝓡 3) ∞ M] in
/-- The component of a point of a connected manifold is the manifold. -/
theorem component_eq_univ [PreconnectedSpace M] (x : M) : (component x : Set M) = univ :=
  PreconnectedSpace.connectedComponent_eq_univ x

/-- A compact component of constant positive curvature is `ε`-round for every `ε > 0`. -/
theorem isRoundComponentPoint_of_constant (h : HasConstantCurvature g κ) (hκ : 0 < κ)
    (hx : IsCompact (component x : Set M)) (hε : 0 < ε) : IsRoundComponentPoint g ε x := by
  refine ⟨hx, κ, scaleMetric g κ, hκ, ?_, Riemannian.isMetricWithin_self _ _ _ hε⟩
  exact (sectionalCurvatureIn_iff_of_constant (h.scaleMetric hκ) ⟨x, mem_connectedComponent⟩).2
    (mem_singleton_iff.2 (div_self hκ.ne'))

/-- No metric on the three-torus is `ε`-round. -/
theorem not_isRoundComponentPoint_flatTorus
    {g : ContMDiffRiemannianMetric (𝓡 3) ∞ E3
      (fun x : Manifold.FlatTorus 3 => TangentSpace (𝓡 3) x)} {x : Manifold.FlatTorus 3} :
    ¬ IsRoundComponentPoint g ε x := by
  rintro ⟨-, c, h, -, hh, -⟩
  have : ConnectedSpace (Manifold.FlatTorus 3) :=
    inferInstanceAs (ConnectedSpace (UnitAddTorus (Fin 3)))
  rw [component_eq_univ] at hh
  exact _root_.Riemannian.SphericalSpaceFormSanity.not_flatTorus (by norm_num : 2 ≤ 3)
    ((_root_.Riemannian.SphericalSpaceFormSanity.iff_exists_constantPositiveCurvature
      (by norm_num)).2 ⟨h, 1, one_pos, hasConstantCurvature_of_sectionalCurvatureIn hh⟩)

/-- A component that is not compact is neither a `C`-component nor `ε`-round. -/
theorem isCompact_component (h : IsPositiveComponentPoint g C x ∨ IsRoundComponentPoint g ε x) :
    IsCompact (component x : Set M) := by
  rcases h with h | h
  · rw [isCompact_iff_compactSpace]
    rcases h.diffeomorphic with ⟨⟨e⟩⟩ | ⟨⟨e⟩⟩
    · exact e.toHomeomorph.symm.compactSpace
    · exact e.toHomeomorph.symm.compactSpace
  · exact h.1

/-- There is a quotient of the unit three-sphere, by a group of order four, that is no `C`-component
for any `C`. It is `ε`-round for every `ε > 0`. -/
theorem exists_isRoundComponentPoint_not_isPositiveComponentPoint :
    ∃ (X : Type) (_ : TopologicalSpace X) (_ : ChartedSpace E3 X) (_ : IsManifold (𝓡 3) ∞ X)
      (g : ContMDiffRiemannianMetric (𝓡 3) ∞ E3 (fun x : X => TangentSpace (𝓡 3) x))
      (q : Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 → X), T2Space X ∧
      Function.Surjective q ∧ IsPullbackMetric g (roundMetric 3) q ∧
      ∀ x, (∀ C, ¬ IsPositiveComponentPoint g C x) ∧ ∀ ε > 0, IsRoundComponentPoint g ε x := by
  obtain ⟨X, _, _, _, g, q, hT, hsurj, hq, hcard, -⟩ := RoundSphere.exists_quotient_quarterTurn
  have h1 : HasConstantCurvature g 1 :=
    (RoundSphere.hasConstantCurvature_roundMetric 3).of_comap_surjective
      hq.isLocalDiffeomorph.contMDiff hsurj hq.inner_eq
  have := connectedSpace_sphere
  have := hsurj.connectedSpace hq.isLocalDiffeomorph.contMDiff.continuous
  have := hsurj.compactSpace hq.isLocalDiffeomorph.contMDiff.continuous
  refine ⟨X, _, _, _, g, q, hT, hsurj, hq, fun x => ⟨fun C hC => ?_, fun ε hε =>
    isRoundComponentPoint_of_constant h1 one_pos ?_ hε⟩⟩
  · obtain ⟨e⟩ := nonempty_diffeomorph_of_eq_univ (component_eq_univ x)
    have := RoundSphere.card_fundamentalGroup_le_two (n := 3) (by norm_num) (X := X)
      (hC.diffeomorphic.imp (Nonempty.map fun f => (e.symm.trans f).toHomeomorph)
        (Nonempty.map fun f => (e.symm.trans f).toHomeomorph)) x
    rw [hcard] at this
    omega
  · rw [component_eq_univ]
    exact isCompact_univ

/-- Let `ε` be small. On the unit sphere without a point, where the scalar curvature is six, no
point has an `(ε, C)`-canonical neighbourhood. So the assumption holds on the scale `r` exactly for
`6 < r⁻²`. -/
theorem exists_hasCanonicalNeighbourhoods_iff :
    ∃ ε₀ > 0, ∀ g : ContMDiffRiemannianMetric (𝓡 3) ∞ E3 (fun x : E3 => TangentSpace (𝓡 3) x),
      HasConstantCurvature g 1 → ∀ ε ≤ ε₀, ∀ C r,
        HasCanonicalNeighbourhoods g ε C r ↔ 6 < (r ^ 2)⁻¹ := by
  obtain ⟨ε₀, h0, h⟩ := NeckSanity.exists_not_isNeckCentre_of_constant.{0}
  refine ⟨ε₀, h0, fun g hg ε hε C r => ?_⟩
  have hcan (x : E3) : ¬ IsCanonicalAt g ε C x := by
    rintro (hx | ⟨U, φ, hU, -⟩ | hx)
    · exact h g 1 hg ε hε x hx
    · obtain ⟨Q, hQ⟩ := hU.exists_isNeck
      exact h g 1 hg ε hε _ ⟨Q, φ, hQ, EuclideanSpace.single 0 1, by simp, rfl⟩
    · have := isCompact_component hx
      rw [component_eq_univ] at this
      exact noncompact_univ E3 this
  simp only [HasCanonicalNeighbourhoods, scalarCurvatureAt_eq_six hg, hcan, imp_false, not_le]
  exact forall_const E3

/-- A connected manifold of constant curvature one is a `C`-component exactly when it is a sphere or
a projective space, `6 < C`, and its diameter lies between `C⁻¹ / √6` and `C / √6`. -/
theorem isPositiveComponentPoint_iff_of_constant [PreconnectedSpace M]
    (h : HasConstantCurvature g 1) : IsPositiveComponentPoint g C x ↔
      (Nonempty (M ≃ₘ⟮𝓡 3, 𝓡 3⟯ Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) ∨
        Nonempty (M ≃ₘ⟮𝓡 3, 𝓡 3⟯ FinRealProjectiveSpace 3)) ∧ C⁻¹ * 6 < 1 ∧
      ENNReal.ofReal (C⁻¹ / √6) < diameter g univ ∧ diameter g univ < ENNReal.ofReal (C / √6) := by
  have hx := component_eq_univ x
  obtain ⟨e⟩ := nonempty_diffeomorph_of_eq_univ hx
  have hne : (component x : Set M).Nonempty := ⟨x, hx.ge (mem_univ x)⟩
  have hdiff {N : Type} [TopologicalSpace N] [ChartedSpace E3 N] :
      Nonempty (component x ≃ₘ⟮𝓡 3, 𝓡 3⟯ N) ↔ Nonempty (M ≃ₘ⟮𝓡 3, 𝓡 3⟯ N) :=
    ⟨fun ⟨f⟩ => ⟨e.symm.trans f⟩, fun ⟨f⟩ => ⟨e.trans f⟩⟩
  rw [← hdiff, ← hdiff, ← hx]
  have hR := scalarCurvatureAt_eq_six h
  have hS : sSup (scalarCurvatureAt g '' component x) = 6 := by
    rw [image_congr fun y _ => hR y, hne.image_const, csSup_singleton]
  have hsup : ⨆ y ∈ component x, ENNReal.ofReal (C⁻¹ / √(scalarCurvatureAt g y)) =
      ENNReal.ofReal (C⁻¹ / √6) := by
    simp only [hR]
    exact biSup_const hne
  have hinf : ⨅ y ∈ component x, ENNReal.ofReal (C / √(scalarCurvatureAt g y)) =
      ENNReal.ofReal (C / √6) := by
    simp only [hR]
    exact biInf_const hne
  constructor
  · rintro ⟨h1, -, h3, h4, h5⟩
    rw [hS] at h3
    rw [hsup] at h4
    rw [hinf] at h5
    exact ⟨h1, (sectionalCurvatureIn_iff_of_constant h hne).1 h3, h4, h5⟩
  · rintro ⟨h1, h3, h4, h5⟩
    refine ⟨h1, (sectionalCurvatureIn_iff_of_constant h hne).2 (mem_Ioi.2 one_pos), ?_,
      hsup.trans_lt h4, h5.trans_eq hinf.symm⟩
    rw [hS]
    exact (sectionalCurvatureIn_iff_of_constant h hne).2 h3

/-- The unit three-sphere has the diameter `π` and the scalar curvature six, so it is a
`C`-component exactly for `C > √6 π`. -/
theorem isPositiveComponentPoint_sphere_iff
    {x : Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1} :
    IsPositiveComponentPoint (roundMetric 3) C x ↔ √6 * Real.pi < C := by
  have := connectedSpace_sphere
  have h6 : (0 : ℝ) < √6 := by positivity
  have h62 : 2.4 < √6 := Real.lt_sqrt_of_sq_lt (by norm_num)
  rw [isPositiveComponentPoint_iff_of_constant (RoundSphere.hasConstantCurvature_roundMetric 3),
    RoundSphere.diameter_roundMetric three_ne_zero, ENNReal.ofReal_lt_ofReal_iff Real.pi_pos,
    ENNReal.ofReal_lt_ofReal_iff_of_nonneg Real.pi_pos.le, lt_div_iff₀' h6]
  refine ⟨fun h => h.2.2.2, fun h => ?_⟩
  have hC : 7.2 < C := by nlinarith [Real.pi_gt_three]
  have hC' : C⁻¹ < 1 / 6 := by
    rw [inv_lt_comm₀ (by linarith) (by norm_num)]
    linarith
  refine ⟨Or.inl ⟨Diffeomorph.refl _ _ _⟩, by linarith, ?_, h⟩
  rw [div_lt_iff₀ h6]
  nlinarith [Real.pi_gt_three]

/-- The projective space with the metric of the unit sphere has the diameter `π / 2`. It is a
`C`-component exactly for `C > 6`, since its sectional curvature is one and its scalar curvature is
six. -/
theorem exists_isPositiveComponentPoint_projectiveSpace_iff :
    ∃ g : ContMDiffRiemannianMetric (𝓡 3) ∞ E3
      (fun x : FinRealProjectiveSpace 3 => TangentSpace (𝓡 3) x),
      IsPullbackMetric g (roundMetric 3) (FinRealProjectiveSpace.proj 3) ∧
      ∀ C x, IsPositiveComponentPoint g C x ↔ 6 < C := by
  obtain ⟨g, hg⟩ := RoundSphere.exists_isPullbackMetric_projectiveSpace 3
  have := connectedSpace_sphere
  have := (FinRealProjectiveSpace.surjective_proj 3).connectedSpace
    (FinRealProjectiveSpace.continuous_proj 3)
  have h6 : (0 : ℝ) < √6 := by positivity
  have h62 : √6 < 2.5 := (Real.sqrt_lt' (by norm_num)).2 (by norm_num)
  have hpi : 0 < Real.pi / 2 := by positivity
  refine ⟨g, hg, fun C x => ?_⟩
  rw [isPositiveComponentPoint_iff_of_constant
    ((RoundSphere.hasConstantCurvature_roundMetric 3).of_comap_surjective
      hg.isLocalDiffeomorph.contMDiff (FinRealProjectiveSpace.surjective_proj 3) hg.inner_eq),
    RoundSphere.diameter_projectiveSpace three_ne_zero hg, ENNReal.ofReal_lt_ofReal_iff hpi,
    ENNReal.ofReal_lt_ofReal_iff_of_nonneg hpi.le, lt_div_iff₀' h6]
  refine ⟨fun ⟨_, h2, _, h4⟩ => ?_, fun h => ?_⟩
  · have hC : 0 < C := lt_trans (by positivity) h4
    rwa [inv_mul_lt_iff₀ hC, mul_one] at h2
  · have hC' : C⁻¹ < 1 / 6 := by
      rw [inv_lt_comm₀ (by linarith) (by norm_num)]
      linarith
    refine ⟨Or.inr ⟨Diffeomorph.refl _ _ _⟩, by linarith, ?_, ?_⟩
    · rw [div_lt_iff₀ h6]
      nlinarith [Real.pi_gt_three, Real.one_le_sqrt.2 (show (1 : ℝ) ≤ 6 by norm_num)]
    · nlinarith [Real.pi_lt_d2, Real.pi_pos]

end Component

section Scaling

variable {M : Type*} [TopologicalSpace M] [ChartedSpace E3 M] [IsManifold (𝓡 3) ∞ M]
  {g : ContMDiffRiemannianMetric (𝓡 3) ∞ E3 (fun x : M => TangentSpace (𝓡 3) x)} {ε C c r : ℝ}
  {x : M} {U : Opens M} {φ : E3 → M}

/-- Bounds on the scale of the curvature do not change if the metric is multiplied by a number. -/
private theorem ofReal_div_sqrt {k : ℕ} (hc : 0 < c) (C R : ℝ) :
    ENNReal.ofReal (C / √(c⁻¹ * R) ^ k) =
      ENNReal.ofReal (√c ^ k) * ENNReal.ofReal (C / √R ^ k) := by
  rw [← ENNReal.ofReal_mul (by positivity), Real.sqrt_mul (inv_nonneg.2 hc.le), Real.sqrt_inv,
    mul_pow, inv_pow, ← div_eq_inv_mul, div_div_eq_mul_div, mul_comm C, mul_div_assoc]

/-- A cap of a metric is a cap of each multiple of the metric, with the same constants. -/
theorem isCap_scaleMetric (h : IsCap g ε C U φ) (hc : 0 < c) : IsCap (scaleMetric g c) ε C U φ := by
  have hs : 0 < √c := Real.sqrt_pos.2 hc
  have hs0 (k : ℕ) : ENNReal.ofReal (√c ^ k) ≠ 0 := (ENNReal.ofReal_pos.2 (by positivity)).ne'
  obtain ⟨Q, hQ⟩ := h.exists_isNeck
  obtain ⟨Q', ψ, hψ, hψU, hfr⟩ := h.exists_frontier_eq
  refine ⟨h.diffeomorphic, ⟨_, NeckSanity.isNeck_scaleMetric hQ hc⟩, h.image_subset,
    h.isCompact_closedCapCore, h.closure_capCore,
    ⟨_, ψ, NeckSanity.isNeck_scaleMetric hψ hc, hψU, hfr⟩, fun y hy => ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [scalarCurvatureAt_scaleMetric hc]
    exact mul_pos (inv_pos.2 hc) (h.curvature_pos y hy)
  · have h1 := ofReal_div_sqrt (k := 1) hc C (sSup (scalarCurvatureAt g '' U))
    rw [pow_one, pow_one, pow_one] at h1
    rw [diameter_scaleMetric hc, sSup_scalarCurvatureAt_scaleMetric hc, h1]
    exact ENNReal.mul_lt_mul_right (by simpa using hs0 1) ENNReal.ofReal_ne_top h.diameter_lt
  · obtain ⟨b, hb, hb'⟩ := h.curvature_le
    refine ⟨b, hb, fun y hy z hz => ?_⟩
    rw [scalarCurvatureAt_scaleMetric hc, scalarCurvatureAt_scaleMetric hc, mul_left_comm]
    exact mul_le_mul_of_nonneg_left (hb' y hy z hz) (inv_nonneg.2 hc.le)
  · let _ : MeasurableSpace M := borel M
    have _ : BorelSpace M := ⟨rfl⟩
    rw [_root_.Riemannian.volumeMeasure_scaleMetric hc, sSup_scalarCurvatureAt_scaleMetric hc,
      ofReal_div_sqrt hc, MeasureTheory.Measure.smul_apply, smul_eq_mul]
    exact ENNReal.mul_lt_mul_right (hs0 3) ENNReal.ofReal_ne_top h.volume_lt
  · let _ : MeasurableSpace M := borel M
    have _ : BorelSpace M := ⟨rfl⟩
    obtain ⟨b, hb, hb'⟩ := h.le_volume
    refine ⟨b, hb, fun y hy => ?_⟩
    obtain ⟨r, hr, h1, h2, h3, h4⟩ := hb' y hy
    refine ⟨√c * r, by positivity, ?_⟩
    rw [_root_.Riemannian.ball_scaleMetric hc, sSup_scalarCurvatureAt_scaleMetric hc, h1,
      _root_.Riemannian.volumeMeasure_scaleMetric hc]
    refine ⟨by rw [mul_pow, Real.sq_sqrt hc.le, mul_inv], h2, h3, ?_⟩
    rw [mul_pow, mul_left_comm, ENNReal.ofReal_mul (by positivity)]
    exact mul_le_mul_right h4 _
  · obtain ⟨b, hb, hb'⟩ := h.derivative_le
    refine ⟨b, hb, fun y hy => ?_⟩
    obtain ⟨h1, h2⟩ := hb' y hy
    rw [gradientNormSqAt_scaleMetric hc, laplaceBeltrami_add_scaleMetric hc,
      scalarCurvatureAt_scaleMetric hc, mul_pow, mul_pow, abs_mul, abs_of_pos (by positivity),
      mul_left_comm, mul_left_comm b]
    exact ⟨mul_le_mul_of_nonneg_left h1 (by positivity),
      mul_le_mul_of_nonneg_left h2 (by positivity)⟩

/-- A `C`-component of a metric is one of each multiple of the metric. -/
theorem isPositiveComponentPoint_scaleMetric (h : IsPositiveComponentPoint g C x) (hc : 0 < c) :
    IsPositiveComponentPoint (scaleMetric g c) C x := by
  have hs0 : ENNReal.ofReal √c ≠ 0 := (ENNReal.ofReal_pos.2 (Real.sqrt_pos.2 hc)).ne'
  have h1 (C R : ℝ) : ENNReal.ofReal (C / √(c⁻¹ * R)) =
      ENNReal.ofReal √c * ENNReal.ofReal (C / √R) := by
    simpa using ofReal_div_sqrt (k := 1) hc C R
  refine ⟨h.diffeomorphic, ?_, ?_, ?_, ?_⟩
  · rw [Riemannian.sectionalCurvatureIn_scaleMetric hc]
    exact fun z hz u v huv => mul_pos (inv_pos.2 hc) (h.curvature_pos z hz u v huv)
  · rw [Riemannian.sectionalCurvatureIn_scaleMetric hc, sSup_scalarCurvatureAt_scaleMetric hc]
    refine fun z hz u v huv => ?_
    rw [mem_ofPred_eq, mem_Ioi, mul_left_comm]
    exact mul_lt_mul_of_pos_left (h.lt_curvature z hz u v huv) (inv_pos.2 hc)
  · simp only [diameter_scaleMetric hc, scalarCurvatureAt_scaleMetric hc, h1, ← ENNReal.mul_iSup]
    exact ENNReal.mul_lt_mul_right hs0 ENNReal.ofReal_ne_top h.lt_diameter
  · simp only [diameter_scaleMetric hc, scalarCurvatureAt_scaleMetric hc, h1,
      ← ENNReal.mul_iInf_of_ne hs0 ENNReal.ofReal_ne_top]
    exact ENNReal.mul_lt_mul_right hs0 ENNReal.ofReal_ne_top h.diameter_lt

/-- An `ε`-round component of a metric is one of each multiple of the metric. -/
theorem isRoundComponentPoint_scaleMetric (h : IsRoundComponentPoint g ε x) (hc : 0 < c) :
    IsRoundComponentPoint (scaleMetric g c) ε x := by
  obtain ⟨hx, b, g', hb, h1, h2⟩ := h
  refine ⟨hx, b / c, g', div_pos hb hc, h1, ?_⟩
  rwa [scaleMetric_scaleMetric (div_pos hb hc) hc, div_mul_cancel₀ b hc.ne']

/-- **Canonical neighbourhoods do not see the scale**: a point has an `(ε, C)`-canonical
neighbourhood for `c g` exactly when it has one for `g`. -/
theorem isCanonicalAt_scaleMetric_iff (hc : 0 < c) :
    IsCanonicalAt (scaleMetric g c) ε C x ↔ IsCanonicalAt g ε C x := by
  have key {g : ContMDiffRiemannianMetric (𝓡 3) ∞ E3 (fun x : M => TangentSpace (𝓡 3) x)} {c : ℝ}
      (hc : 0 < c) (h : IsCanonicalAt g ε C x) : IsCanonicalAt (scaleMetric g c) ε C x := by
    refine h.imp ?_ (Or.imp ?_ (Or.imp ?_ ?_))
    · rintro ⟨Q, φ, hφ, hy⟩
      exact ⟨_, φ, NeckSanity.isNeck_scaleMetric hφ hc, hy⟩
    · rintro ⟨U, φ, hU, hx⟩
      exact ⟨U, φ, isCap_scaleMetric hU hc, hx⟩
    · exact fun h => isPositiveComponentPoint_scaleMetric h hc
    · exact fun h => isRoundComponentPoint_scaleMetric h hc
  refine ⟨fun h => ?_, key hc⟩
  rw [← _root_.Riemannian.Global.scaleMetric_inv g hc]
  exact key (inv_pos.2 hc) h

/-- The canonical neighbourhood assumption for `c g` on the scale `√c r` is the one for `g` on the
scale `r`. -/
theorem hasCanonicalNeighbourhoods_scaleMetric_iff (hc : 0 < c) :
    HasCanonicalNeighbourhoods (scaleMetric g c) ε C (√c * r) ↔
      HasCanonicalNeighbourhoods g ε C r := by
  refine forall_congr' fun x => imp_congr ?_ (isCanonicalAt_scaleMetric_iff hc)
  rw [scalarCurvatureAt_scaleMetric hc, mul_pow, Real.sq_sqrt hc.le, mul_inv,
    mul_le_mul_iff_right₀ (inv_pos.2 hc)]

end Scaling

end Published3.RicciFlow.CanonicalNeighbourhoodSanity
