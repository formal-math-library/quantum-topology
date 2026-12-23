/-
Tests for conically smooth open embeddings of basics.
-/
import Canon.Topology.Stratified.Conical.BasicEmbedding
import Canon.Lemmas.ComplementaryLemmas.SteepMaps
import Canon.Lemmas.Checks.ConicalBasicEmbedding
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff

/-!
# Tests for conically smooth open embeddings of basics

* The identity of every basic with compact link, and every transition map of a space between two
  charts over a map of the posets, is one; so is the line as the open leg of the half-line.
* Being `C^k` along the cone-locus by joint limits implies being so by pointwise limits, and the
  derivative of the identity is the identity.
* Between Euclidean spaces of the same dimension they are the injective local diffeomorphisms.
* Non-examples on the line: `x ↦ x³`, whose inverse is not smooth, and its inverse; a map that is not
  injective.
* Non-examples on the half-line: at the cone point `t ↦ t²` and its inverse, off the cone point
  `t ↦ (t - 1)³ + 1` and its inverse; and the cube root of the line, put into the leg.
-/

noncomputable section

namespace Topology.ConicalBasicTest

open Set Filter Topology ConicalLevel
open scoped NNReal

local instance : CompactSpace Conical.emptySpace.carrier :=
  inferInstanceAs (CompactSpace PEmpty)

/-! ### Joint and pointwise derivatives -/

/-- Joint limits give pointwise limits. -/
theorem contDiffAt_of_along {Y Z : Type} [TopologicalSpace Y] [TopologicalSpace Z] {k : ℕ}
    {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F]
    [NormedSpace ℝ F] {f : E × OpenCone Y → F × OpenCone Z}
    (hf : ConicallyContDiffAlong k E F univ f) : ConicallyContDiffAt k E F f :=
  Checks.ConicalBasicEmbedding.conicallyContDiffAt_comp hf
    Checks.ConicalBasicEmbedding.conicallyContDiffAt_id fun _ => mem_univ _

/-- The pointwise derivative is unique. -/
theorem derivative_unique {Y Z : Type} [TopologicalSpace Y] [TopologicalSpace Z]
    [T2Space (OpenCone Z)] {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (f : E × OpenCone Y → F × OpenCone Z)
    (x : (E × E) × OpenCone Y) (a b : F × OpenCone Z)
    (ha : Tendsto (fun t : ℝ≥0 => coneQuotient f (t, x)) (𝓝[>] 0) (𝓝 a))
    (hb : Tendsto (fun t : ℝ≥0 => coneQuotient f (t, x)) (𝓝[>] 0) (𝓝 b)) :
    a = b :=
  tendsto_nhds_unique ha hb

/-- The derivative of the identity is the identity. -/
theorem quotient_id {Y : Type} {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {t : ℝ≥0}
    (ht : t ≠ 0) (p v : E) (c : OpenCone Y) :
    coneQuotient (id : E × OpenCone Y → E × OpenCone Y) (t, ((p, v), c)) = (v, c) := by
  have htr : (t : ℝ) ≠ 0 := by exact_mod_cast ht
  simp [coneQuotient, coneRay, OpenCone.scale_scale, htr, ht]

/-! ### Examples -/

/-- The identity of a basic with compact link. -/
theorem basicEmbedding_id (Y : ConicallySmoothStratifiedSpace) [CompactSpace Y.carrier] (i : ℕ) :
    IsConicallySmoothBasicEmbedding Y Y (i := i) (j := i) id :=
  Checks.ConicalBasicEmbedding.isConicallySmoothBasicEmbedding
    ⟨IsOpenEmbedding.id, ⟨ContinuousMap.id _, ContinuousMap.id _, fun _ => rfl⟩, rfl,
      Function.injective_id.injOn⟩
    ⟨IsOpenEmbedding.id, smoothOn_id _ _ _, fun _ hh => (smoothOn_id _ _ _).congr fun x _ => hh x⟩

/-- A transition map of a space between two charts, over a map of the posets which keeps the strata
apart. -/
theorem basicEmbedding_transition (X : ConicallySmoothStratifiedSpace)
    {φ ψ : BasicChart ConicallySmoothStructure X.toStratifiedSpace} (hφ : φ ∈ X.charts)
    (hψ : ψ ∈ X.charts) [CompactSpace φ.link.carrier] [CompactSpace ψ.link.carrier]
    {g : EuclideanSpace ℝ (Fin φ.dim) × OpenCone φ.link.carrier →
      EuclideanSpace ℝ (Fin ψ.dim) × OpenCone ψ.link.carrier}
    (hg : ψ.map ∘ g = φ.map)
    (hstr : IsStratifiedOpenEmbedding
      (StratifiedSpace.basicStrat (EuclideanSpace ℝ (Fin φ.dim)) φ.link)
      (StratifiedSpace.basicStrat (EuclideanSpace ℝ (Fin ψ.dim)) ψ.link) g) :
    IsConicallySmoothBasicEmbedding ⟨φ.link, φ.str⟩ ⟨ψ.link, ψ.str⟩ g :=
  Checks.ConicalBasicEmbedding.isConicallySmoothBasicEmbedding hstr
    (X.str.transition hφ hψ g hg)

end Topology.ConicalBasicTest

namespace ComplementaryLemmas.ConicalBasicEmbedding

open Set Filter Topology Topology.ConicalLevel SteepMaps
open scoped NNReal ContDiff

local instance : IsEmpty Conical.emptySpace.carrier := inferInstanceAs (IsEmpty PEmpty)

local instance : CompactSpace Conical.emptySpace.carrier :=
  inferInstanceAs (CompactSpace PEmpty)

/-! ### Euclidean spaces -/

/-- A map with a derivative from the right in every direction whose inverse is differentiable: the
derivative of the inverse undoes the derivative. -/
theorem fderiv_inverse_apply {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {f : E → F} {k : F → E} (hk : ∀ x, k (f x) = x)
    {p v : E} {w : F} {K : F →L[ℝ] E} (hK : HasFDerivAt k K (f p))
    (hw : Tendsto (fun t : ℝ≥0 => (t : ℝ)⁻¹ • (f (p + (t : ℝ) • v) - f p)) (𝓝[>] 0) (𝓝 w)) :
    K w = v := by
  have hpos : Tendsto Real.toNNReal (𝓝[>] (0 : ℝ)) (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.2 ⟨(continuous_real_toNNReal.tendsto' 0 0 (by simp)).mono_left
      nhdsWithin_le_nhds, eventually_mem_nhdsWithin.mono fun t ht => Real.toNNReal_pos.2 ht⟩
  have hγ : HasDerivWithinAt (fun s : ℝ => f (p + s • v)) w (Ioi 0) 0 := by
    refine (hasDerivWithinAt_iff_tendsto_slope' self_notMem_Ioi).2 ((hw.comp hpos).congr'
      (eventually_mem_nhdsWithin.mono fun t ht => ?_))
    simp [slope, Real.coe_toNNReal _ (le_of_lt ht)]
  have hK' : HasFDerivAt k K (f (p + (0 : ℝ) • v)) := by rwa [zero_smul, add_zero]
  have h1 := hK'.comp_hasDerivWithinAt (0 : ℝ) hγ
  have h2 : HasDerivWithinAt (fun s : ℝ => p + s • v) v (Ioi 0) 0 := by
    simpa using (((hasDerivAt_id (0 : ℝ)).smul_const v).const_add p).hasDerivWithinAt
  exact (uniqueDiffWithinAt_Ioi 0).eq_deriv _ (h1.congr (fun s _ => (hk _).symm) (hk _).symm) h2

/-- Between Euclidean spaces of the same dimension the conically smooth open embeddings are the
injective smooth maps with bijective derivatives. -/
theorem iff_bijective_fderiv {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) :
    IsConicallySmoothBasicEmbedding Conical.emptySpace Conical.emptySpace (i := n) (j := n)
        (fun z => (f z.1, OpenCone.apex)) ↔
      Function.Injective f ∧ ContDiff ℝ ∞ f ∧ ∀ x, Function.Bijective (fderiv ℝ f x) := by
  let u : EuclideanSpace ℝ (Fin n) × OpenCone Conical.emptySpace.carrier ≃ₜ
    EuclideanSpace ℝ (Fin n) := Homeomorph.prodUnique _ _
  constructor
  · intro h
    have hf : IsOpenEmbedding f := u.isOpenEmbedding.comp (h.1.1.comp u.symm.isOpenEmbedding)
    let e := hf.toOpenPartialHomeomorph f
    have he : ∀ x, e.symm (f x) = x := fun x => hf.toOpenPartialHomeomorph_left_inv f
    have hd : ContDiffOn ℝ ∞ e.symm (range f) := by
      have hs := h.2.2.2.2 (fun w => (e.symm w.1, OpenCone.apex))
        fun z => Prod.ext (he z.1) (Subsingleton.elim _ _)
      refine (contDiffOn_of_smoothOn h.1.1.isOpen_range hs).mono ?_
      rintro _ ⟨x, rfl⟩
      exact ⟨(x, OpenCone.apex), rfl⟩
    have hx : ∀ x, ContDiffAt ℝ ∞ f x ∧ Function.Bijective (fderiv ℝ f x) := fun x => by
      have hk := hd.contDiffAt (hf.isOpen_range.mem_nhds (mem_range_self x))
      have hK := (hk.differentiableAt (by simp)).hasFDerivAt
      have hsurj : Function.Surjective (fderiv ℝ e.symm (f x)) := fun v => by
        obtain ⟨-, Df, -, hD⟩ := h.2.2.1 ⟨0, rfl⟩ 1
        exact ⟨_, fderiv_inverse_apply he hK
          ((continuous_fst.tendsto _).comp (hD ((x, v), OpenCone.apex)).2)⟩
      have hbij : Function.Bijective (fderiv ℝ e.symm (f x)).toLinearMap :=
        ⟨LinearMap.injective_iff_surjective.2 hsurj, hsurj⟩
      have hfx : ContDiffAt ℝ ∞ f x :=
        e.symm.contDiffAt_symm (f₀' := (LinearEquiv.ofBijective _ hbij).toContinuousLinearEquiv)
          (mem_univ x) hK hk
      refine ⟨hfx, ?_⟩
      have hinj : Function.Injective (fderiv ℝ f x).toLinearMap := fun v w hvw => by
        have hc := hK.comp x (hfx.differentiableAt (by simp)).hasFDerivAt
        have hid := hc.unique ((hasFDerivAt_id x).congr_of_eventuallyEq (.of_forall he))
        have hv := fun v => congrArg (fun A : EuclideanSpace ℝ (Fin n) →L[ℝ] _ => A v) hid
        exact (hv v).symm.trans ((congrArg (fderiv ℝ e.symm (f x)) hvw).trans (hv w))
      exact ⟨hinj, LinearMap.injective_iff_surjective.1 hinj⟩
    exact ⟨hf.injective, contDiff_iff_contDiffAt.2 fun x => (hx x).1, fun x => (hx x).2⟩
  · rintro ⟨hinj, hf, hb⟩
    let D : ∀ x, EuclideanSpace ℝ (Fin n) ≃L[ℝ] EuclideanSpace ℝ (Fin n) := fun x =>
      (LinearEquiv.ofBijective (fderiv ℝ f x).toLinearMap (hb x)).toContinuousLinearEquiv
    have hD : ∀ x, HasFDerivAt f (D x : EuclideanSpace ℝ (Fin n) →L[ℝ] _) x := fun x =>
      (hf.differentiable (by simp) x).hasFDerivAt
    have hopen : IsOpenMap f := isOpenMap_iff_nhds_le.2 fun x =>
      ((hf.contDiffAt.hasStrictFDerivAt' (hD x) (by simp)).map_nhds_eq_of_equiv).ge
    have hemb : IsOpenEmbedding f := .of_continuous_injective_isOpenMap hf.continuous hinj hopen
    have hF : IsOpenEmbedding fun z : EuclideanSpace ℝ (Fin n) ×
        OpenCone Conical.emptySpace.carrier =>
          (f z.1, (OpenCone.apex : OpenCone Conical.emptySpace.carrier)) :=
      u.symm.isOpenEmbedding.comp (hemb.comp u.isOpenEmbedding)
    refine Checks.ConicalBasicEmbedding.isConicallySmoothBasicEmbedding
      (Conical.isStratifiedOpenEmbedding_of_emptyLink hF (WithUpper.toUpper (⊥ : WithBot PEmpty.{1}))
        fun _ => @Subsingleton.elim (WithUpper (WithBot PEmpty.{1}))
          (inferInstanceAs (Subsingleton (WithBot PEmpty.{1}))) _ _)
      ⟨hF, smoothOn_of_contDiffOn _ _ isOpen_univ hf.contDiffOn, fun h hh => ?_⟩
    let e := hemb.toOpenPartialHomeomorph f
    have he : ∀ x, e.symm (f x) = x := fun x => hemb.toOpenPartialHomeomorph_left_inv f
    refine smoothOn_of_contDiffOn _ _ hF.isOpen_range ?_
    rintro _ ⟨⟨x, _⟩, hx⟩
    obtain rfl := congrArg Prod.fst hx
    have hs : ContDiffAt ℝ ∞ e.symm (f x) :=
      e.contDiffAt_symm (f₀' := D x) (e.map_source (mem_univ x)) ((he x).symm ▸ hD x) hf.contDiffAt
    refine (hs.congr_of_eventuallyEq ?_).contDiffWithinAt
    filter_upwards [hemb.isOpen_range.mem_nhds (mem_range_self x)]
    rintro _ ⟨q, rfl⟩
    exact (congrArg Prod.fst (hh (q, OpenCone.apex))).trans (he q).symm

/-! ### The line -/

/-- The cube `x ↦ x³` of the line is a smooth homeomorphism and no conically smooth open embedding:
its inverse is not differentiable at `0`. -/
theorem not_cube :
    ¬ IsConicallySmoothBasicEmbedding Conical.emptySpace Conical.emptySpace (i := 1) (j := 1)
      (onLine cube) := by
  intro h
  have hs := contDiffOn_of_smoothOn h.1.1.isOpen_range
    (h.2.2.2.2 (onLine cube.symm) (onLine_symm_onLine cube))
  have h0 : ContDiffAt ℝ ∞ (fun p : EuclideanSpace ℝ (Fin 1) =>
      EuclideanSpace.single (0 : Fin 1) (cube.symm (p 0))) (EuclideanSpace.single (0 : Fin 1) 0) :=
    hs.contDiffAt ((h.1.1.isOpen_range.preimage (continuous_id.prodMk continuous_const)).mem_nhds
      ⟨onLine cube.symm (EuclideanSpace.single (0 : Fin 1) 0, OpenCone.apex),
        onLine_symm_onLine cube.symm _⟩)
  have h1 : ContDiffAt ℝ ∞ cube.symm 0 := by
    simpa [Function.comp_def] using
      contDiff_apply_zero.contDiffAt.comp (0 : ℝ) (h0.comp (0 : ℝ) contDiff_single.contDiffAt)
  have hc : Tendsto (fun t : ℝ≥0 => (t : ℝ)) (𝓝[>] 0) (𝓝[≠] (0 : ℝ)) :=
    tendsto_nhdsWithin_iff.2 ⟨(NNReal.continuous_coe.tendsto' 0 0 NNReal.coe_zero).mono_left
      nhdsWithin_le_nhds, eventually_mem_nhdsWithin.mono fun t ht => (NNReal.coe_pos.2 ht).ne'⟩
  refine not_tendsto_cube_symm _ (((hasDerivAt_iff_tendsto_slope_zero.1
    (h1.differentiableAt (by simp)).hasDerivAt).comp hc).congr fun t => ?_)
  simp [cube_symm_zero]

/-- The cube root of the line is a homeomorphism with smooth inverse and no conically smooth open
embedding: it has no derivative at `0`. -/
theorem not_cubeRoot :
    ¬ IsConicallySmoothBasicEmbedding Conical.emptySpace Conical.emptySpace (i := 1) (j := 1)
      (onLine cube.symm) := by
  intro h
  obtain ⟨-, Df, -, hD⟩ := h.2.2.1 ⟨0, rfl⟩ 1
  refine not_tendsto_cube_symm _ ((((contDiff_apply_zero.continuous.comp continuous_fst).tendsto
    _).comp (hD ((0, EuclideanSpace.single (0 : Fin 1) 1), OpenCone.apex)).2).congr fun t => ?_)
  simp [coneQuotient, coneRay, cube_symm_zero]

/-- A map which is not injective. -/
theorem not_constant :
    ¬ IsConicallySmoothBasicEmbedding Conical.emptySpace Conical.emptySpace (i := 1) (j := 1)
      fun _ => (0, OpenCone.apex) := fun h => by
  have h' := congrArg (fun p : EuclideanSpace ℝ (Fin 1) × _ => p.1 0)
    (h.1.1.injective (a₁ := (0, OpenCone.apex))
      (a₂ := (EuclideanSpace.single (0 : Fin 1) (1 : ℝ), OpenCone.apex)) rfl)
  simp at h'

/-! ### The half-line -/

/-- The map `t ↦ √t` of the half-line has no derivative at the cone point. -/
theorem not_sqrt :
    ¬ IsConicallySmoothBasicEmbedding (Conical.finiteSet PUnit.{1}) (Conical.finiteSet PUnit.{1})
      (i := 0) (j := 0) (onHalfLine NNReal.sqrt) := by
  intro h
  obtain ⟨-, Df, -, hD⟩ := h.2.2.1 ⟨0, OpenCone.mk_eq_apex_iff.2
    (show NNReal.sqrt (OpenCone.radius (OpenCone.apex : OpenCone PUnit.{1})) = 0 by simp)⟩ 1
  exact not_tendsto_sqrt _ ((continuous_snd.tendsto _).comp
    (hD ((0, 0), OpenCone.mk 1 (PUnit.unit : PUnit.{1}))).2)

/-- The map `t ↦ t²` of the half-line has all derivatives at the cone point and no conically smooth
inverse there. -/
theorem not_square :
    ¬ IsConicallySmoothBasicEmbedding (Conical.finiteSet PUnit.{1}) (Conical.finiteSet PUnit.{1})
      (i := 0) (j := 0) (onHalfLine fun t => t ^ 2) := by
  intro h
  have hsq : ∀ z, onHalfLine (fun t => t ^ 2) (onHalfLine NNReal.sqrt z) = z := fun z =>
    Prod.ext rfl (by simp [mk_radius])
  have hs := h.2.2.2.2 (onHalfLine NNReal.sqrt) fun z => Prod.ext rfl (by simp [mk_radius])
  obtain ⟨W, hW, hW0, hk⟩ := hs.exists_along 0 ⟨_, hsq _⟩ (OpenCone.mk_eq_apex_iff.2
    (show NNReal.sqrt (OpenCone.radius (OpenCone.apex : OpenCone PUnit.{1})) = 0 by simp))
  obtain ⟨-, -, Dg, -, hD⟩ := hk 1
  let x : (EuclideanSpace ℝ (Fin 0) × EuclideanSpace ℝ (Fin 0)) × OpenCone PUnit.{1} :=
    ((0, 0), OpenCone.mk 1 PUnit.unit)
  refine not_tendsto_sqrt _ (((continuous_snd.tendsto _).comp (hD x ⟨⟨_, hsq _⟩, hW0⟩).2).comp
    (tendsto_nhdsWithin_iff.2 ⟨(tendsto_id.prodMk_nhds tendsto_const_nhds).mono_left
      nhdsWithin_le_nhds, ?_⟩ : Tendsto (fun t : ℝ≥0 => (t, x)) _ _))
  have hray : Tendsto (fun t : ℝ≥0 => coneRay (t, x)) (𝓝[>] 0) (𝓝 (0, OpenCone.apex)) := by
    refine Tendsto.mono_left (Continuous.tendsto' ?_ 0 _ ?_) nhdsWithin_le_nhds
    · exact ((continuous_const (y := (0 : EuclideanSpace ℝ (Fin 0)))).prodMk
        (Conical.continuous_scale₂.comp (continuous_id.prodMk continuous_const))).congr
          fun t => Prod.ext (Subsingleton.elim _ _) rfl
    · exact Prod.ext (Subsingleton.elim _ _) (by simp [coneRay])
  filter_upwards [self_mem_nhdsWithin, hray.eventually (hW.mem_nhds hW0)] with t ht htW
  exact ⟨ht, ⟨⟨_, hsq _⟩, hW0⟩, ⟨_, hsq _⟩, htW⟩

theorem exists_mem_charts :
    ∃ ψ : BasicChart ConicallySmoothStructure (Conical.finiteSet PUnit.{1}).toStratifiedSpace,
      ψ ∈ (Conical.finiteSet PUnit.{1}).charts :=
  ⟨_, mem_image_of_mem _ ((Conical.exists_finiteSet PUnit.{1}).choose_spec ⟨PUnit.unit, rfl⟩)⟩

/-- The map `t ↦ (t - 1)³ + 1` of the half-line is conically smooth, and its inverse is not
differentiable at `1`. -/
theorem not_flat :
    ¬ IsConicallySmoothBasicEmbedding (Conical.finiteSet PUnit.{1}) (Conical.finiteSet PUnit.{1})
      (i := 0) (j := 0) (onHalfLine flat) := by
  intro h
  obtain ⟨ψ, hψ⟩ := exists_mem_charts
  exact not_smoothOn_flat_symm hψ
    ((h.2.2.2.2 (onHalfLine flat.symm) (onHalfLine_symm_onHalfLine flat)).comp
      (smoothOn_coneChart _ hψ _ univ) fun z _ => ⟨_, onHalfLine_symm_onHalfLine flat.symm _⟩)

/-- The inverse of `t ↦ (t - 1)³ + 1` is smooth at the cone point and not at `1`. -/
theorem not_flat_symm :
    ¬ IsConicallySmoothBasicEmbedding (Conical.finiteSet PUnit.{1}) (Conical.finiteSet PUnit.{1})
      (i := 0) (j := 0) (onHalfLine flat.symm) := by
  intro h
  obtain ⟨ψ, hψ⟩ := exists_mem_charts
  exact not_smoothOn_flat_symm hψ (h.2.1 ψ hψ).2.2.1

/-! ### Missing the cone-locus of the target -/

/-- The line as the open leg of the half-line, by `exp` after a diffeomorphism. -/
theorem basicEmbedding_leg {e : ℝ ≃ₜ ℝ} (he : ContDiff ℝ ∞ e) (he' : ContDiff ℝ ∞ e.symm) :
    IsConicallySmoothBasicEmbedding Conical.emptySpace (Conical.finiteSet PUnit.{1})
      (i := 1) (j := 0) (leg e) :=
  Checks.ConicalBasicEmbedding.isConicallySmoothBasicEmbedding (isStratifiedOpenEmbedding_leg e)
    ⟨isOpenEmbedding_leg e, smoothOn_leg he, fun _ hh => smoothOn_inverse_leg he' hh⟩

/-- The cube root of the line, put into the leg of the half-line, is not conically smooth. -/
theorem not_leg_cubeRoot :
    ¬ IsConicallySmoothBasicEmbedding Conical.emptySpace (Conical.finiteSet PUnit.{1})
      (i := 1) (j := 0) (leg cube.symm) := by
  intro h
  obtain ⟨χ, hχ⟩ := exists_mem_charts
  let g : EuclideanSpace ℝ (Fin 1) × OpenCone StratifiedSpace.empty.{0}.carrier →
      (EuclideanSpace ℝ (Fin 0) × ℝ × EuclideanSpace ℝ (Fin χ.dim)) × OpenCone χ.link.carrier :=
    fun z => ((0, cube.symm (z.1 0), 0), OpenCone.apex)
  obtain ⟨-, Df, -, hD⟩ := h.2.2.2.1 (fun p => snd_leg_ne_apex _ _) χ hχ id IsOpenEmbedding.id
    (fun k => Checks.ConicalBasicEmbedding.conicallyContDiffAt_id) g
    (funext fun z => Prod.ext (Subsingleton.elim _ _) rfl) (fun _ => rfl) 1
  refine not_tendsto_cube_symm _ (((continuous_fst.snd.fst.tendsto _).comp
    (hD ((0, EuclideanSpace.single (0 : Fin 1) 1), OpenCone.apex)).2).congr fun t => ?_)
  simp [coneQuotient, coneRay, cube_symm_zero, g]

end ComplementaryLemmas.ConicalBasicEmbedding

end
