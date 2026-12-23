import Canon.Published3.Topology.LocallyContractibleAt
import Mathlib.Analysis.Convex.Contractible
import Mathlib.Geometry.Manifold.ChartedSpace
import Mathlib.Topology.Instances.Rat
import Mathlib.Topology.Separation.Lemmas

/-!
# Tests for local strong contractibility at a point

It suffices that one neighbourhood contracts in the whole space. Vector spaces and manifolds are
locally strongly contractible at every point, a totally disconnected space only at its isolated
points, and the cone over the rational points of a line is contractible, but not locally strongly
contractible at a point of its base.
-/

namespace Published3.LocallyContractibleAtSanity

open Topology Set
open scoped unitInterval

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]

/-- It suffices that some neighbourhood of `x` contracts to `x` in the whole space, with `x`
fixed. -/
theorem isLocallyStronglyContractibleAt_iff_exists (x : X) :
    IsLocallyStronglyContractibleAt x ↔ ∃ V ∈ 𝓝 x, (⟨Subtype.val, continuous_subtype_val⟩ :
      C(V, X)).HomotopicRel (.const V x) (Subtype.val ⁻¹' {x}) := by
  constructor
  · intro h
    obtain ⟨V, hVU, hV, ⟨F⟩⟩ := h univ Filter.univ_mem
    exact ⟨V, hV, ⟨F.compContinuousMap ⟨Subtype.val, continuous_subtype_val⟩⟩⟩
  · rintro ⟨V, hV, ⟨F⟩⟩ U hU
    have hx : x ∈ V := mem_of_mem_nhds hV
    obtain ⟨A, W, hA, hW, hIA, hxW, hAW⟩ := generalized_tube_lemma (s := (univ : Set I))
      (t := {(⟨x, hx⟩ : V)}) isCompact_univ isCompact_singleton
      (n := F ⁻¹' interior U) (isOpen_interior.preimage F.continuous) (by
        rintro ⟨t, v⟩ ⟨-, hv⟩
        rw [mem_singleton_iff] at hv
        subst hv
        rw [mem_preimage, F.eq_fst t (by exact rfl)]
        exact mem_interior_iff_mem_nhds.mpr hU)
    have hF : ∀ (t : I) (v : V), v ∈ W → F (t, v) ∈ U := fun t v hv =>
      interior_subset (hAW ⟨hIA (mem_univ t), hv⟩)
    have hWV : ∀ v : (Subtype.val '' W : Set X), v.1 ∈ V := by
      rintro ⟨_, v, -, rfl⟩
      exact v.2
    have hW' : ∀ v : (Subtype.val '' W : Set X), (⟨v.1, hWV v⟩ : V) ∈ W := by
      rintro ⟨_, v, hv, rfl⟩
      exact hv
    refine ⟨Subtype.val '' W, ?_, ?_, ⟨?_⟩⟩
    · rintro _ ⟨v, hv, rfl⟩
      simpa using hF 0 v hv
    · rw [← map_nhds_subtype_coe_eq_nhds hx hV]
      exact Filter.image_mem_map (hW.mem_nhds (hxW rfl))
    · exact
        { toFun := fun p => ⟨F (p.1, ⟨p.2.1, hWV p.2⟩), hF _ _ (hW' p.2)⟩
          continuous_toFun := by fun_prop
          map_zero_left := fun v => Subtype.ext (F.apply_zero _)
          map_one_left := fun v => Subtype.ext (F.apply_one _)
          prop' := fun t v hv => Subtype.ext (F.eq_fst t hv) }

/-- A real topological vector space is locally strongly contractible at every point. -/
theorem isLocallyStronglyContractibleAt_vectorSpace {E : Type*} [AddCommGroup E] [Module ℝ E]
    [TopologicalSpace E] [IsTopologicalAddGroup E] [ContinuousSMul ℝ E] (x : E) :
    IsLocallyStronglyContractibleAt x :=
  (isLocallyStronglyContractibleAt_iff_exists x).mpr ⟨univ, Filter.univ_mem, ⟨
    { toFun := fun p => p.2.1 + (p.1 : ℝ) • (x - p.2.1)
      continuous_toFun := by fun_prop
      map_zero_left := fun v => by simp
      map_one_left := fun v => by simp
      prop' := fun t v (hv : v.1 = x) => by simp [hv] }⟩⟩

/-- Local contractibility at a point is a local property. -/
theorem isLocallyStronglyContractibleAt_iff_of_isOpenEmbedding {f : X → Y} (hf : IsOpenEmbedding f)
    (x : X) : IsLocallyStronglyContractibleAt (f x) ↔ IsLocallyStronglyContractibleAt x := by
  constructor
  · intro h
    obtain ⟨V, hVU, hV, ⟨F⟩⟩ := h (range f) (hf.isOpen_range.mem_nhds (mem_range_self x))
    let e := hf.isEmbedding.toHomeomorph
    refine (isLocallyStronglyContractibleAt_iff_exists x).mpr ⟨f ⁻¹' V,
      hf.continuous.continuousAt.preimage_mem_nhds hV, ⟨?_⟩⟩
    exact
      { toFun := fun p => e.symm (F (p.1, ⟨f p.2.1, p.2.2⟩))
        continuous_toFun := e.symm.continuous.comp (F.continuous.comp (by
          have := hf.continuous
          fun_prop))
        map_zero_left := fun v => by
          rw [F.apply_zero]
          exact e.symm_apply_apply v.1
        map_one_left := fun v => by
          rw [F.apply_one]
          exact e.symm_apply_apply x
        prop' := fun t v hv => by
          have h1 := F.eq_fst t (x := ⟨f v.1, v.2⟩) (congrArg f hv)
          exact (congrArg e.symm h1).trans (e.symm_apply_apply v.1) }
  · intro h
    obtain ⟨V, hV, ⟨F⟩⟩ := (isLocallyStronglyContractibleAt_iff_exists x).mp h
    let e := hf.isEmbedding.homeomorphImage V
    have he : ∀ y, f (e.symm y).1 = y.1 := fun y => congrArg Subtype.val (e.apply_symm_apply y)
    refine (isLocallyStronglyContractibleAt_iff_exists (f x)).mpr
      ⟨f '' V, hf.isOpenMap.image_mem_nhds hV, ⟨?_⟩⟩
    exact
      { toFun := fun p => f (F (p.1, e.symm p.2))
        continuous_toFun := hf.continuous.comp (F.continuous.comp (by fun_prop))
        map_zero_left := fun y => (congrArg f (F.apply_zero _)).trans (he y)
        map_one_left := fun y => congrArg f (F.apply_one _)
        prop' := fun t y hy => (congrArg f (F.eq_fst t (hf.injective ((he y).trans hy)))).trans
          (he y) }

/-- A manifold modelled on a real topological vector space is locally strongly contractible at every
point. -/
theorem isLocallyStronglyContractibleAt_manifold {E M : Type*} [AddCommGroup E] [Module ℝ E]
    [TopologicalSpace E] [IsTopologicalAddGroup E] [ContinuousSMul ℝ E] [TopologicalSpace M]
    [ChartedSpace E M] (x : M) : IsLocallyStronglyContractibleAt x := by
  let e := chartAt E x
  have h1 := isLocallyStronglyContractibleAt_iff_of_isOpenEmbedding
    e.open_source.isOpenEmbedding_subtypeVal ⟨x, mem_chart_source E x⟩
  have h2 := isLocallyStronglyContractibleAt_iff_of_isOpenEmbedding e.isOpenEmbedding_restrict
    ⟨x, mem_chart_source E x⟩
  exact h1.mpr (h2.mp (isLocallyStronglyContractibleAt_vectorSpace _))

/-- A totally disconnected space is locally strongly contractible only at its isolated points. -/
theorem isLocallyStronglyContractibleAt_iff_of_totallyDisconnected [TotallyDisconnectedSpace X]
    (x : X) : IsLocallyStronglyContractibleAt x ↔ IsOpen {x} := by
  rw [isLocallyStronglyContractibleAt_iff_exists, isOpen_singleton_iff_nhds_eq_pure]
  constructor
  · rintro ⟨V, hV, ⟨F⟩⟩
    refine le_antisymm (Filter.le_pure_iff.mpr (Filter.mem_of_superset hV fun v hv => ?_))
      (pure_le_nhds x)
    have h := (isPreconnected_univ.image (fun t : I => F (t, ⟨v, hv⟩))
      (by fun_prop)).subsingleton ⟨0, mem_univ 0, rfl⟩ ⟨1, mem_univ 1, rfl⟩
    simpa using h
  · intro h
    exact ⟨{x}, h ▸ Filter.mem_pure.mpr rfl, ⟨(ContinuousMap.HomotopyRel.refl _ _).cast rfl
      (ContinuousMap.ext fun v => v.2)⟩⟩

/-- The rational numbers are locally strongly contractible at no point. -/
theorem not_isLocallyStronglyContractibleAt_rat (x : ℚ) : ¬ IsLocallyStronglyContractibleAt x := by
  rw [isLocallyStronglyContractibleAt_iff_of_totallyDisconnected]
  exact not_isOpen_singleton x

/-- The cone with apex `0` over the rational points of a line in the plane. -/
def rationalCone : Set (ℝ × ℝ) :=
  {p | 0 ≤ p.2 ∧ p.2 ≤ 1 ∧ ∃ q : ℚ, p.1 = q * p.2}

/-- The cone over the rational points is contractible, but it is not locally strongly contractible
at a point of its base. -/
theorem rationalCone_contractible_not_locally :
    ContractibleSpace rationalCone ∧
      ∀ x : rationalCone, x.1 = (0, 1) → ¬ IsLocallyStronglyContractibleAt x := by
  constructor
  · refine StarConvex.contractibleSpace (x := 0) ?_ ⟨0, le_rfl, zero_le_one, 0, by simp⟩
    rw [starConvex_zero_iff]
    rintro p ⟨h0, h1, q, hq⟩ a ha ha1
    refine ⟨mul_nonneg ha h0, mul_le_one₀ ha1 h0 h1, q, ?_⟩
    simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul, hq]
    ring
  · intro x hx h
    obtain ⟨V, hVU, hV, ⟨F⟩⟩ := h {p | 0 < p.1.2}
      ((isOpen_lt continuous_const (by fun_prop)).mem_nhds (by simp [hx]))
    let g : ℚ → rationalCone := fun q => ⟨(q, 1), zero_le_one, le_rfl, q, by simp⟩
    have hg : Continuous g :=
      (Rat.continuous_coe_real.prodMk continuous_const).subtype_mk _
    have hg0 : g 0 = x := Subtype.ext (by simp [g, hx])
    obtain ⟨q, hqV, hq⟩ := ((hg.continuousAt.eventually (hg0 ▸ hV)).filter_mono
      nhdsWithin_le_nhds |>.and (self_mem_nhdsWithin (s := {(0 : ℚ)}ᶜ))).exists
    let c : I → ℝ := fun t => (F (t, ⟨g q, hqV⟩)).1.1.1 / (F (t, ⟨g q, hqV⟩)).1.1.2
    have hc : Continuous c := by
      refine Continuous.div (by fun_prop) (by fun_prop) fun t => ?_
      exact (F (t, ⟨g q, hqV⟩)).2.ne'
    have hcr : range c ⊆ range ((↑) : ℚ → ℝ) := by
      rintro _ ⟨t, rfl⟩
      obtain ⟨-, -, r, hr⟩ := (F (t, ⟨g q, hqV⟩)).1.2
      exact ⟨r, ((div_eq_iff (F (t, ⟨g q, hqV⟩)).2.ne').mpr hr).symm⟩
    have h01 := Set.Countable.isTotallyDisconnected (countable_range _) (range c) hcr
      (isPreconnected_range hc) ⟨0, rfl⟩ ⟨1, rfl⟩
    have h0 : c 0 = q := by
      simp only [c, F.apply_zero]
      exact div_one (q : ℝ)
    have h1 : c 1 = 0 := by simp [c, hx]
    exact hq (Rat.cast_eq_zero.mp (h0.symm.trans (h01.trans h1)))

/-- A space that is locally strongly contractible at every point is locally contractible. -/
theorem locallyContractibleSpace_of_forall (h : ∀ x : X, IsLocallyStronglyContractibleAt x) :
    LocallyContractibleSpace X := fun x U hU => by
  obtain ⟨V, hVU, hV, hF⟩ := h x U hU
  exact ⟨V, hVU, hV, _, hF.homotopic⟩

end Published3.LocallyContractibleAtSanity
