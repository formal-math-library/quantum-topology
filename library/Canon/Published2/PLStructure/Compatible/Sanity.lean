import Canon.Lemmas.Checks.PiecewiseLinearMaps
import Canon.Lemmas.PiecewiseLinear.RealSegment
import Canon.Published2.PLStructure.Compatible
import Canon.PL.Map.Sanity
import Mathlib.Analysis.Convex.Intrinsic

/-!
# Tests for compatible triangulations

If the second triangulation is onto, compatibility says that the transition map is piecewise linear;
for finite triangulations of the whole space this means that it is affine on the simplices of a
subdivision. The relation is reflexive, transitive and, for triangulations of the whole space,
symmetric. Two triangulations of an interval are compatible if their transition map is bent at one
point, and not if it is the square.
-/

namespace Published2.PLStructureSanity

open Published2.PLStructure Geometry Set
open scoped Manifold

variable {E F G M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F]
  [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G] {K : SimplicialComplex ℝ E}
  {f : K.space → M} {L : SimplicialComplex ℝ F} {g : L.space → M} {N : SimplicialComplex ℝ G}
  {k : N.space → M} {U : Set M}

/-- If `g` is a bijection from `|L|` to `M`, two triangulations are compatible over `U` exactly if
the map `g⁻¹ ∘ f` is piecewise linear on the part of `|K|` over `U`. -/
theorem iff_isPLMap (g : L.space ≃ M) : IsCompatibleOver K f L g U ↔
    PL.IsPLMap 𝓘(ℝ, F) fun x : {x : E | ∃ hx : x ∈ K.space, f ⟨x, hx⟩ ∈ U} =>
      (g.symm (f ⟨x, x.2.fst⟩) : F) := by
  constructor
  · rintro ⟨h, hh, hg⟩
    convert hh with x
    obtain ⟨hx, he⟩ := hg x
    rw [← he, Equiv.symm_apply_apply]
  · exact fun h => ⟨_, h, fun x => ⟨Subtype.prop _, g.apply_symm_apply _⟩⟩

/-- A triangulation is compatible with itself. -/
theorem refl : IsCompatibleOver K f K f U :=
  ⟨Subtype.val, PL.isPLMap_model_iff.2 ⟨continuous_subtype_val, fun _ =>
    PL.isAffineSelectionAt_of_eventually_eq_affine (AffineMap.id ℝ E) (.of_forall fun _ => rfl)⟩,
      fun x => ⟨x.2.fst, rfl⟩⟩

/-- Compatibility over a set passes to its subsets. -/
theorem mono {U' : Set M} (h : IsCompatibleOver K f L g U) (hU : U' ⊆ U) :
    IsCompatibleOver K f L g U' := by
  obtain ⟨h, hh, hg⟩ := h
  have hsub : MapsTo (AffineMap.id ℝ E) {x : E | ∃ hx : x ∈ K.space, f ⟨x, hx⟩ ∈ U'}
      {x : E | ∃ hx : x ∈ K.space, f ⟨x, hx⟩ ∈ U} := fun x hx => ⟨hx.1, hU hx.2⟩
  exact ⟨_, PL.isPLMap_comp_affine hh (AffineMap.id ℝ E) continuous_id hsub, fun x => hg _⟩

/-- Compatibility over a set is transitive. -/
theorem trans (h : IsCompatibleOver K f L g U) (h' : IsCompatibleOver L g N k U) :
    IsCompatibleOver K f N k U := by
  obtain ⟨h, hh, hg⟩ := h
  obtain ⟨h', hh', hk⟩ := h'
  have hU (x) : h x ∈ {y : F | ∃ hy : y ∈ L.space, g ⟨y, hy⟩ ∈ U} :=
    ⟨(hg x).fst, (hg x).snd.symm.subst x.2.snd⟩
  refine ⟨_, PL.MapSanity.isPLMap_comp hh hU hh', fun x => ?_⟩
  obtain ⟨hx, he⟩ := hk ⟨h x, hU x⟩
  exact ⟨hx, he.trans (hg x).snd⟩

/-- Two finite triangulations of `M` are compatible over `M` exactly if the first one has a
subdivision on each of whose simplices the map to the second one is affine. -/
theorem iff_exists_subdivision [FiniteDimensional ℝ E] [FiniteDimensional ℝ F]
    (hK : K.faces.Finite) (g : L.space ≃ M) : IsCompatibleOver K f L g univ ↔
      ∃ T : SimplicialComplex ℝ E, T.faces.Finite ∧ T.space = K.space ∧
        ∀ s ∈ T.faces, ∃ a : E →ᵃ[ℝ] F, ∀ x : K.space, (x : E) ∈ convexHull ℝ (s : Set E) →
          (g.symm (f x) : F) = a x := by
  rw [iff_isPLMap, ← Checks.PiecewiseLinearMaps.isPLMap_iff_exists_subdivision hK]
  constructor
  · exact fun h => PL.isPLMap_comp_affine h (AffineMap.id ℝ E) continuous_id
      (P' := K.space) fun x hx => ⟨hx, mem_univ _⟩
  · exact fun h => PL.isPLMap_comp_affine h (AffineMap.id ℝ E) continuous_id
      (P' := {x : E | ∃ hx : x ∈ K.space, f ⟨x, hx⟩ ∈ univ}) fun x hx => hx.fst

/-- An affine map that is injective on a convex set has an affine left inverse there. -/
theorem exists_leftInverse {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [AddCommGroup F] [Module ℝ F] (a : E →ᵃ[ℝ] F) {C : Set E}
    (hC : Convex ℝ C) (ha : InjOn a C) : ∃ b : F →ᵃ[ℝ] E, ∀ x ∈ C, b (a x) = x := by
  obtain rfl | hne := C.eq_empty_or_nonempty
  · exact ⟨AffineMap.const ℝ F 0, fun x hx => hx.elim⟩
  obtain ⟨-, c, hc, rfl⟩ := hne.intrinsicInterior hC
  have hcC : (c : E) ∈ C := interior_subset (s := Subtype.val ⁻¹' C) hc
  have hker : LinearMap.ker (a.linear.domRestrict (vectorSpan ℝ C)) = ⊥ := by
    refine LinearMap.ker_eq_bot'.2 fun v hv => ?_
    have hline : Continuous fun t : ℝ => (⟨t • (v : E) + c, AffineSubspace.vadd_mem_of_mem_direction
        (((direction_affineSpan ℝ C).symm ▸ (vectorSpan ℝ C).smul_mem t v.2)) c.2⟩ :
          affineSpan ℝ C) := by fun_prop
    have h0 := hline.continuousAt.preimage_mem_nhds (x := 0)
      (t := interior (Subtype.val ⁻¹' C)) (isOpen_interior.mem_nhds (by simpa using hc))
    obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.1 h0
    have h1 : (ε / 2) • (v : E) + c ∈ C := interior_subset (s := Subtype.val ⁻¹' C)
      (hball (by rw [Metric.mem_ball, dist_zero_right, Real.norm_of_nonneg] <;> linarith))
    have h2 := ha h1 hcC ((a.map_vadd c _).trans (by
      rw [map_smul, show a.linear v = 0 from hv, smul_zero, zero_vadd]))
    have h3 := (smul_eq_zero.1 (add_eq_right.1 h2)).resolve_left (half_pos hε).ne'
    exact Subtype.ext h3
  obtain ⟨g, hg⟩ := LinearMap.exists_leftInverse_of_injective _ hker
  refine ⟨AffineMap.mk' (fun y => (g (y - a c) : E) + c) ((vectorSpan ℝ C).subtype ∘ₗ g) (a c)
    fun y => ?_, fun x hx => ?_⟩
  · simp
  · have h1 := LinearMap.congr_fun hg ⟨x - c, vsub_mem_vectorSpan ℝ hx hcC⟩
    have h2 : a x - a c = a.linear (x - c) := (a.linearMap_vsub x c).symm
    rw [AffineMap.coe_mk', h2]
    exact (congrArg (fun v : vectorSpan ℝ C => (v : E) + c) h1).trans (sub_add_cancel x _)

/-- The relation is symmetric for triangulations of `M`, the first of which is finite. -/
theorem symm [TopologicalSpace M] [FiniteDimensional ℝ E] [FiniteDimensional ℝ F]
    (hK : K.faces.Finite) (f : K.space ≃ₜ M) (g : L.space ≃ₜ M)
    (h : IsCompatibleOver K f L g univ) : IsCompatibleOver L g K f univ := by
  obtain ⟨T, hT, hTK, hTa⟩ := (iff_exists_subdivision hK g.toEquiv).1 h
  classical
  refine (iff_isPLMap f.toEquiv).2 ?_
  have hc : Continuous fun y : {y : F | ∃ hy : y ∈ L.space, g ⟨y, hy⟩ ∈ univ} =>
      (f.symm (g ⟨y, y.2.fst⟩) : E) := by fun_prop
  refine PL.MapSanity.isPLMap_of_affine_on_finite_cover hc (hT.toFinset.image fun s : Finset E =>
    {y : F | ∃ hy : y ∈ L.space, (f.symm (g ⟨y, hy⟩) : E) ∈ convexHull ℝ (s : Set E)}) ?_ ?_
  · rintro y ⟨hy, -⟩
    obtain ⟨s, hs, hys⟩ := SimplicialComplex.mem_space_iff.1
      (hTK.ge (f.symm (g ⟨y, hy⟩)).2)
    exact mem_iUnion₂.2 ⟨_, Finset.mem_image_of_mem _ (hT.mem_toFinset.2 hs), hy, hys⟩
  · intro S hS
    obtain ⟨s, hs, rfl⟩ := Finset.mem_image.1 hS
    have hs := hT.mem_toFinset.1 hs
    obtain ⟨a, ha⟩ := hTa s hs
    have hsK : convexHull ℝ (s : Set E) ⊆ K.space := hTK ▸ T.convexHull_subset_space hs
    obtain ⟨b, hb⟩ := exists_leftInverse a (convex_convexHull ℝ (s : Set E))
      fun x hx y hy hxy => by
        have h1 := ha ⟨x, hsK hx⟩ hx
        have h2 := ha ⟨y, hsK hy⟩ hy
        have h3 := f.injective (g.symm.injective (Subtype.ext (h1.trans (hxy.trans h2.symm))))
        exact congrArg Subtype.val h3
    refine ⟨b, fun y hy => ?_⟩
    have h1 := ha (f.symm (g ⟨y, y.2.fst⟩)) hy.snd
    simp only [Homeomorph.apply_symm_apply, Homeomorph.coe_symm_toEquiv,
      Homeomorph.symm_apply_apply] at h1
    exact ((congrArg b h1).trans (hb _ hy.snd)).symm

/-- On the interval `[0, 1]` the triangulations by one edge with the maps `x ↦ x ^ 2` and `x ↦ x`
are not compatible over the open interval. -/
theorem not_isCompatibleOver_sq :
    ¬ IsCompatibleOver (SimplicialComplex.realSegment 0 1 one_pos) (fun x => (x : ℝ) ^ 2)
      (SimplicialComplex.realSegment 0 1 one_pos) Subtype.val (Ioo 0 1) := by
  rintro ⟨h, hh, hg⟩
  have hK := SimplicialComplex.space_realSegment (one_pos (α := ℝ))
  have hmem (x : ℝ) (hx : x ∈ Ioo (0 : ℝ) 1) : ∃ hx : x ∈ (SimplicialComplex.realSegment (0 : ℝ) 1
      one_pos).space, x ^ 2 ∈ Ioo (0 : ℝ) 1 :=
    ⟨hK.ge ⟨hx.1.le, hx.2.le⟩, pow_pos hx.1 2, pow_lt_one₀ hx.1.le hx.2 two_ne_zero⟩
  obtain ⟨u, hu, A, hA⟩ := (PL.isPLMap_model_iff.1 hh).2 ⟨1 / 2, hmem _ (by norm_num)⟩
  -- an affine map agrees with the square at two points at most
  have hfin (a : ℝ →ᵃ[ℝ] ℝ) : {y : ℝ | y ^ 2 = a y}.Finite := by
    open Polynomial in
    refine (finite_setOfPred_isRoot (monic_X_pow_sub (n := 2)
      ((degree_linear_le (a := a.linear 1) (b := a 0)).trans_lt (by norm_num))).ne_zero).subset
        fun y hy => ?_
    have h1 : a y = a.linear y + a 0 := congrFun a.decomp y
    have h2 : a.linear y = y * a.linear 1 := by
      rw [← smul_eq_mul, ← map_smul, smul_eq_mul, mul_one]
    simp only [IsRoot.def, eval_sub, eval_pow, eval_X, eval_add, eval_mul, eval_C, mem_ofPred_eq]
    rw [show y ^ 2 = a y from hy, h1, h2]
    ring
  obtain ⟨v, hv, hvu⟩ := mem_nhds_subtype _ _ _ |>.1 hu
  have hv' : v ∩ Ioo 0 1 ∈ nhds (1 / 2 : ℝ) :=
    Filter.inter_mem hv (Ioo_mem_nhds (by norm_num) (by norm_num))
  refine infinite_of_mem_nhds _ hv' ((A.finite_toSet.biUnion fun a _ => hfin a).subset ?_)
  intro y hy
  obtain ⟨a, ha, hay⟩ := hA ⟨y, hmem y hy.2⟩ (hvu hy.1)
  exact mem_iUnion₂.2 ⟨a, ha, ((hg ⟨y, hmem y hy.2⟩).snd.symm).trans hay⟩

/-- Two triangulations of the interval `[0, 1]` by one edge are compatible: the identity and the map
that stretches the first half by `1 / 2` and the second half by `3 / 2`. -/
theorem isCompatibleOver_max :
    IsCompatibleOver (SimplicialComplex.realSegment 0 1 one_pos)
      (fun x => max (x / 2 : ℝ) (3 * x / 2 - 1 / 2))
      (SimplicialComplex.realSegment 0 1 one_pos) Subtype.val univ := by
  classical
  let a : ℝ →ᵃ[ℝ] ℝ := (1 / 2 : ℝ) • AffineMap.id ℝ ℝ
  let b : ℝ →ᵃ[ℝ] ℝ := (3 / 2 : ℝ) • AffineMap.id ℝ ℝ - AffineMap.const ℝ ℝ (1 / 2)
  refine ⟨fun x => max (x / 2 : ℝ) (3 * x / 2 - 1 / 2), PL.isPLMap_model_iff.2 ⟨by fun_prop,
    fun x => ⟨univ, Filter.univ_mem, {a, b}, fun y _ => ?_⟩⟩, fun x => ⟨?_, rfl⟩⟩
  · rcases max_choice (y / 2 : ℝ) (3 * y / 2 - 1 / 2) with h | h
    · exact ⟨a, by simp, h.trans (by simp [a]; ring)⟩
    · exact ⟨b, by simp, h.trans (by simp [b]; ring)⟩
  · have hK := SimplicialComplex.space_realSegment (one_pos (α := ℝ))
    have hx := hK.le x.2.fst
    exact hK.ge ⟨le_max_of_le_left (by linarith [hx.1]), max_le (by linarith [hx.2])
      (by linarith [hx.2])⟩

/-- Over the empty set this triangulation of the interval is compatible with every other one. -/
theorem isCompatibleOver_empty (L : SimplicialComplex ℝ ℝ) (g : L.space → ℝ) :
    IsCompatibleOver (SimplicialComplex.realSegment 0 1 one_pos) (fun x => (x : ℝ) ^ 2) L g ∅ :=
  ⟨fun _ => 0, PL.isPLMap_model_iff.2 ⟨continuous_const, fun x => x.2.snd.elim⟩,
    fun x => x.2.snd.elim⟩

end Published2.PLStructureSanity
