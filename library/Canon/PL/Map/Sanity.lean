import Canon.PL.Map
import Canon.PL.Map.Witnesses.HalfSpace
import Canon.PL.Map.Witnesses.Punctured
import Canon.PL.Groupoid.Witnesses.Segment

/-!
# Tests for `PL.IsPLMap`

General properties (continuity, independence of the chart, the reading in the model space,
composition), genuine examples (the minimum of finitely many linear functionals, a properly
embedded pyramid over the square and the boundary of a cube in the closed half-space, and the
boundary of a cube around a removed point, which is an essential sphere), and two non-examples
(a parabolic trough, which is smooth and not piecewise linear, and a torn square, which is a
local affine selection and not continuous).  On a compact domain the piecewise-linear maps to a
normed space are the continuous maps that are affine on each of finitely many sets covering the
domain, and on a segment they are the continuous functions that are affine on the intervals of a
finite subdivision; the absolute value is one, a step function is not.  In finite dimension the
sets of the cover can be taken closed, as the simplices of a subdivision are.  Outside polyhedra
the condition still makes sense: the inclusion of a round ball satisfies it.
-/

namespace PL

namespace MapSanity

open Set Filter Topology
open scoped Manifold

section General

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  {I : ModelWithCorners ℝ E H}

/-- A piecewise-linear map is continuous. -/
theorem continuous_of_isPLMap [HasGroupoid M (plGroupoid I)] {P : Set V} {g : P → M}
    (hg : IsPLMap I g) : Continuous g :=
  PL.continuous_of_isPLMap hg

/-- Independence of the chart: on a piecewise-linear manifold, a continuous map that near every
point is an affine selection in some chart of the maximal piecewise-linear atlas is piecewise
linear, that is, it is an affine selection in every such chart. -/
theorem isPLMap_of_exists_chart [HasGroupoid M (plGroupoid I)] {P : Set V} {g : P → M}
    (hg : Continuous g)
    (h : ∀ p : P, ∃ e ∈ (plGroupoid I).maximalAtlas M, g p ∈ e.source ∧
      IsAffineSelectionAt (Subtype.val : P → V) (fun q => I (e (g q))) p) :
    IsPLMap I g :=
  PL.isPLMap_of_exists_chart hg h

/-- In the model space itself, charted by the identity, a map is piecewise linear exactly when it
is continuous and near every point a selection among finitely many affine maps, read in the
coordinates of the model with corners. -/
theorem isPLMap_model_iff {P : Set V} {g : P → H} :
    IsPLMap I g ↔ Continuous g ∧
      ∀ p : P, IsAffineSelectionAt (Subtype.val : P → V) (fun q => I (g q)) p :=
  PL.isPLMap_model_iff

/-- Precomposition with an affine map of the ambient vector spaces preserves piecewise
linearity. -/
theorem isPLMap_comp_affine [HasGroupoid M (plGroupoid I)] {V' : Type*} [NormedAddCommGroup V']
    [NormedSpace ℝ V'] {P : Set V} {P' : Set V'} {g : P → M} (hg : IsPLMap I g) (a : V' →ᵃ[ℝ] V)
    (ha : Continuous a) (hmaps : MapsTo a P' P) : IsPLMap I (g ∘ hmaps.restrict a P' P) :=
  PL.isPLMap_comp_affine hg a ha hmaps

/-- Piecewise-linear maps compose: a piecewise-linear map from a subset `P` of a normed space
into a subset `Q` of a normed space, followed by a piecewise-linear map from `Q` to a manifold,
is piecewise linear. -/
theorem isPLMap_comp [HasGroupoid M (plGroupoid I)] {V' : Type*} [NormedAddCommGroup V']
    [NormedSpace ℝ V'] {P : Set V} {Q : Set V'} {f : P → V'} (hf : IsPLMap 𝓘(ℝ, V') f)
    (hfQ : ∀ p, f p ∈ Q) {g : Q → M} (hg : IsPLMap I g) :
    IsPLMap I fun p => g ⟨f p, hfQ p⟩ := by
  have hf' := PL.isPLMap_model_iff.mp hf
  have hc : Continuous fun p : P => (⟨f p, hfQ p⟩ : Q) := hf'.1.subtype_mk _
  refine ⟨hg.1.comp hc, fun e he p hp => ?_⟩
  exact IsAffineSelectionAt.comp (κ := (Subtype.val : Q → V'))
    (f' := fun p : P => (⟨f p, hfQ p⟩ : Q)) (g := fun y : Q => I (e (g y)))
    (hg.2 e he ⟨f p, hfQ p⟩ hp) (hf'.2 p) hc.continuousAt

/-- The minimum of finitely many continuous linear functionals is a piecewise-linear
function. -/
theorem isPLMap_inf'_linear (s : Finset (V →L[ℝ] ℝ)) (hs : s.Nonempty) :
    IsPLMap 𝓘(ℝ, ℝ) fun x : (univ : Set V) => s.inf' hs fun ℓ => ℓ x := by
  classical
  refine PL.isPLMap_model_iff.mpr ⟨?_, fun p => ?_⟩
  · exact Continuous.finset_inf'_apply hs fun ℓ _ => ℓ.continuous.comp continuous_subtype_val
  · refine ⟨univ, univ_mem, s.image fun ℓ : V →L[ℝ] ℝ => ℓ.toLinearMap.toAffineMap,
      fun y _ => ?_⟩
    obtain ⟨ℓ, hℓ, h⟩ := Finset.exists_mem_eq_inf' hs fun ℓ : V →L[ℝ] ℝ => ℓ (y : V)
    exact ⟨ℓ.toLinearMap.toAffineMap, Finset.mem_image.mpr ⟨ℓ, hℓ, rfl⟩, h⟩

/-- The form of the sources: a continuous map from a subset `P` of a normed space to a normed
space that is affine on each member of a finite family of sets covering `P`, such as the simplices
of a subdivision of a complex, is piecewise linear. -/
theorem isPLMap_of_affine_on_finite_cover {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
    {P : Set V} {g : P → W} (hg : Continuous g) (S : Finset (Set V)) (hS : P ⊆ ⋃ s ∈ S, s)
    (h : ∀ s ∈ S, ∃ a : V →ᵃ[ℝ] W, ∀ p : P, (p : V) ∈ s → g p = a p) :
    IsPLMap 𝓘(ℝ, W) g := by
  classical
  choose! a ha using h
  refine PL.isPLMap_model_iff.mpr ⟨hg, fun p => ⟨univ, univ_mem, S.image a, fun y _ => ?_⟩⟩
  obtain ⟨s, hs, hys⟩ := mem_iUnion₂.mp (hS y.2)
  exact ⟨a s, Finset.mem_image_of_mem a hs, ha s hs y hys⟩

/-- On a compact domain the condition is global and is the form of the sources: a map from a
compact subset `P` of a normed space to a normed space is piecewise linear exactly when it is
continuous and `P` is covered by finitely many sets on each of which it is the restriction of an
affine map. -/
theorem isPLMap_iff_affine_on_finite_cover_of_isCompact {W : Type*} [NormedAddCommGroup W]
    [NormedSpace ℝ W] {P : Set V} (hP : IsCompact P) {g : P → W} :
    IsPLMap 𝓘(ℝ, W) g ↔ Continuous g ∧ ∃ S : Finset (Set V), P ⊆ ⋃ s ∈ S, s ∧
      ∀ s ∈ S, ∃ a : V →ᵃ[ℝ] W, ∀ p : P, (p : V) ∈ s → g p = a p := by
  classical
  refine ⟨fun hg => ?_, fun ⟨hc, S, hS, h⟩ => isPLMap_of_affine_on_finite_cover hc S hS h⟩
  have : CompactSpace P := isCompact_iff_compactSpace.mp hP
  obtain ⟨hc, h⟩ := PL.isPLMap_model_iff.mp hg
  choose u hu A hA using h
  obtain ⟨t, ht⟩ := CompactSpace.elim_nhds_subcover u hu
  refine ⟨hc, (t.biUnion A).image fun a : V →ᵃ[ℝ] W => {v | ∀ h : v ∈ P, g ⟨v, h⟩ = a v},
    fun v hv => ?_, fun s hs => ?_⟩
  · have hmem : (⟨v, hv⟩ : P) ∈ ⋃ x ∈ t, u x := ht ▸ mem_univ _
    obtain ⟨x, hx, hpx⟩ := mem_iUnion₂.mp hmem
    obtain ⟨a, ha, hga⟩ := hA x ⟨v, hv⟩ hpx
    refine mem_iUnion₂.mpr ⟨_, Finset.mem_image_of_mem _ (Finset.mem_biUnion.mpr ⟨x, hx, ha⟩),
      fun _ => ?_⟩
    simpa using hga
  · obtain ⟨a, -, rfl⟩ := Finset.mem_image.mp hs
    exact ⟨a, fun p hp => hp p.2⟩

/-- Outside the domain of the sources: the domain need not be a polyhedron.  The inclusion of the
round unit ball of a normed space, being the restriction of an affine map, is piecewise linear in
the sense of the definition. -/
theorem isPLMap_inclusion_closedBall :
    IsPLMap 𝓘(ℝ, V) (Subtype.val : Metric.closedBall (0 : V) 1 → V) :=
  isPLMap_of_affine_on_finite_cover continuous_subtype_val {univ} (by simp)
    fun s _ => ⟨AffineMap.id ℝ V, fun _ _ => rfl⟩

/-- On a compact subset of a finite-dimensional space the pieces may be taken closed, as the
simplices of a subdivision of a polyhedron are: a map to a normed space is piecewise linear exactly
when it is continuous and affine on each of finitely many closed sets that cover the domain. -/
theorem isPLMap_iff_affine_on_closed_cover {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
    [FiniteDimensional ℝ V] {P : Set V} (hP : IsCompact P) {g : P → W} :
    IsPLMap 𝓘(ℝ, W) g ↔ Continuous g ∧ ∃ S : Finset (Set V), P ⊆ ⋃ s ∈ S, s ∧
      ∀ s ∈ S, IsClosed s ∧ ∃ a : V →ᵃ[ℝ] W, ∀ p : P, (p : V) ∈ s → g p = a p := by
  classical
  refine ⟨fun hg => ?_, fun ⟨hc, S, hS, h⟩ =>
    isPLMap_of_affine_on_finite_cover hc S hS fun s hs => (h s hs).2⟩
  obtain ⟨hc, S, hS, h⟩ := (isPLMap_iff_affine_on_finite_cover_of_isCompact hP).mp hg
  refine ⟨hc, S.image fun s => closure (s ∩ P), fun x hx => ?_, fun t ht => ?_⟩
  · obtain ⟨s, hs, hxs⟩ := mem_iUnion₂.1 (hS hx)
    exact mem_iUnion₂.2 ⟨_, Finset.mem_image_of_mem _ hs, subset_closure ⟨hxs, hx⟩⟩
  · obtain ⟨s, hs, rfl⟩ := Finset.mem_image.1 ht
    obtain ⟨a, ha⟩ := h s hs
    refine ⟨isClosed_closure, a, fun p hp => ?_⟩
    have hcl : IsClosed ((↑) '' {q : P | g q = a q} : Set V) :=
      hP.isClosed.isClosedEmbedding_subtypeVal.isClosedMap _
        (isClosed_eq hc (a.continuous_of_finiteDimensional.comp continuous_subtype_val))
    have hsub : s ∩ P ⊆ ((↑) '' {q : P | g q = a q} : Set V) :=
      fun x hx => ⟨⟨x, hx.2⟩, ha ⟨x, hx.2⟩ hx.1, rfl⟩
    obtain ⟨q, hq, hqp⟩ := hcl.closure_subset_iff.2 hsub hp
    exact Subtype.ext hqp ▸ hq

end General

section HalfSpace

/-- The pyramid `(x, y) ↦ (1 - max |x| |y|, x, y)` over the square is a properly embedded
piecewise-linear disc in the closed half-space: it is piecewise linear, injective, and a point
of the square goes to the boundary plane exactly when it lies on the frontier of the square. -/
theorem isPLMap_pyramid_proper :
    IsPLMap (𝓡∂ 3) pyramid ∧ Function.Injective pyramid ∧
      ∀ q : Icc (-1 : Fin 2 → ℝ) 1, pyramid q ∈ (𝓡∂ 3).boundary (EuclideanHalfSpace 3) ↔
        (q : Fin 2 → ℝ) ∈ frontier (Icc (-1 : Fin 2 → ℝ) 1) :=
  ⟨isPLMap_pyramid, injective_pyramid, pyramid_mem_boundary_iff⟩

/-- The pyramid is not the restriction of an affine map: piecewise-linear maps form a larger
class than affine maps. -/
theorem pyramid_not_restriction_of_affine :
    ¬ ∃ a : (Fin 2 → ℝ) →ᵃ[ℝ] EuclideanSpace ℝ (Fin 3),
      ∀ q : Icc (-1 : Fin 2 → ℝ) 1, (pyramid q).1 = a q.1 :=
  pyramid_not_affine

/-- The boundary of the cube, translated into the open half-space, is a piecewise-linear embedded
two-sphere that misses the boundary plane. -/
theorem isPLMap_cubeSphere_embedded :
    IsPLMap (𝓡∂ 3) cubeSphere ∧ Function.Injective cubeSphere ∧
      ∀ q, cubeSphere q ∉ (𝓡∂ 3).boundary (EuclideanHalfSpace 3) :=
  ⟨isPLMap_cubeSphere, injective_cubeSphere, cubeSphere_notMem_boundary⟩

/-- The parabolic trough `(x, y) ↦ (x², x, y)` is a continuous injective map of the square that
is not piecewise linear. -/
theorem not_isPLMap_parabola : ¬ IsPLMap (𝓡∂ 3) parabolaMap :=
  not_isPLMap_parabolaMap

/-- Continuity is part of the notion: the torn square is everywhere a selection among two affine
maps, and it is not piecewise linear. -/
theorem not_isPLMap_torn_square :
    (∀ p : Icc (-1 : Fin 2 → ℝ) 1, IsAffineSelectionAt
      (Subtype.val : Icc (-1 : Fin 2 → ℝ) 1 → Fin 2 → ℝ) (fun q => (𝓡∂ 3) (stepMap q)) p) ∧
      ¬ IsPLMap (𝓡∂ 3) stepMap :=
  ⟨isAffineSelectionAt_stepMap, not_isPLMap_stepMap⟩

end HalfSpace

section Punctured

/-- An essential sphere: the closed half-space with an interior point removed is an orientable
piecewise-linear 3-manifold whose second homotopy group is not trivial, and the boundary of a cube
around the removed point is an injective piecewise-linear map of the frontier of the cube into it
that is not null-homotopic. -/
theorem isPLMap_puncturedCubeSphere_essential :
    IsOrientableB (𝓡∂ 3) puncturedHalfSpace ∧
      (∃ x : puncturedHalfSpace, Nontrivial (HomotopyGroup.Pi 2 puncturedHalfSpace x)) ∧
      IsPLMap (𝓡∂ 3) puncturedCubeSphere ∧ Function.Injective puncturedCubeSphere ∧
      ¬ puncturedCubeSphere.Nullhomotopic :=
  ⟨isOrientable_puncturedHalfSpace, exists_nontrivial_pi_two_puncturedHalfSpace,
    isPLMap_puncturedCubeSphere, injective_puncturedCubeSphere,
    not_nullhomotopic_puncturedCubeSphere⟩

end Punctured

section Segment

/-- The absolute value on the segment `[-1, 1]` is piecewise linear, with two affine pieces, and
it is not the restriction of an affine function. -/
theorem isPLMap_abs :
    IsPLMap 𝓘(ℝ, ℝ) (fun t : Icc (-1 : ℝ) 1 => |(t : ℝ)|) ∧
      ¬ ∃ φ : ℝ →ᵃ[ℝ] ℝ, ∀ t : Icc (-1 : ℝ) 1, |(t : ℝ)| = φ t := by
  classical
  refine ⟨isPLMap_model_iff.mpr ⟨by fun_prop, fun p => ?_⟩, ?_⟩
  · refine ⟨univ, univ_mem, {AffineMap.id ℝ ℝ, -AffineMap.id ℝ ℝ}, fun y _ => ?_⟩
    rcases abs_cases (y : ℝ) with ⟨h, -⟩ | ⟨h, -⟩
    · exact ⟨AffineMap.id ℝ ℝ, by simp, by simp [h]⟩
    · exact ⟨-AffineMap.id ℝ ℝ, by simp, by simp [h]⟩
  · rintro ⟨φ, hφ⟩
    have h0 := hφ ⟨0, by norm_num, by norm_num⟩
    have h1 := hφ ⟨1, by norm_num, by norm_num⟩
    have hm := hφ ⟨-1, by norm_num, by norm_num⟩
    have := φ.apply_lineMap (-1 : ℝ) 1 (1 / 2 : ℝ)
    simp only [abs_zero, abs_one, abs_neg] at h0 h1 hm
    rw [← h1, ← hm] at this
    norm_num [AffineMap.lineMap_apply] at this
    rw [← h0] at this
    norm_num at this

/-- On a segment, a map to the line is piecewise linear exactly when it is continuous and affine
on the intervals of a finite subdivision: there is a finite set `T` of break points such that the
map is affine on every subinterval with no break point in its interior. -/
theorem isPLMap_segment_iff_exists_subdivision {a b : ℝ} (g : Icc a b → ℝ) :
    IsPLMap 𝓘(ℝ, ℝ) g ↔ Continuous g ∧ ∃ T : Finset ℝ, ∀ u v : Icc a b, u ≤ v →
      (∀ t ∈ T, t ∉ Ioo (u : ℝ) v) →
        ∃ φ : ℝ →ᵃ[ℝ] ℝ, ∀ y : Icc a b, u ≤ y → y ≤ v → g y = φ y := by
  rw [isPLMap_model_iff]
  refine and_congr_right fun hc => ⟨fun hsel => ?_, fun ⟨T, hT⟩ p => ?_⟩
  · exact exists_subdivision_of_isAffineSelectionAt hc fun p => by simpa using hsel p
  · simpa using isAffineSelectionAt_of_subdivision T hT p

/-- The step function on the segment `[-1, 1]`: `0` on the negative half, `1` elsewhere. -/
noncomputable def step (t : Icc (-1 : ℝ) 1) : ℝ :=
  if (t : ℝ) < 0 then 0 else 1

/-- The step function is everywhere a selection among two constant functions, but it is not
continuous, so it is not piecewise linear. -/
theorem not_isPLMap_step :
    (∀ p, IsAffineSelectionAt (Subtype.val : Icc (-1 : ℝ) 1 → ℝ) step p) ∧
      ¬ IsPLMap 𝓘(ℝ, ℝ) step := by
  classical
  refine ⟨fun p => ⟨univ, univ_mem, {AffineMap.const ℝ ℝ 0, AffineMap.const ℝ ℝ 1},
    fun y _ => ?_⟩, ?_⟩
  · by_cases hy : (y : ℝ) < 0
    · exact ⟨AffineMap.const ℝ ℝ 0, by simp, by simp [step, hy]⟩
    · exact ⟨AffineMap.const ℝ ℝ 1, by simp, by simp [step, hy]⟩
  rintro ⟨hc, -⟩
  have : PreconnectedSpace (Icc (-1 : ℝ) 1) := Subtype.preconnectedSpace isPreconnected_Icc
  have hm : step ⟨-1, by norm_num, by norm_num⟩ = 0 := by simp [step]
  have h1 : step ⟨1, by norm_num, by norm_num⟩ = 1 := by simp [step]
  have hmem : (1 / 2 : ℝ) ∈ Icc (step ⟨-1, by norm_num, by norm_num⟩)
      (step ⟨1, by norm_num, by norm_num⟩) := by
    rw [hm, h1]; constructor <;> norm_num
  obtain ⟨t, ht⟩ := intermediate_value_univ _ _ hc hmem
  unfold step at ht
  split_ifs at ht <;> norm_num at ht

end Segment

end MapSanity

end PL
