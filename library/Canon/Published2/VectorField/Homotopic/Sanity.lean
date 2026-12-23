/-
Tests for homotopies of vector fields.
-/
import Canon.EulerStructure.RelativeVectorField
import Canon.Lemmas.Links2.VectorField.Outside
import Canon.Published2.VectorField.Homotopic
import Mathlib.Analysis.Normed.Module.Connected

/-!
# Tests for homotopies of vector fields

* A vector field is homotopic to itself on `A` exactly when it is continuous and has no zeros on
  `A`; the relation is symmetric and transitive.
* On a manifold without boundary, two vector fields are homologous in the sense of Turaev exactly
  when they are homotopic on the punctured component of every point.
* Being homotopic outside `∅` is being homotopic on the whole manifold; in a normed space, being
  homotopic outside a closed subset `Z` is being homotopic on its complement.
* On a non-empty subset of a normed space, two constant fields are homotopic exactly when their
  values are joined by a path that avoids the origin; so `1` and `-1` are not homotopic on any
  non-empty subset of the line, and in a space of larger dimension all constant fields without zeros
  are homotopic.
* On the line, the vector field `x ↦ x ^ 2` is homotopic to the constant field `1` outside `{0}`,
  but not outside a subset that does not contain `0`.
-/

namespace Published2.VectorField.HomotopicSanity

open scoped Manifold
open Set

section General

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M]

/-- A vector field is homotopic to itself on `A` exactly when it is continuous and has no zeros on
`A`. -/
theorem homotopicOn_self_iff (A : Set M) (u : ∀ x : M, TangentSpace I x) :
    HomotopicOn I A u u ↔
      ContinuousOn (fun x => (⟨x, u x⟩ : TangentBundle I M)) A ∧ ∀ x ∈ A, u x ≠ 0 := by
  constructor
  · rintro ⟨F, h1, h2, h3⟩
    have h0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
    refine ⟨?_, fun x hx => (h3 x hx).1 ▸ h2 0 h0 x hx⟩
    refine (h1.comp (f := fun x : M => ((0 : ℝ), x)) (by fun_prop) fun x hx => ⟨h0, hx⟩).congr ?_
    intro x hx
    exact congrArg (Bundle.TotalSpace.mk x) (h3 x hx).1.symm
  · rintro ⟨h1, h2⟩
    exact ⟨fun _ => u, h1.comp continuous_snd.continuousOn fun p hp => hp.2, fun _ _ => h2,
      fun _ _ => ⟨rfl, rfl⟩⟩

/-- Being homotopic on `A` is symmetric. -/
theorem homotopicOn_symm {A : Set M} {u v : ∀ x : M, TangentSpace I x} (h : HomotopicOn I A u v) :
    HomotopicOn I A v u :=
  exists_homotopy_symm h

/-- Being homotopic on `A` is transitive. -/
theorem homotopicOn_trans {A : Set M} {u v w : ∀ x : M, TangentSpace I x}
    (h : HomotopicOn I A u v) (h' : HomotopicOn I A v w) : HomotopicOn I A u w :=
  exists_homotopy_trans h h'

/-- On a manifold without boundary, two vector fields are homologous in the sense of Turaev exactly
when, for every point `x`, they are homotopic on the component of `x` with `x` removed. -/
theorem homologous_iff [BoundarylessManifold I M] (u v : ∀ x : M, TangentSpace I x) :
    SmoothEulerStructure.Homologous I u v ↔
      ∀ x : M, HomotopicOn I (connectedComponent x \ {x}) u v := by
  refine forall_congr' fun x => exists_congr fun F => and_congr_right fun _ =>
    and_congr_left fun _ => forall₂_congr fun t _ => forall₂_congr fun y _ =>
      ⟨fun h => h.1, fun h => ⟨h, fun hy => ?_⟩⟩
  rw [ModelWithCorners.Boundaryless.boundary_eq_empty] at hy
  exact absurd hy (notMem_empty y)

/-- Being homotopic through vector fields without zeros outside `∅` is being homotopic on the whole
manifold. -/
theorem homotopicOutside_empty_iff (u v : ∀ x : M, TangentSpace I x) :
    HomotopicOutside I ∅ u v ↔ HomotopicOn I univ u v := by
  refine exists_congr fun F => and_congr_right fun _ => and_congr ?_ ?_
  · exact forall₂_congr fun t _ => forall_congr' fun x =>
      ⟨fun h _ h0 => h h0, fun h h0 => h trivial h0⟩
  · exact ⟨fun h x _ => ⟨congrFun h.1 x, congrFun h.2 x⟩,
      fun h => ⟨funext fun x => (h x trivial).1, funext fun x => (h x trivial).2⟩⟩

/-- Two vector fields that are homotopic through vector fields without zeros outside `Z` are
homotopic on the complement of `Z`. -/
theorem homotopicOn_compl {Z : Set M} {u v : ∀ x : M, TangentSpace I x}
    (h : HomotopicOutside I Z u v) : HomotopicOn I Zᶜ u v := by
  obtain ⟨F, h1, h2, rfl, rfl⟩ := h
  exact ⟨F, h1.mono (prod_mono_right (subset_univ _)), fun t ht x hx h0 => hx (h2 t ht x h0),
    fun _ _ => ⟨rfl, rfl⟩⟩

end General

section NormedSpace

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- In a normed space, two continuous vector fields are homotopic through vector fields without
zeros outside a closed subset exactly when they are homotopic on its complement. -/
theorem homotopicOutside_iff_of_isClosed {Z : Set E} (hZ : IsClosed Z) {u v : E → E}
    (hu : Continuous u) (hv : Continuous v) :
    HomotopicOutside 𝓘(ℝ, E) Z u v ↔ HomotopicOn 𝓘(ℝ, E) Zᶜ u v :=
  ⟨homotopicOn_compl, fun h => h.homotopicOutside hZ hu hv⟩

/-- On a non-empty subset of a normed space, two constant vector fields are homotopic exactly when
their values are joined by a path that avoids the origin. -/
theorem homotopicOn_const_iff {A : Set E} (hA : A.Nonempty) (v w : E) :
    HomotopicOn 𝓘(ℝ, E) A (fun _ => v) (fun _ => w) ↔ JoinedIn ({0}ᶜ : Set E) v w := by
  constructor
  · rintro ⟨F, h1, h2, h3⟩
    obtain ⟨x, hx⟩ := hA
    have h1' := (Manifold.continuousOn_tangent_modelSpace_iff.1 h1).2
    have h : ContinuousOn (fun t : ℝ => (F t x : E)) (Icc 0 1) :=
      h1'.comp (f := fun t : ℝ => (t, x)) (by fun_prop) fun t ht => ⟨ht, hx⟩
    exact JoinedIn.ofLine h (h3 x hx).1 (h3 x hx).2 (by
      rintro _ ⟨t, ht, rfl⟩
      exact h2 t ht x hx)
  · rintro ⟨γ, hγ⟩
    refine ⟨fun t _ => γ.extend t, Manifold.continuousOn_tangent_modelSpace_iff.2
      ⟨by fun_prop, (γ.continuous_extend.comp continuous_fst).continuousOn⟩, fun t ht x _ => ?_,
      fun _ _ => ⟨γ.extend_zero, γ.extend_one⟩⟩
    show γ.extend t ≠ 0
    rw [γ.extend_apply ht]
    exact hγ _

/-- On a non-empty subset of the line, the constant vector fields `1` and `-1` are not homotopic. -/
theorem not_homotopicOn_real {A : Set ℝ} (hA : A.Nonempty) :
    ¬ HomotopicOn 𝓘(ℝ, ℝ) A (fun _ => (1 : ℝ)) (fun _ => (-1 : ℝ)) := by
  rw [homotopicOn_const_iff hA]
  rintro ⟨γ, hγ⟩
  obtain ⟨t, ht⟩ := mem_range_of_exists_le_of_exists_ge γ.continuous
    ⟨1, by rw [γ.target]; norm_num⟩ ⟨0, by rw [γ.source]; norm_num⟩ (c := (0 : ℝ))
  exact hγ t ht

/-- On every subset of a normed space of dimension at least two, any two constant vector fields
without zeros are homotopic. -/
theorem homotopicOn_const_of_one_lt_rank (h : 1 < Module.rank ℝ E) (A : Set E) {v w : E}
    (hv : v ≠ 0) (hw : w ≠ 0) : HomotopicOn 𝓘(ℝ, E) A (fun _ => v) (fun _ => w) := by
  obtain ⟨F, h1, h2, h3⟩ := (homotopicOn_const_iff univ_nonempty v w).2
    ((isPathConnected_compl_singleton_of_one_lt_rank h 0).joinedIn v hv w hw)
  exact ⟨F, h1.mono (prod_mono_right (subset_univ _)), fun t ht x _ => h2 t ht x trivial,
    fun x _ => h3 x trivial⟩

/-- On the line, the vector field `x ↦ x ^ 2` is homotopic to the constant vector field `1` through
vector fields without zeros outside `Z` exactly when `0` lies in `Z`. -/
theorem homotopicOutside_sq_one_iff (Z : Set ℝ) :
    HomotopicOutside 𝓘(ℝ, ℝ) Z (fun x : ℝ => (x ^ 2 : ℝ)) (fun _ => (1 : ℝ)) ↔ (0 : ℝ) ∈ Z := by
  have key (t x : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) (h0 : (1 - t) * x ^ 2 + t = 0) : x = 0 := by
    have h1 : 0 ≤ (1 - t) * x ^ 2 := mul_nonneg (by linarith [ht.2]) (sq_nonneg x)
    obtain rfl : t = 0 := by linarith [ht.1]
    simpa using h0
  constructor
  · rintro ⟨F, -, h2, h3, -⟩
    refine h2 0 ⟨le_rfl, zero_le_one⟩ 0 ?_
    rw [h3]
    exact (by norm_num : (0 : ℝ) ^ 2 = 0)
  · intro hZ
    refine ⟨fun t x => ((1 - t) * x ^ 2 + t : ℝ), Manifold.continuousOn_tangent_modelSpace_iff.2
      ⟨by fun_prop, by fun_prop⟩, fun t ht x h0 => key t x ht h0 ▸ hZ, funext fun x => ?_,
      funext fun x => ?_⟩
    · exact (by ring : (1 - (0 : ℝ)) * x ^ 2 + 0 = x ^ 2)
    · exact (by ring : (1 - (1 : ℝ)) * x ^ 2 + 1 = 1)

end NormedSpace

end Published2.VectorField.HomotopicSanity
