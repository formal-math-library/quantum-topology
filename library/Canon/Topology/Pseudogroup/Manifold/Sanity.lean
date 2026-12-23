import Canon.Topology.Pseudogroup.Manifold
import Canon.Topology.Pseudogroup.Sanity
import Canon.Geometry.Manifold.GeometricStructure.GManifold
import Canon.Lemmas.TopManifold.NonManifolds
import Mathlib.Geometry.Manifold.Instances.Sphere

/-!
# Tests for manifolds modelled on a pseudogroup

Compatibility of atlases is an equivalence relation, so two atlases define the same structure
exactly when their union is an atlas; the dictionary with Mathlib's charted spaces with a
structure groupoid and with `GManifold`; Euclidean spaces and spheres as smooth manifolds; two
different `C^1` structures on the real line, which are one piecewise-linear structure; and
locally Euclidean spaces that are not manifolds.
-/

namespace Topology.PseudogroupManifoldSanity

open Set OpenPartialHomeomorph _root_.Topology.Pseudogroup Topology.PseudogroupSanity

variable {H : Type*} [TopologicalSpace H] {X : Type*} [TopologicalSpace X]

/-! ### Compatibility of atlases -/

/-- The domains of the charts of an atlas cover the space. -/
theorem Atlas.cover {G : Pseudogroup H} (A : G.Atlas X) (x : X) : ∃ φ ∈ A.charts, x ∈ φ.source :=
  A.2.1 x

/-- The transition map between two charts of an atlas belongs to the pseudogroup. -/
theorem Atlas.compatible {G : Pseudogroup H} (A : G.Atlas X) {φ ψ : OpenPartialHomeomorph X H}
    (hφ : φ ∈ A.charts) (hψ : ψ ∈ A.charts) : φ.symm.trans ψ ∈ G :=
  A.2.2 φ hφ ψ hψ

/-- Every point has a neighbourhood that is the domain of a chart of the atlas, so a space with
an atlas is locally homeomorphic to the model space. -/
theorem Atlas.exists_source_mem_nhds {G : Pseudogroup H} (A : G.Atlas X) (x : X) :
    ∃ φ ∈ A.charts, φ.source ∈ 𝓝 x :=
  (Atlas.cover A x).imp fun φ h => ⟨h.1, φ.open_source.mem_nhds h.2⟩

/-- An atlas is compatible with itself. -/
theorem Atlas.compatible_refl {G : Pseudogroup H} (A : G.Atlas X) : A.Compatible A :=
  fun _ hφ _ hψ => Atlas.compatible A (by simpa using hφ) (by simpa using hψ)

/-- Compatibility of atlases is symmetric. -/
theorem Atlas.Compatible.symm {G : Pseudogroup H} {A B : G.Atlas X} (h : A.Compatible B) :
    B.Compatible A :=
  fun φ hφ ψ hψ => h φ (Or.symm hφ) ψ (Or.symm hψ)

/-- If the atlas `B` is compatible with the atlases `A` and `C`, then the transition map from a
chart of `A` to a chart of `C` belongs to the pseudogroup: near every point it is the composite
of the transition maps through a chart of `B`. -/
theorem Atlas.Compatible.symm_trans_mem {G : Pseudogroup H} {A B C : G.Atlas X}
    (hAB : A.Compatible B) (hBC : B.Compatible C) {φ ψ : OpenPartialHomeomorph X H}
    (hφ : φ ∈ A.charts) (hψ : ψ ∈ C.charts) : φ.symm.trans ψ ∈ G := by
  refine mem_of_forall_exists_restr_mem G _ fun x hx => ?_
  obtain ⟨f, hf, hxf⟩ := Atlas.cover B (φ.symm x)
  let s := φ.target ∩ φ.symm ⁻¹' f.source
  have hs : IsOpen s := φ.isOpen_inter_preimage_symm f.open_source
  have xs : x ∈ s := ⟨hx.1, hxf⟩
  refine ⟨s, hs, xs, ?_⟩
  have hA : φ.symm.trans f ∈ G := hAB φ (Or.inl hφ) f (Or.inr hf)
  have hB : f.symm.trans ψ ∈ G := hBC f (Or.inl hf) ψ (Or.inr hψ)
  have hC : (φ.symm.trans f).trans (f.symm.trans ψ) ∈ G := G.comp _ hB _ hA
  have hD : (φ.symm.trans f).trans (f.symm.trans ψ) ≈ (φ.symm.trans ψ).restr s := calc
    (φ.symm.trans f).trans (f.symm.trans ψ) = φ.symm.trans ((f.trans f.symm).trans ψ) := by
      simp only [trans_assoc]
    _ ≈ φ.symm.trans ((ofSet f.source f.open_source).trans ψ) :=
      EqOnSource.trans' (refl _) (EqOnSource.trans' (self_trans_symm _) (refl _))
    _ ≈ (φ.symm.trans (ofSet f.source f.open_source)).trans ψ := by rw [trans_assoc]
    _ ≈ (φ.symm.restr s).trans ψ := by rw [trans_of_set']; apply refl
    _ ≈ (φ.symm.trans ψ).restr s := by rw [restr_trans]
  exact G.eqOnSource _ hC _ (Setoid.symm hD)

/-- Compatibility of atlases is transitive. -/
theorem Atlas.Compatible.trans {G : Pseudogroup H} {A B C : G.Atlas X} (hAB : A.Compatible B)
    (hBC : B.Compatible C) : A.Compatible C := by
  rintro φ (hφ | hφ) ψ (hψ | hψ)
  · exact Atlas.compatible A hφ hψ
  · exact Atlas.Compatible.symm_trans_mem hAB hBC hφ hψ
  · have h := Atlas.Compatible.symm_trans_mem hAB hBC hψ hφ
    exact G.eqOnSource _ (G.symm _ h) _ (Setoid.refl _)
  · exact Atlas.compatible C hφ hψ

/-- Compatibility is an equivalence relation on the atlases of a space. -/
theorem Atlas.compatible_equivalence (G : Pseudogroup H) (X : Type*) [TopologicalSpace X] :
    Equivalence (Atlas.Compatible (G := G) (X := X)) :=
  ⟨Atlas.compatible_refl, Atlas.Compatible.symm, Atlas.Compatible.trans⟩

/-- Two atlases define the same structure exactly when their union is an atlas. -/
theorem Atlas.toManifold_eq_iff {G : Pseudogroup H} [T2Space X] [SecondCountableTopology X]
    (A B : G.Atlas X) : A.toManifold = B.toManifold ↔ A.Compatible B := by
  constructor
  · intro h
    have h1 : Quot.mk Atlas.Compatible A = Quot.mk Atlas.Compatible B :=
      congrArg Manifold.atlasClass h
    exact (Atlas.compatible_equivalence G X).eqvGen_iff.1 (Quot.eqvGen_exact h1)
  · intro h
    show Manifold.mk _ _ _ = Manifold.mk _ _ _
    rw [Quot.sound h]

/-- Every structure comes from an atlas. -/
theorem Manifold.exists_eq_toManifold {G : Pseudogroup H} (M : G.Manifold X) :
    ∃ (_ : T2Space X) (_ : SecondCountableTopology X) (A : G.Atlas X), M = A.toManifold := by
  obtain ⟨h1, h2, q⟩ := M
  obtain ⟨A, rfl⟩ := Quot.exists_rep q
  exact ⟨h1, h2, A, rfl⟩

/-! ### The dictionary with Mathlib's charted spaces -/

/-- The atlas of a charted space of Mathlib whose transition maps lie in a structure groupoid
closed under restriction is an atlas for the pseudogroup of the groupoid. -/
def ofChartedSpace (G₀ : StructureGroupoid H) [ClosedUnderRestriction G₀] (X : Type*)
    [TopologicalSpace X] [ChartedSpace H X] [HasGroupoid X G₀] :
    (ofStructureGroupoid G₀).Atlas X :=
  ⟨atlas H X, fun x => ⟨chartAt H x, chart_mem_atlas H x, mem_chart_source H x⟩,
    fun _ hφ _ hψ => HasGroupoid.compatible hφ hψ⟩

/-- The maximal atlas of a charted space of Mathlib is an atlas. -/
def ofMaximalAtlas (G₀ : StructureGroupoid H) [ClosedUnderRestriction G₀] (X : Type*)
    [TopologicalSpace X] [ChartedSpace H X] [HasGroupoid X G₀] :
    (ofStructureGroupoid G₀).Atlas X :=
  ⟨G₀.maximalAtlas X, fun x => ⟨chartAt H x, G₀.chart_mem_maximalAtlas x, mem_chart_source H x⟩,
    fun _ hφ _ hψ => G₀.compatible_of_mem_maximalAtlas hφ hψ⟩

/-- The atlas of a charted space and its maximal atlas define the same structure. -/
theorem ofChartedSpace_compatible_ofMaximalAtlas (G₀ : StructureGroupoid H)
    [ClosedUnderRestriction G₀] (X : Type*) [TopologicalSpace X] [ChartedSpace H X]
    [HasGroupoid X G₀] : (ofChartedSpace G₀ X).Compatible (ofMaximalAtlas G₀ X) :=
  fun _ hφ _ hψ => G₀.compatible_of_mem_maximalAtlas (hφ.elim (G₀.subset_maximalAtlas ·) id)
    (hψ.elim (G₀.subset_maximalAtlas ·) id)

/-- An atlas for a pseudogroup that contains the identity makes the space a charted space of
Mathlib with the same charts, whose transition maps lie in the structure groupoid of the
pseudogroup; a chart is chosen at every point. -/
theorem Atlas.exists_chartedSpace {G : Pseudogroup H} (A : G.Atlas X)
    (h : OpenPartialHomeomorph.refl H ∈ G) :
    ∃ c : ChartedSpace H X, c.atlas = A.charts ∧
      @HasGroupoid H _ X _ c (toStructureGroupoid G h) := by
  let c : ChartedSpace H X :=
    { atlas := A.charts
      chartAt := fun x => (Atlas.cover A x).choose
      mem_chart_source := fun x => (Atlas.cover A x).choose_spec.2
      chart_mem_atlas := fun x => (Atlas.cover A x).choose_spec.1 }
  exact ⟨c, rfl, @HasGroupoid.mk H _ X _ c _ fun he he' => Atlas.compatible A he he'⟩

/-! ### Examples -/

/-- A second countable real normed space is a `C^n` manifold modelled on itself, with the
identity as only chart. -/
noncomputable def modelSpace (n : WithTop ℕ∞) (E : Type*) [NormedAddCommGroup E]
    [NormedSpace ℝ E] [SecondCountableTopology E] : (contDiff n E).Manifold E :=
  (ofChartedSpace (contDiffGroupoid n (modelWithCornersSelf ℝ E)) E).toManifold

/-- The unit sphere of `ℝⁿ⁺¹` is an analytic manifold modelled on `ℝⁿ`, with the
stereographic projections as charts. -/
noncomputable def unitSphere (n : ℕ) :
    (contDiff ⊤ (EuclideanSpace ℝ (Fin n))).Manifold
      (Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) :=
  (ofChartedSpace (contDiffGroupoid ⊤ (modelWithCornersSelf ℝ (EuclideanSpace ℝ (Fin n))))
    (Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1)).toManifold

/-- The atlas with a single chart defined on the whole space. -/
def singleChart (G : Pseudogroup H) (h : OpenPartialHomeomorph.refl H ∈ G) (f : X ≃ₜ H) :
    G.Atlas X :=
  ⟨{f.toOpenPartialHomeomorph}, fun x => ⟨_, rfl, mem_univ x⟩, fun φ hφ ψ hψ => by
    rw [mem_singleton_iff.1 hφ, mem_singleton_iff.1 hψ, ← Homeomorph.symm_toOpenPartialHomeomorph,
      ← Homeomorph.trans_toOpenPartialHomeomorph, Homeomorph.symm_trans_self,
      Homeomorph.refl_toOpenPartialHomeomorph]
    exact h⟩

/-- Two atlases with a single global chart are compatible exactly when the change of chart
belongs to the pseudogroup. -/
theorem singleChart_compatible_iff (G : Pseudogroup H) (h : OpenPartialHomeomorph.refl H ∈ G)
    (f f' : X ≃ₜ H) :
    (singleChart G h f).Compatible (singleChart G h f') ↔
      (f.symm.trans f').toOpenPartialHomeomorph ∈ G := by
  have key : ∀ e e' : X ≃ₜ H, e.toOpenPartialHomeomorph.symm.trans e'.toOpenPartialHomeomorph =
      (e.symm.trans e').toOpenPartialHomeomorph := fun e e' => by
    rw [← Homeomorph.symm_toOpenPartialHomeomorph, ← Homeomorph.trans_toOpenPartialHomeomorph]
  constructor
  · intro hc
    rw [← key]
    exact hc _ (Or.inl rfl) _ (Or.inr rfl)
  · intro hc
    have hc' : (f'.symm.trans f).toOpenPartialHomeomorph ∈ G := by
      have := G.symm _ hc
      rwa [← Homeomorph.symm_toOpenPartialHomeomorph] at this
    rintro φ (hφ | hφ) ψ (hψ | hψ)
    · exact Atlas.compatible (singleChart G h f) hφ hψ
    · rw [mem_singleton_iff.1 hφ, mem_singleton_iff.1 hψ, key]; exact hc
    · rw [mem_singleton_iff.1 hφ, mem_singleton_iff.1 hψ, key]; exact hc'
    · exact Atlas.compatible (singleChart G h f') hφ hψ

/-- The identity of the real line is a local `C^1` diffeomorphism. -/
theorem refl_mem_contDiff : OpenPartialHomeomorph.refl ℝ ∈ contDiff 1 ℝ :=
  refl_mem_ofStructureGroupoid _

/-- The identity of the real line is a local piecewise-linear homeomorphism. -/
theorem refl_mem_piecewiseLinear : OpenPartialHomeomorph.refl ℝ ∈ piecewiseLinear ℝ :=
  refl_mem_ofStructureGroupoid _

/-- The identity chart and the chart with a corner define two different `C^1` manifold
structures on the real line: the change of chart is not differentiable at the origin. -/
theorem singleChart_refl_ne_singleChart_kink :
    (singleChart (contDiff 1 ℝ) refl_mem_contDiff (Homeomorph.refl ℝ)).toManifold ≠
      (singleChart (contDiff 1 ℝ) refl_mem_contDiff kink).toManifold := fun h =>
  kink_not_mem_contDiff
    ((singleChart_compatible_iff _ _ _ _).1 ((Atlas.toManifold_eq_iff _ _).1 h))

/-- The same two charts define one piecewise-linear manifold structure on the real line. -/
theorem singleChart_refl_eq_singleChart_kink :
    (singleChart (piecewiseLinear ℝ) refl_mem_piecewiseLinear (Homeomorph.refl ℝ)).toManifold =
      (singleChart (piecewiseLinear ℝ) refl_mem_piecewiseLinear kink).toManifold :=
  (Atlas.toManifold_eq_iff _ _).2
    ((singleChart_compatible_iff _ _ _ _).2 kink_mem_piecewiseLinear)

/-- The identity chart and the chart with a corner together are not the charts of a `C^1`
atlas of the real line. -/
theorem not_exists_charts_eq_refl_kink_contDiff :
    ¬ ∃ A : (contDiff 1 ℝ).Atlas ℝ, A.charts =
      {(Homeomorph.refl ℝ).toOpenPartialHomeomorph, kink.toOpenPartialHomeomorph} := by
  rintro ⟨A, hA⟩
  have h := Atlas.compatible A (φ := (Homeomorph.refl ℝ).toOpenPartialHomeomorph)
    (ψ := kink.toOpenPartialHomeomorph) (by simp [hA]) (by simp [hA])
  rw [Homeomorph.refl_toOpenPartialHomeomorph, OpenPartialHomeomorph.refl_symm,
    OpenPartialHomeomorph.refl_trans] at h
  exact kink_not_mem_contDiff h

/-- The same two charts are the charts of a piecewise-linear atlas of the real line. -/
theorem exists_charts_eq_refl_kink_piecewiseLinear :
    ∃ A : (piecewiseLinear ℝ).Atlas ℝ, A.charts =
      {(Homeomorph.refl ℝ).toOpenPartialHomeomorph, kink.toOpenPartialHomeomorph} := by
  have key : ∀ e e' : ℝ ≃ₜ ℝ, e.toOpenPartialHomeomorph.symm.trans e'.toOpenPartialHomeomorph =
      (e.symm.trans e').toOpenPartialHomeomorph := fun e e' => by
    rw [← Homeomorph.symm_toOpenPartialHomeomorph, ← Homeomorph.trans_toOpenPartialHomeomorph]
  have h1 : (Homeomorph.refl ℝ).toOpenPartialHomeomorph ∈ piecewiseLinear ℝ := by
    rw [Homeomorph.refl_toOpenPartialHomeomorph]; exact refl_mem_piecewiseLinear
  have h2 : kink.symm.toOpenPartialHomeomorph ∈ piecewiseLinear ℝ := by
    rw [Homeomorph.symm_toOpenPartialHomeomorph]
    exact (piecewiseLinear ℝ).symm _ kink_mem_piecewiseLinear
  refine ⟨⟨_, fun x => ⟨_, Or.inl rfl, mem_univ x⟩, ?_⟩, rfl⟩
  rintro φ (rfl | rfl) ψ (rfl | rfl) <;> rw [key]
  · simpa using h1
  · simpa using kink_mem_piecewiseLinear
  · simpa using h2
  · simpa using h1

/-! ### The structure `GManifold`

`GManifold G X` records a Hausdorff space with one atlas for a set `G` of homeomorphisms between
open subsets. For the members of a pseudogroup it has the same atlases as the present notion;
it does not ask for a countable basis and does not identify compatible atlases. -/

/-- An atlas on a Hausdorff space is a `GManifold` for the members of the pseudogroup. -/
def Atlas.toGManifold {G : Pseudogroup H} [T2Space X] (A : G.Atlas X) : GManifold G.members X where
  atlas := A.charts
  t2Space := inferInstance
  cover := Atlas.cover A
  compatible _ hφ _ hψ := ⟨_, Atlas.compatible A hφ hψ, Setoid.refl _⟩

/-- A `GManifold` for the members of a pseudogroup is an atlas. -/
def Atlas.ofGManifold {G : Pseudogroup H} (N : GManifold G.members X) : G.Atlas X :=
  ⟨N.atlas, N.cover, fun φ hφ ψ hψ => by
    obtain ⟨g, hg, h⟩ := N.compatible φ hφ ψ hψ
    exact G.eqOnSource g hg _ h⟩

/-- Passing from an atlas to a `GManifold` and back gives the atlas again. -/
theorem Atlas.ofGManifold_toGManifold {G : Pseudogroup H} [T2Space X] (A : G.Atlas X) :
    Atlas.ofGManifold (Atlas.toGManifold A) = A :=
  rfl

/-- Passing from a `GManifold` to an atlas and back keeps the charts. -/
theorem Atlas.atlas_toGManifold_ofGManifold {G : Pseudogroup H} [T2Space X]
    (N : GManifold G.members X) : (Atlas.toGManifold (Atlas.ofGManifold N)).atlas = N.atlas :=
  rfl

/-- Every structure is the class of the atlas of a `GManifold`. -/
theorem Manifold.exists_gManifold {G : Pseudogroup H} (M : G.Manifold X) :
    ∃ N : GManifold G.members X, M.atlasClass = Quot.mk _ (Atlas.ofGManifold N) := by
  obtain ⟨h1, h2, q⟩ := M
  obtain ⟨A, rfl⟩ := Quot.exists_rep q
  exact ⟨Atlas.toGManifold A, rfl⟩

/-- On a second countable space every `GManifold` for the members of a pseudogroup gives a
structure, the class of its atlas. -/
theorem GManifold.exists_manifold {G : Pseudogroup H} [SecondCountableTopology X]
    (N : GManifold G.members X) :
    ∃ M : G.Manifold X, M.atlasClass = Quot.mk _ (Atlas.ofGManifold N) :=
  ⟨⟨N.t2Space, inferInstance, Quot.mk _ (Atlas.ofGManifold N)⟩, rfl⟩

/-! ### Spaces that are not manifolds -/

/-- The line with two origins has an atlas of charts in `ℝ¹` for the pseudogroup of all
homeomorphisms between open subsets. -/
theorem nonempty_atlas_lineWithTwoOrigins :
    Nonempty ((allHomeomorphs (EuclideanSpace ℝ (Fin 1))).Atlas (DoubledPoint ℝ 0)) :=
  ⟨⟨univ, fun p => (exists_chart_lineWithTwoOrigins p).imp fun _ h => ⟨mem_univ _, h⟩,
    fun _ _ _ _ => mem_univ _⟩⟩

/-- The line with two origins is not a manifold for any pseudogroup on `ℝ¹`: it is not
Hausdorff. -/
theorem isEmpty_manifold_lineWithTwoOrigins (G : Pseudogroup (EuclideanSpace ℝ (Fin 1))) :
    IsEmpty (G.Manifold (DoubledPoint ℝ 0)) :=
  ⟨fun M => not_t2Space_lineWithTwoOrigins M.t2Space⟩

/-- The disjoint union of uncountably many real lines has an atlas of charts in `ℝ¹` for the
pseudogroup of all homeomorphisms between open subsets. -/
theorem nonempty_atlas_sigma :
    Nonempty ((allHomeomorphs (EuclideanSpace ℝ (Fin 1))).Atlas (Σ _ : ℝ, ℝ)) :=
  ⟨⟨univ, fun p => (Sigma.exists_chart Real.exists_chart_euclideanSpace p).imp
      fun _ h => ⟨mem_univ _, h⟩,
    fun _ _ _ _ => mem_univ _⟩⟩

/-- The disjoint union of uncountably many real lines is not a manifold for any pseudogroup on
`ℝ¹`: it is not second countable. -/
theorem isEmpty_manifold_sigma (G : Pseudogroup (EuclideanSpace ℝ (Fin 1))) :
    IsEmpty (G.Manifold (Σ _ : ℝ, ℝ)) :=
  ⟨fun M => not_secondCountableTopology_sigma M.secondCountableTopology⟩

/-- A nonempty space has no atlas of charts in the empty space. -/
theorem isEmpty_atlas_of_isEmpty [IsEmpty H] [Nonempty X] (G : Pseudogroup H) :
    IsEmpty (G.Atlas X) :=
  ⟨fun A => by
    obtain ⟨x⟩ := ‹Nonempty X›
    obtain ⟨φ, -, -⟩ := Atlas.cover A x
    exact isEmptyElim (φ x)⟩

/-- A nonempty space is not a manifold modelled on the empty space: every point of a manifold
lies in the domain of a chart. -/
theorem isEmpty_manifold_of_isEmpty [IsEmpty H] [Nonempty X] (G : Pseudogroup H) :
    IsEmpty (G.Manifold X) :=
  ⟨fun M => (isEmpty_atlas_of_isEmpty G).elim (Quot.exists_rep M.atlasClass).choose⟩

end Topology.PseudogroupManifoldSanity
