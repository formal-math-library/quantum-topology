import Canon.Geometry.Manifold.Analytic.GeometricCategory
import Mathlib.Geometry.Manifold.ContMDiff.Basic

universe u

open scoped Manifold ContDiff
open TopologicalSpace Set

noncomputable section

namespace RT.Witnesses.Geometry.Manifold.Analytic.GeometricCategory

variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type u} [TopologicalSpace H] (I : ModelWithCorners ℝ E H) [I.Boundaryless]
  {M : Type u} [TopologicalSpace M] [T2Space M] [ChartedSpace H M] [IsManifold I ω M]

/-- The whole manifold `M` is a proper analytic image in `univ` (of the identity).
Catalogue: rt-def-subanalytic-category. -/
theorem isProperAnalyticImageIn_univ_univ : IsProperAnalyticImageIn I univ (univ : Set M) :=
  ⟨E, H, M, inferInstance, inferInstance, inferInstance, inferInstance, I, inferInstance,
    inferInstance, inferInstance, inferInstance, inferInstance, id, fun _ => trivial,
    contMDiff_id, (Homeomorph.Set.univ M).symm.isProperMap, range_id⟩

/-- The empty set is a proper analytic image in `univ`: of the inclusion of the empty open
submanifold `⊥`. Catalogue: rt-def-subanalytic-category. -/
theorem isProperAnalyticImageIn_univ_empty : IsProperAnalyticImageIn I univ (∅ : Set M) := by
  have hE : IsEmpty (⊥ : Opens M) := ⟨fun x => x.2⟩
  refine ⟨E, H, (⊥ : Opens M), inferInstance, inferInstance, inferInstance, inferInstance, I,
    inferInstance, inferInstance, inferInstance, inferInstance, inferInstance, Subtype.val,
    fun _ => trivial, contMDiff_subtype_val, ?_, ?_⟩
  · exact isProperMap_iff_isClosedMap_and_compact_fibers.2 ⟨continuous_of_discreteTopology,
      fun s _ => by rw [image_eq_empty.2 (eq_empty_of_isEmpty s)]; exact isClosed_empty,
      fun y => by rw [eq_empty_of_isEmpty (_ ⁻¹' {y})]; exact isCompact_empty⟩
  · exact range_eq_empty _

/-- Axiom (1) for the subanalytic category: `M ∈ Can(M)`, since `M ∩ M = M ∖ ∅` globally.
Catalogue: rt-def-subanalytic-category. -/
theorem univ_mem_subanalyticSetSystem : (univ : Set M) ∈ subanalyticSetSystem I M := by
  intro p
  refine ⟨univ, isOpen_univ, trivial, 1, fun _ => univ, fun _ => ∅,
    fun _ => isProperAnalyticImageIn_univ_univ I, fun _ => isProperAnalyticImageIn_univ_empty I,
    ?_⟩
  simp only [inter_univ, sdiff_empty, iUnion_const]

/-- A set system satisfying the closure axioms (1)–(4) of an analytic-geometric category (all but
the finiteness condition (5)). Catalogue: rt-def-analytic-geometric-category. -/
structure ClosedSystem (S : AnalyticManifoldSetSystem.{u}) : Prop where
  univ_mem : ∀ {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {H : Type u} [TopologicalSpace H] (I : ModelWithCorners ℝ E H) [I.Boundaryless]
    (M : Type u) [TopologicalSpace M] [T2Space M] [ChartedSpace H M] [IsManifold I ω M],
    (univ : Set M) ∈ S I M
  compl_mem : ∀ {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {H : Type u} [TopologicalSpace H] (I : ModelWithCorners ℝ E H) [I.Boundaryless]
    {M : Type u} [TopologicalSpace M] [T2Space M] [ChartedSpace H M] [IsManifold I ω M],
    ∀ A ∈ S I M, Aᶜ ∈ S I M
  union_mem : ∀ {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {H : Type u} [TopologicalSpace H] (I : ModelWithCorners ℝ E H) [I.Boundaryless]
    {M : Type u} [TopologicalSpace M] [T2Space M] [ChartedSpace H M] [IsManifold I ω M],
    ∀ A ∈ S I M, ∀ B ∈ S I M, A ∪ B ∈ S I M
  prod_univ_mem : ∀ {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {H : Type u} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
    [I.Boundaryless] {M : Type u} [TopologicalSpace M] [T2Space M] [ChartedSpace H M]
    [IsManifold I ω M], ∀ A ∈ S I M, A ×ˢ (univ : Set ℝ) ∈ S (I.prod 𝓘(ℝ, ℝ)) (M × ℝ)
  image_mem : ∀ {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {H : Type u} [TopologicalSpace H] (I : ModelWithCorners ℝ E H) [I.Boundaryless]
    {M : Type u} [TopologicalSpace M] [T2Space M] [ChartedSpace H M] [IsManifold I ω M]
    {E' : Type u} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
    {H' : Type u} [TopologicalSpace H'] (J : ModelWithCorners ℝ E' H') [J.Boundaryless]
    {N : Type u} [TopologicalSpace N] [T2Space N] [ChartedSpace H' N] [IsManifold J ω N]
    (f : M → N), ContMDiff I J ω f → IsProperMap f → ∀ A ∈ S I M, f '' A ∈ S J N
  mem_iff_forall_opens : ∀ {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {H : Type u} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
    [I.Boundaryless] {M : Type u} [TopologicalSpace M] [T2Space M] [ChartedSpace H M]
    [IsManifold I ω M] (A : Set M) {ι : Type u} (U : ι → Opens M), iSup U = ⊤ →
    (A ∈ S I M ↔ ∀ i, ((↑) : U i → M) ⁻¹' A ∈ S I (U i))

/-- The least set system satisfying the closure axioms (1)–(4): the intersection of all of them.
Every analytic-geometric category contains it (`leastSets_subset`); it is contained in the
subanalytic category once Can is known to satisfy (1)–(4).
Catalogue: rt-def-analytic-geometric-category. -/
def leastSets : AnalyticManifoldSetSystem.{u} :=
  @fun _ _ _ _ _ _ I _ M _ _ _ _ => {A : Set M | ∀ S : AnalyticManifoldSetSystem.{u},
    ClosedSystem S → A ∈ S I M}

omit [T2Space M] in
theorem mem_leastSets_iff {A : Set M} [T2Space M] :
    A ∈ leastSets I M ↔ ∀ S : AnalyticManifoldSetSystem.{u}, ClosedSystem S → A ∈ S I M :=
  Iff.rfl

/-- The intersection `leastSets` satisfies the closure axioms (1)–(4).
Catalogue: rt-def-analytic-geometric-category. -/
theorem closedSystem_leastSets : ClosedSystem leastSets.{u} where
  univ_mem := by
    intro _ _ _ _ _ _ I _ M _ _ _ _ S hS
    exact hS.univ_mem I M
  compl_mem := by
    intro _ _ _ _ _ _ I _ _ _ _ _ _ A hA S hS
    exact hS.compl_mem I A (hA S hS)
  union_mem := by
    intro _ _ _ _ _ _ I _ _ _ _ _ _ A hA B hB S hS
    exact hS.union_mem I A (hA S hS) B (hB S hS)
  prod_univ_mem := by
    intro _ _ _ _ _ _ I _ _ _ _ _ _ A hA S hS
    exact hS.prod_univ_mem I A (hA S hS)
  image_mem := by
    intro _ _ _ _ _ _ I _ _ _ _ _ _ _ _ _ _ _ _ J _ _ _ _ _ _ f hf hp A hA S hS
    exact hS.image_mem I J f hf hp A (hA S hS)
  mem_iff_forall_opens := by
    intro _ _ _ _ _ _ I _ _ _ _ _ _ A _ U hU
    exact ⟨fun hA i S hS => (hS.mem_iff_forall_opens I A U hU).1 (hA S hS) i,
      fun h S hS => (hS.mem_iff_forall_opens I A U hU).2 fun i => h i S hS⟩

/-- The sets of an analytic-geometric category satisfy the closure axioms (1)–(4).
Catalogue: rt-def-analytic-geometric-category. -/
theorem closedSystem_sets (C : AnalyticGeometricCategory.{u}) : ClosedSystem C.sets where
  univ_mem := C.univ_mem
  compl_mem := C.compl_mem
  union_mem := C.union_mem
  prod_univ_mem := C.prod_univ_mem
  image_mem := C.image_mem
  mem_iff_forall_opens := C.mem_iff_forall_opens

/-- Every analytic-geometric category contains `leastSets`.
Catalogue: rt-def-analytic-geometric-category. -/
theorem leastSets_subset (C : AnalyticGeometricCategory.{u}) :
    leastSets I M ⊆ C.sets I M :=
  fun _ hA => hA _ (closedSystem_sets C)

/-- An analytic-geometric category exists iff the least closed set system already satisfies
condition (5) on the real line: the whole existence question is the finiteness condition for
`leastSets`, i.e. the o-minimality of the closure of the proper analytic images.
Catalogue: rt-def-analytic-geometric-category. -/
theorem nonempty_iff_leastSets_finite_frontier :
    Nonempty AnalyticGeometricCategory.{u} ↔
      ∀ A ∈ leastSets 𝓘(ℝ, ULift.{u} ℝ) (ULift.{u} ℝ), Bornology.IsBounded A →
        (frontier A).Finite := by
  constructor
  · rintro ⟨C⟩ A hA hb
    exact C.finite_frontier A (leastSets_subset _ C hA) hb
  · intro h
    have hS := closedSystem_leastSets.{u}
    exact ⟨AnalyticGeometricCategory.mk leastSets hS.univ_mem hS.compl_mem hS.union_mem
      hS.prod_univ_mem hS.image_mem hS.mem_iff_forall_opens h⟩

end RT.Witnesses.Geometry.Manifold.Analytic.GeometricCategory
