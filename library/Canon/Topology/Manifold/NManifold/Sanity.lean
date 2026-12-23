import Canon.Topology.Manifold.NManifold
import Canon.Geometry.Manifold.Topological
import Mathlib.Geometry.Manifold.Instances.Sphere
import Mathlib.Topology.Order
import Mathlib.Topology.Constructions.SumProd
import Mathlib.Topology.Homeomorph.Lemmas

/-!
# Tests for topological manifolds of dimension `n`

Examples: the spheres, the Euclidean spaces, the real line, discrete spaces in dimension `0`, the
empty space. Non-examples: a point in positive dimension, the Sierpiński space, the disjoint union
of a line and a point. Properties: invariance under homeomorphisms, the description of
`0`-manifolds, and the agreement with `Topology.IsTopologicalManifold`.
-/

namespace Topology.IsNManifold

open Metric

section Examples

/-- The Euclidean space `ℝⁿ` is an `n`-manifold. -/
theorem euclideanSpace (n : ℕ) : Topology.IsNManifold n (EuclideanSpace ℝ (Fin n)) :=
  ⟨inferInstance, fun x => ⟨Set.univ, isOpen_univ, Set.mem_univ x, ⟨Homeomorph.Set.univ _⟩⟩⟩

/-- The real line is a `1`-manifold. -/
theorem real : Topology.IsNManifold 1 ℝ :=
  ⟨inferInstance, fun x => ⟨Set.univ, isOpen_univ, Set.mem_univ x,
    ⟨(Homeomorph.Set.univ ℝ).trans ((Homeomorph.funUnique (Fin 1) ℝ).symm.trans
      (EuclideanSpace.equiv (Fin 1) ℝ).symm.toHomeomorph)⟩⟩⟩

/-- The unit sphere `Sⁿ` in `ℝⁿ⁺¹` is an `n`-manifold: the complement of the antipode of a point
is homeomorphic to `ℝⁿ` by stereographic projection. -/
theorem unitSphere (n : ℕ) :
    Topology.IsNManifold n (sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) := by
  have : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin (n + 1))) = n + 1) :=
    ⟨finrank_euclideanSpace_fin⟩
  refine ⟨inferInstance, fun x => ⟨(stereographic' n (-x)).source,
    (stereographic' n (-x)).open_source, ?_,
    ⟨(stereographic' n (-x)).toHomeomorphSourceTarget.trans
      ((Homeomorph.setCongr (stereographic'_target (-x))).trans (Homeomorph.Set.univ _))⟩⟩⟩
  rw [stereographic'_source]
  simpa using ne_neg_of_mem_unit_sphere ℝ x

/-- The empty space is an `n`-manifold for every `n`. -/
theorem empty (n : ℕ) : Topology.IsNManifold n Empty :=
  ⟨inferInstance, fun x => x.elim⟩

/-- A one-point space is a `0`-manifold. -/
theorem punit_zero : Topology.IsNManifold 0 PUnit :=
  ⟨inferInstance, fun x => ⟨Set.univ, isOpen_univ, Set.mem_univ x,
    ⟨(Homeomorph.Set.univ PUnit).trans (Homeomorph.homeomorphOfUnique _ _)⟩⟩⟩

end Examples

section NonExamples

/-- A one-point space is not an `n`-manifold for `n ≥ 1`: the space `ℝⁿ` then has two points. -/
theorem not_punit_succ (n : ℕ) : ¬Topology.IsNManifold (n + 1) PUnit := by
  intro h
  obtain ⟨U, -, -, ⟨e⟩⟩ := h.exists_homeomorph PUnit.unit
  have h01 : e.symm 0 = e.symm (EuclideanSpace.single 0 1) := Subsingleton.elim _ _
  have h1 := congrArg (fun v : EuclideanSpace ℝ (Fin (n + 1)) => v 0) (e.symm.injective h01)
  simp at h1

/-- The Sierpiński space is not an `n`-manifold for any `n`: it is not Hausdorff. -/
theorem not_sierpinski (n : ℕ) : ¬Topology.IsNManifold n Prop := by
  intro h
  have := h.t2Space
  obtain ⟨u, v, hu, hv, htu, hfv, huv⟩ := t2_separation (show True ≠ False by simp)
  have hv' : v ∈ nhds False := hv.mem_nhds hfv
  rw [nhds_false, Filter.mem_top] at hv'
  exact Set.disjoint_left.1 huv htu (hv' ▸ Set.mem_univ True)

/-- The disjoint union of a line and a point is not a `1`-manifold: no neighbourhood of the
isolated point is homeomorphic to `ℝ`. -/
theorem not_line_sum_point : ¬Topology.IsNManifold 1 (ℝ ⊕ PUnit) := by
  intro h
  obtain ⟨U, -, hxU, ⟨e⟩⟩ := h.exists_homeomorph (Sum.inr PUnit.unit)
  have hopen : IsOpen ({⟨Sum.inr PUnit.unit, hxU⟩} : Set U) := by
    have : ({⟨Sum.inr PUnit.unit, hxU⟩} : Set U) = Subtype.val ⁻¹' Set.range Sum.inr := by
      ext ⟨y, hy⟩
      constructor
      · intro hy'
        have hyx : y = Sum.inr PUnit.unit := congrArg Subtype.val (Set.mem_singleton_iff.1 hy')
        exact ⟨PUnit.unit, hyx.symm⟩
      · rintro ⟨u, hu⟩
        exact Set.mem_singleton_iff.2 (Subtype.ext hu.symm)
    rw [this]
    exact isOpen_range_inr.preimage continuous_subtype_val
  have hopen' : IsOpen ({e ⟨Sum.inr PUnit.unit, hxU⟩} : Set (EuclideanSpace ℝ (Fin 1))) := by
    have := e.isOpenMap _ hopen
    rwa [Set.image_singleton] at this
  exact not_isOpen_singleton _ hopen'

end NonExamples

section Properties

variable {n : ℕ} {M N : Type*} [TopologicalSpace M] [TopologicalSpace N]

/-- The notion agrees with `Topology.IsTopologicalManifold`. -/
theorem iff_isTopologicalManifold :
    Topology.IsNManifold n M ↔ Topology.IsTopologicalManifold n M :=
  ⟨fun h => ⟨h.t2Space, h.exists_homeomorph⟩, fun h => ⟨h.t2Space, h.exists_homeomorph⟩⟩

/-- A space homeomorphic to an `n`-manifold is an `n`-manifold. -/
theorem of_homeomorph (f : M ≃ₜ N) (h : Topology.IsNManifold n M) :
    Topology.IsNManifold n N := by
  have := h.t2Space
  refine ⟨f.t2Space, fun y => ?_⟩
  obtain ⟨U, hU, hxU, ⟨e⟩⟩ := h.exists_homeomorph (f.symm y)
  refine ⟨f '' U, f.isOpenMap U hU, ⟨f.symm y, hxU, f.apply_symm_apply y⟩, ⟨?_⟩⟩
  exact (f.image U).symm.trans e

/-- The `0`-manifolds are the discrete spaces. -/
theorem zero_iff_discreteTopology : Topology.IsNManifold 0 M ↔ DiscreteTopology M := by
  constructor
  · intro h
    refine discreteTopology_iff_isOpen_singleton.2 fun x => ?_
    obtain ⟨U, hU, hxU, ⟨e⟩⟩ := h.exists_homeomorph x
    have hU' : U = {x} := by
      ext y
      refine ⟨fun hy => ?_, fun hy => hy ▸ hxU⟩
      have : (⟨y, hy⟩ : U) = ⟨x, hxU⟩ := e.injective (Subsingleton.elim _ _)
      exact congrArg Subtype.val this
    rwa [← hU']
  · intro h
    refine ⟨inferInstance, fun x => ⟨{x}, isOpen_discrete _, rfl, ⟨?_⟩⟩⟩
    exact Homeomorph.homeomorphOfUnique _ _

/-- The real line is not a `0`-manifold. -/
theorem not_real_zero : ¬Topology.IsNManifold 0 ℝ := by
  rw [zero_iff_discreteTopology]
  intro h
  exact not_isOpen_singleton (0 : ℝ) (isOpen_discrete _)

end Properties

end Topology.IsNManifold
