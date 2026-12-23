import Canon.Topology.Pseudogroup.Leaf
import Canon.Lemmas.Topology.Pseudogroup.Leaves
import Canon.Topology.Pseudogroup.CodimensionFoliation.Sanity
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Geometry.Manifold.Instances.Sphere

/-!
# Tests for the leaves of a foliation

* The leaves partition the space, and each lies in a connected component of it.
* Values: in the torus foliated by the circles `S¹ × {c}` the leaf of a point is its circle, so a
  leaf is neither a point nor the whole space; in the product foliation of `ℝⁿ⁻ᵏ × ℝᵏ` the leaves
  are the horizontal planes.
-/

namespace Topology.Pseudogroup.LeafSanity

open Set Filter

variable {E N M : Type*} [TopologicalSpace E] [TopologicalSpace N] [TopologicalSpace M]

/-- Every point lies on its leaf, and two leaves that meet are equal. -/
theorem leaves_partition (F : (horizontal E N).Manifold M) (x y : M) :
    x ∈ leaf F x ∧ ((leaf F x ∩ leaf F y).Nonempty → leaf F x = leaf F y) :=
  ⟨mem_leaf_self F x, fun ⟨_, hx, hy⟩ => (leaf_eq_of_mem hx).symm.trans (leaf_eq_of_mem hy)⟩

/-- A leaf lies in the connected component of its point. -/
theorem leaf_subset_connectedComponent (F : (horizontal E N).Manifold M) (x : M) :
    leaf F x ⊆ connectedComponent x := by
  intro y hy
  suffices h : connectedComponent y = connectedComponent x from h ▸ mem_connectedComponent
  induction hy with
  | rel a b hab =>
    obtain ⟨φ, -, ha, hb⟩ := hab
    refine (connectedComponent_eq
      (isPreconnected_connectedComponentIn.subset_connectedComponent ?_ hb)).symm
    exact mem_connectedComponentIn ⟨ha, rfl⟩
  | refl a => rfl
  | symm a b _ ih => exact ih.symm
  | trans a b c _ _ ih₁ ih₂ => exact ih₂.trans ih₁

/-- In the torus foliated by circles the leaf through a point is the circle through it. -/
theorem leaf_torus (p : Circle × Circle) :
    leaf (productFoliation (EuclideanSpace ℝ (Fin 1)) (EuclideanSpace ℝ (Fin 1)) Circle Circle) p =
      {q | q.2 = p.2} :=
  leaf_productFoliation p

/-- A leaf of the torus foliated by circles has more than one point and is not the whole
torus. -/
theorem leaf_torus_ne :
    (((-1 : Circle), (1 : Circle)) ∈ leaf (productFoliation (EuclideanSpace ℝ (Fin 1))
        (EuclideanSpace ℝ (Fin 1)) Circle Circle) (1, 1)) ∧
      (((1 : Circle), (-1 : Circle)) ∉ leaf (productFoliation (EuclideanSpace ℝ (Fin 1))
        (EuclideanSpace ℝ (Fin 1)) Circle Circle) (1, 1)) := by
  rw [leaf_torus, mem_ofPred_eq, mem_ofPred_eq]
  refine ⟨rfl, fun h => ?_⟩
  have h2 := congrArg (fun z : Circle => (z : ℂ)) h
  norm_num at h2

/-- The leaves of the product foliation of `ℝⁿ⁻ᵏ × ℝᵏ` are the horizontal planes. -/
theorem leaf_codimensionFoliation_product (n k : ℕ)
    (p : EuclideanSpace ℝ (Fin (n - k)) × EuclideanSpace ℝ (Fin k)) :
    leaf (CodimensionFoliation.product n k) p = {q | q.2 = p.2} := by
  ext q
  constructor
  · refine fun hq => eq_of_mem_leaf (D := Prod.snd) (fun φ hφ z hz => ?_) hq
    obtain ⟨U, hU, hUφ⟩ := ((CodimensionFoliation.mem_charts_product_iff n k φ).1 hφ).2 (φ z)
      (φ.map_source hz)
    filter_upwards [(φ.continuousAt hz).preimage_mem_nhds hU, φ.open_source.mem_nhds hz]
      with w hw hws heq
    have h := hUφ (φ w) hw (φ z) (mem_of_mem_nhds hU) heq
    rwa [φ.left_inv hws, φ.left_inv hz] at h
  · intro hq
    refine Relation.EqvGen.rel _ _
      ⟨_, Foliation.refl_mem_charts_product _ (mem_univ _), mem_univ _, ?_⟩
    have hS : (OpenPartialHomeomorph.refl
        (EuclideanSpace ℝ (Fin (n - k)) × EuclideanSpace ℝ (Fin k))).source ∩
          {z | ((OpenPartialHomeomorph.refl _) z).2 = ((OpenPartialHomeomorph.refl _) p).2} =
        (univ : Set (EuclideanSpace ℝ (Fin (n - k)))) ×ˢ {p.2} := by
      ext z
      simp
    have hpre : IsPreconnected
        ((univ : Set (EuclideanSpace ℝ (Fin (n - k)))) ×ˢ ({p.2} : Set (EuclideanSpace ℝ (Fin k)))) :=
      isPreconnected_univ.prod isPreconnected_singleton
    rw [hS, hpre.connectedComponentIn ⟨mem_univ _, rfl⟩]
    exact ⟨mem_univ _, hq⟩

end Topology.Pseudogroup.LeafSanity
