/-
Tests for geometrically atoroidal 3-manifolds.
-/
import Canon.Lemmas.FundamentalGroup.BasePoint
import Canon.Lemmas.FundamentalGroup.Sphere
import Canon.Lemmas.Manifold3.Pi1Injective
import Canon.Lemmas.TwistedAlexander.CircleProduct
import Canon.Manifold3.Atoroidal
import Canon.Manifold3.EssentialTorus.Sanity
import Canon.Published3.Manifold3.GeometricallyAtoroidal

/-!
# Tests for `Published3.IsGeometricallyAtoroidal`

* `isGeometricallyAtoroidal_sphere`, `isGeometricallyAtoroidal_solidTorus`,
  `isGeometricallyAtoroidal_sphere_prod_circle`: the 3-sphere, the solid torus `D² × S¹` and
  `S² × S¹`, whose fundamental groups are cyclic, so that no torus is incompressible.
* `not_isGeometricallyAtoroidal_torus3`, `not_isGeometricallyAtoroidal_holedTorus_prod_circle`: the
  3-torus, and the product of a one-holed torus with the circle, which has a boundary.
* `isGeometricallyAtoroidal_of_not_isEssentialTorus`: a compact 3-manifold without essential tori.
* `isGeometricallyAtoroidal_of_isAtoroidal`: in a manifold without boundary the condition for all
  maps of tori is the stronger one.
* `IsGeometricallyAtoroidal.of_homeomorph`: invariance under homeomorphisms.
-/

namespace Published3

open Set Metric Topology Manifold3

variable {M N : Type*} [TopologicalSpace M] [TopologicalSpace N]

/-- The map of the middle torus of a product neighbourhood is injective on fundamental groups when
the torus is incompressible. -/
theorem injective_map_middle {c : (Circle × Circle) × ℝ → M} (hc : IsOpenEmbedding c)
    (hi : IsPi1Injective (c '' {p | p.2 = 0})) (p : Circle × Circle) :
    Function.Injective (FundamentalGroup.map
      (⟨fun x => c (x, 0), hc.continuous.comp (by fun_prop)⟩ : C(Circle × Circle, M)) p) := by
  have h : IsEmbedding fun x : Circle × Circle => c (x, 0) :=
    hc.isEmbedding.comp (.of_comp (by fun_prop) continuous_fst .id)
  let e : Circle × Circle ≃ₜ (c '' {p | p.2 = 0}) := h.toHomeomorph.trans
    (Homeomorph.setCongr (by ext y; simp))
  have h1 := FundamentalGroup.map_comp_apply ⟨Subtype.val, continuous_subtype_val⟩
    (e : C(Circle × Circle, c '' {p | p.2 = 0})) p
  exact fun a b hab => (FundamentalGroup.map_homeomorph_bijective e p).1
    (hi (e p) ((h1 a).symm.trans (hab.trans (h1 b))))

/-- A space homeomorphic to a geometrically atoroidal one is geometrically atoroidal. -/
theorem IsGeometricallyAtoroidal.of_homeomorph (h : IsGeometricallyAtoroidal M) (e : M ≃ₜ N) :
    IsGeometricallyAtoroidal N := fun c hc hi => by
  have h0 : (e.symm ∘ c) '' {p | p.2 = 0} = e.symm '' (c '' {p | p.2 = 0}) := image_comp _ _ _
  have h1 := h (e.symm ∘ c) (e.symm.isOpenEmbedding.comp hc) (h0 ▸ hi.image e.symm)
  rw [h0] at h1
  simpa [← image_comp] using h1.image e

/-- A 3-manifold with cyclic fundamental group is geometrically atoroidal: it has no incompressible
torus. -/
theorem isGeometricallyAtoroidal_of_isCyclic (h : ∀ x : M, IsCyclic (FundamentalGroup M x)) :
    IsGeometricallyAtoroidal M := fun c hc hi => by
  have := h (c ((1, 1), 0))
  have := isCyclic_of_injective _ (injective_map_middle hc hi (1, 1))
  have := isCyclic_of_surjective _ (FundamentalGroup.torusEquiv 1 1).surjective
  exact absurd this (not_isCyclic_prod_of_infinite_nontrivial _ _)

/-- The 3-sphere is geometrically atoroidal. -/
theorem isGeometricallyAtoroidal_sphere :
    IsGeometricallyAtoroidal (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) := by
  have := EuclideanSpace.simplyConnectedSpace_sphere (n := 3) (by norm_num)
  exact isGeometricallyAtoroidal_of_isCyclic fun x => inferInstance

/-- The product of a simply connected surface with the circle is geometrically atoroidal. -/
theorem isGeometricallyAtoroidal_prod_circle (F : Type) [TopologicalSpace F]
    [SimplyConnectedSpace F] : IsGeometricallyAtoroidal (F × Circle) :=
  IsGeometricallyAtoroidal.of_homeomorph (isGeometricallyAtoroidal_of_isCyclic fun x =>
    ⟨AlgebraicTopology.exists_forall_mem_zpowers_fundamentalGroup_circle_prod F x⟩)
    (Homeomorph.prodComm Circle F)

/-- The solid torus is geometrically atoroidal. -/
theorem isGeometricallyAtoroidal_solidTorus :
    IsGeometricallyAtoroidal (closedBall (0 : ℂ) 1 × Circle) :=
  have := simplyConnectedSpace_closedBall (0 : ℂ) zero_le_one
  isGeometricallyAtoroidal_prod_circle _

/-- The manifold `S² × S¹` is geometrically atoroidal. -/
theorem isGeometricallyAtoroidal_sphere_prod_circle :
    IsGeometricallyAtoroidal (sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 × Circle) :=
  have := EuclideanSpace.simplyConnectedSpace_sphere (n := 2) le_rfl
  isGeometricallyAtoroidal_prod_circle _

/-- The 3-torus is not geometrically atoroidal: its level tori are incompressible. -/
theorem not_isGeometricallyAtoroidal_torus3 :
    ¬ IsGeometricallyAtoroidal ((Circle × Circle) × Circle) := fun h => by
  obtain ⟨c, hc, h0⟩ := isEssentialTorus_torus3.1
  refine isEssentialTorus_torus3.not_isBoundaryParallel (h0 ▸ h c hc (h0 ▸ ?_))
  exact isPi1Injective_of_retraction (fun p => (p.1, 1)) (by fun_prop) (fun _ => rfl)
    fun p hp => Prod.ext rfl (hp : p.2 = 1).symm

/-- The product of a one-holed torus with the circle is not geometrically atoroidal: the torus over
a meridian is incompressible and not parallel to the boundary. -/
theorem not_isGeometricallyAtoroidal_holedTorus_prod_circle :
    ¬ IsGeometricallyAtoroidal
      ({q : Circle × Circle // 0 ≤ (q.1 : ℂ).re ∨ 0 ≤ (q.2 : ℂ).re} × Circle) := fun h => by
  obtain ⟨c, hc, h0⟩ := isEssentialTorus_holedTorus_prod_circle.1
  refine isEssentialTorus_holedTorus_prod_circle.not_isBoundaryParallel (h0 ▸ h c hc (h0 ▸ ?_))
  exact isPi1Injective_of_retraction (fun p => (⟨(1, p.1.1.2), Or.inl (by simp)⟩, p.2))
    (by fun_prop) (fun _ => rfl)
    fun p hp => Prod.ext (Subtype.ext (Prod.ext (hp : p.1.1.1 = 1).symm rfl)) rfl

/-- A compact 3-manifold without essential tori is geometrically atoroidal. -/
theorem isGeometricallyAtoroidal_of_not_isEssentialTorus [CompactSpace M]
    (hM : TopManifold.IsTopologicalManifold 3 M) (h : ∀ T : Set M, ¬ IsEssentialTorus T) :
    IsGeometricallyAtoroidal M := fun c hc hi => by
  by_contra hp
  refine h _ (isEssentialTorus_iff_collar.2 ⟨hM, ⟨c, hc, rfl⟩, ?_, hp,
    TorusEnd.not_exists_isClosedEmbedding_of_compactSpace _⟩)
  exact hi.isLoopContractible.isLoopIncompressible_of_torus
    (nonempty_homeomorph_of_collar ⟨c, hc, rfl⟩)

/-- In a 3-manifold without boundary the condition for all maps of tori implies the one for embedded
tori. -/
theorem isGeometricallyAtoroidal_of_isAtoroidal (hM : TopManifold.boundary 3 M = ∅)
    (h : IsAtoroidal M) : IsGeometricallyAtoroidal M := fun c hc hi => by
  obtain ⟨g, -, hg⟩ := h _ (injective_map_middle hc hi)
  exact absurd (hM ▸ hg (1, 1)) (notMem_empty _)

end Published3
