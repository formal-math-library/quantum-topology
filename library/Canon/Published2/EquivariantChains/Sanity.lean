import Canon.Lemmas.CWComplex.CoveringBaseChange
import Canon.Published2.EquivariantChains

/-!
# Tests for singular chains over the group ring

The complex is the one of the singular chains, and a group element moves the simplices; for a
trivial action every group element acts as `1`; for a regular covering the chains are free over the
group ring, with one lift of each simplex of the base as a basis.
-/

namespace Published2.EquivariantChainsSanity

open CategoryTheory AlgebraicTopology Topology.RelCWComplex Published2.EquivariantChains

universe u v w

/-- The complex is the one of the singular chains of the space, and `r g` sends a simplex `σ` to the
multiple `r (g ∘ σ)`. -/
theorem exists_addEquiv (R : Type v) [CommRing R] {E : Type u} [TopologicalSpace E] {G : Type w}
    [Group G] [MulAction G E] [ContinuousConstSMul G E] :
    ∃ e : ∀ n, (singularChainComplex R E G).X n ≃+ (singularChainComplexB R E).X n,
      (∀ n x, e n (((singularChainComplex R E G).d (n + 1) n).hom x) =
        ((singularChainComplexB R E).d (n + 1) n).hom (e (n + 1) x)) ∧
      ∀ n (g : G) (r : R) (σ : C(stdSimplex ℝ (Fin (n + 1)), E)),
        e n (MonoidAlgebra.single g r • (e n).symm (singularChainComplexB.ofSimplex R n σ)) =
          r • singularChainComplexB.ofSimplex R n
            ((Homeomorph.smul (α := E) g : C(E, E)).comp σ) := by
  refine ⟨fun n => (singularRepresentation R E G n).asModuleEquiv.toAddEquiv,
    fun n x => singularChainOf_d x, fun n g r σ => ?_⟩
  refine ((singularRepresentation R E G n).asModuleEquiv_map_smul _ _).trans ?_
  rw [Representation.asAlgebraHom_single]
  exact congrArg (r • ·) (singularChainComplexB.map_ofSimplex R (smulMap G g : C(E, E)) σ)

variable (R : Type v) [CommRing R] {E : Type u} [TopologicalSpace E] {G : Type w} [Group G]
  [MulAction G E] [ContinuousConstSMul G E] {n : ℕ}

/-- For a trivial action every group element acts as `1`. -/
theorem single_smul_of_trivial (h : ∀ (g : G) (e : E), g • e = e) (g : G)
    (x : (singularChainComplex R E G).X n) : MonoidAlgebra.single g (1 : R) • x = x := by
  refine (singularRepresentation R E G n).asModuleEquiv.injective ?_
  refine ((singularRepresentation R E G n).asModuleEquiv_map_smul _ _).trans ?_
  have hg : (smulMap G g : C(E, E)) = ContinuousMap.id E := ContinuousMap.ext (h g)
  rw [Representation.asAlgebraHom_single_one]
  change ((singularChainMap R (smulMap G g : C(E, E))).f n).hom _ = _
  rw [hg, singularChainMap_id]
  rfl

/-- For a regular covering the singular chains are free over the group ring: lifts of the singular
simplices of the base, one of each, are a basis. -/
theorem exists_basis {X : Type u} [TopologicalSpace X] {p : E → X} (hp : IsQuotientCoveringMap p G)
    (lift : C(stdSimplex ℝ (Fin (n + 1)), X) → C(stdSimplex ℝ (Fin (n + 1)), E))
    (hlift : ∀ σ z, p (lift σ z) = σ z) :
    ∃ b : Module.Basis C(stdSimplex ℝ (Fin (n + 1)), X) (MonoidAlgebra ℤ G)
        ((singularChainComplex ℤ E G).X n),
      ∀ σ, singularChainOf (b σ) = singularChainComplexB.ofSimplex ℤ n (lift σ) :=
  exists_basis_equivariantSingularComplex hp n lift hlift

end Published2.EquivariantChainsSanity
