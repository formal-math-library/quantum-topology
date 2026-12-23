import Canon.StatementNotions.PLHomeoGroup.Algebra
import Canon.StatementNotions.SimplicialMonoidChains.Sanity

/-!
# Tests for the algebra of chains on the homeomorphisms of a manifold

* It is the chain algebra of the simplicial monoid of homeomorphisms.
* Homeomorphisms are multiplied by composition, and the identity is the unit.
-/

noncomputable section

namespace PLBlob.HomeoAlgebraSanity

open CategoryTheory MonoidalCategory StatementNotions.SimplicialMonoid
open scoped MonObj TensorProduct

universe w

variable {k : ℕ} {X : Manifold (k + 1)}

/-- The algebra of chains is the chain algebra of the simplicial monoid of homeomorphisms. -/
theorem chainAlgebra_obj_homeoMonoid (K : Type w) [CommRing K] (X : Manifold (k + 1)) :
    (chainAlgebra.{0, w} K).obj (homeoMonoid X) = .mk (homeoChains K X X 1) := rfl

/-- Homeomorphisms are multiplied by composition. -/
theorem single_mul_single {K : Type} [CommRing K] (f g : X.Homeo X) (hf hg hfg) :
    (μ : homeoChains K X X 1 ⊗ homeoChains K X X 1 ⟶ homeoChains K X X 1).f 0
      ((HomologicalComplex.ιTensorObj (homeoChains K X X 1) (homeoChains K X X 1) 0 0 0
        (add_zero 0)).hom (homeoChains.single K f hf ⊗ₜ[K] homeoChains.single K g hg)) =
      homeoChains.single K (f * g) hfg :=
  StatementNotions.SimplicialMonoidChainsSanity.vertices_multiply K (E := homeoMonoid X)
    (homeoSimplices.mk (fun _ => f) f.isPL.isPLFamily (fun _ => EquivLike.bijective f) fun _ => hf)
    (homeoSimplices.mk (fun _ => g) g.isPL.isPLFamily (fun _ => EquivLike.bijective g) fun _ => hg)

/-- The identity is the unit. -/
theorem one_eq (K : Type w) [CommRing K] : (η : _ ⟶ homeoChains K X X 1) =
    ChainFactorization.unitHom (homeoChains.single K (.refl _) fun _ => rfl) := rfl

end PLBlob.HomeoAlgebraSanity

end
