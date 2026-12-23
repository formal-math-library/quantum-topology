/-
Tests of homology with local coefficients through a universal covering space.
-/
import Canon.Published3.TwistedHomology.UniversalCover
import Canon.Published3.TwistedHomology.Zero
import Mathlib.Analysis.Normed.Module.Basic
import Mathlib.Topology.Covering.AddCircle

/-!
# Homology with local coefficients through a universal covering space, tested

* A map of complexes that sends the class of `τ ⊗ a`, for a singular simplex `τ` of the covering
  space, to the class of `(p ∘ τ, p ∘ δ) ⊗ a`, for a path `δ` from the base point to the vertex `0`
  of `τ`, induces the isomorphism.
* In degree zero, where the homology is the module of coinvariants, the class of `e₀ ⊗ a` goes to
  the class of `a`.
* The line, with the action of the integers by translations, is a universal covering of the circle.
-/

noncomputable section

namespace Published3.UniversalCoverSanity

universe u

open CategoryTheory Opposite Simplicial AlgebraicTopology Published3.TwistedHomology

variable {k E G X : Type u} [CommRing k] [TopologicalSpace E] [TopologicalSpace X] [Group G]
  [MulAction G E] [ContinuousConstSMul G E] [SimplyConnectedSpace E] {p : E → X}
  (hp : IsQuotientCoveringMap p G) (e₀ : E) (A : Rep.{u} k (FundamentalGroup X (p e₀)))

/-- **The isomorphism on simplices.**  A map of complexes that sends the class of `τ ⊗ a` to the
class of `(p ∘ τ, p ∘ δ) ⊗ a`, for a path `δ` from the base point to the vertex `0` of `τ`, induces
the isomorphism. -/
theorem universalCoverHomologyIso_hom_eq (n : ℕ)
    (f : twistedChains (Rep.res (deckEquiv hp e₀).toMonoidHom A) (singularAction G E) ⟶
      twistedChains A (liftedSimplicesAction X (p e₀)))
    (hf : ∀ (m : ℕ) (τ : (TopCat.toSSet.obj (TopCat.of E)).obj (op ⦋m⦌))
      (δ : Path e₀ ((TopCat.of E).toSSetObjEquiv _ τ (stdSimplex.vertex 0))) (a : A.V),
      f.f m (twistedChain (Rep.res _ A) (singularAction G E) m τ a) =
        twistedChain A (liftedSimplicesAction X (p e₀)) m
          (⟨(TopCat.toSSet.map (TopCat.ofHom ⟨p, hp.isCoveringMap.continuous⟩)).app (op ⦋m⦌) τ,
            (Path.Homotopic.Quotient.mk δ).map ⟨p, hp.isCoveringMap.continuous⟩⟩ :
              LiftedSimplex X (p e₀) (op ⦋m⦌)) a) :
    (universalCoverHomologyIso hp e₀ A n).hom = HomologicalComplex.homologyMap f n := by
  have h : f = twistedChainsMap (B := A) _ (singularToLiftedSimplices hp e₀) (𝟙 _) :=
    HomologicalComplex.hom_ext _ _ fun m => twistedChains_hom_ext fun τ a =>
      (hf m τ (PathConnectedSpace.somePath _ _) a).trans
        (twistedChainsMap_f_twistedChain (B := A) (M := liftedSimplicesAction X (p e₀)) _
          (singularToLiftedSimplices hp e₀) (𝟙 _) m τ a).symm
  rw [h]
  rfl

/-- **Degree zero.**  The class of `τ ⊗ a`, for a point `τ` of the covering space, goes to the class
of `a` in the coinvariants. -/
theorem universalCoverHomologyIso_zero (τ : ((singularAction G E).obj (op ⦋0⦌)).V) (a : A.V) :
    (universalCoverHomologyIso hp e₀ A 0).hom
        (vertexClass (Rep.res (deckEquiv hp e₀).toMonoidHom A) (L := singularAction G E) τ a) =
      coinvariantsEquivHomologyZero A (Representation.Coinvariants.mk A.ρ a) :=
  (homologyMap_zeroClass _ _).trans ((congrArg (zeroClass _)
    (twistedChainsMap_f_twistedChain (B := A) (M := liftedSimplicesAction X (p e₀)) _
      (singularToLiftedSimplices hp e₀) (𝟙 _) 0 τ a)).trans
    (vertexClass_eq A (exists_edge_liftedBasePoint X (p e₀)) _ a))

/-- The quotient map from the line to the circle `ℝ / ℤ` is a quotient covering map for the action
of the integers by translations. -/
theorem isQuotientCoveringMap_circle : IsQuotientCoveringMap ((↑) : ℝ → AddCircle (1 : ℝ))
    (Multiplicative (AddSubgroup.zmultiples (1 : ℝ))) :=
  (AddCircle.isAddQuotientCoveringMap_coe 1).toMultiplicative _

instance : ContinuousConstSMul (Multiplicative (AddSubgroup.zmultiples (1 : ℝ))) ℝ :=
  isQuotientCoveringMap_circle.toContinuousConstSMul

/-- **The circle.**  The singular chains of the line, with the action of the integers by
translations, compute the homology of the circle with local coefficients. -/
def circleIso {k : Type} [CommRing k]
    (A : Rep.{0} k (FundamentalGroup (AddCircle (1 : ℝ)) ((0 : ℝ) : AddCircle (1 : ℝ)))) (n : ℕ) :
    (twistedChains (Rep.res (deckEquiv isQuotientCoveringMap_circle 0).toMonoidHom A)
        (singularAction (Multiplicative (AddSubgroup.zmultiples (1 : ℝ))) ℝ)).homology n ≅
      localCoefficientHomology k (AddCircle (1 : ℝ)) ((0 : ℝ) : AddCircle (1 : ℝ)) A n :=
  universalCoverHomologyIso isQuotientCoveringMap_circle 0 A n

end Published3.UniversalCoverSanity

end
