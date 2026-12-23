import Canon.Topology.ThreeManifold.TuraevViro.StateSumTQFT
import Canon.Topology.ThreeManifold.TuraevViro.StateSumTQFT.Extension.InducedOrientation


open CategoryTheory MonoidalCategory ClosedOrientedManifold FusionRule PivotalCategory
open scoped Matrix

noncomputable section

universe u v

namespace SixjStateSum

variable {K : Type v} [Field K] {C : OrientedBordismCategory.{u} 2}
  (S : DisjointUnionBraiding C) {I : Type*} [Fintype I]

structure StateSumTQFT (N : I → I → I → ℕ)
    (W : ∀ a b c d : I, Matrix (LeftLabel N a b c d) (RightLabel N a b c d) K)
    (W' : ∀ a b c d : I, Matrix (RightLabel N a b c d) (LeftLabel N a b c d) K)
    (μ : I → K) where
  toTQFT : RepresentationCat K S
  map_closed : ∀ M : Cobordism (𝟙_ S.Cob) (𝟙_ S.Cob), letI := M.topologicalSpace
    letI := M.chartedSpace; letI := M.isManifold
    ∀ (T : OrderedTriangulation M.W) (o : T.Orientation), T.IsInducedOrientation o M.orientation →
      (toTQFT.toFunctor.map (X := 𝟙_ S.Cob) (Y := 𝟙_ S.Cob) M.toClass).hom =
        T.stateSum N o W W' μ • LinearMap.id
  sum_sq_ne_zero : (∑ i, μ i ^ 2) ≠ 0

variable (k : Type v) [Field k] {B : Type*} [Category B] [Preadditive B] [Linear k B]
  [MonoidalCategory B] [MonoidalPreadditive B] [MonoidalLinear k B] {I : Type*} [Fintype I]
  (V : I → B)

structure TuraevViroTQFT [LeftRigidCategory B] [PivotalCategory B] [IsSphericalFusion B k]
    (hV : IsSimpleRepresentatives k (Set.range V) ∧ Function.Injective V) where
  basis : ∀ a b c : I, Module.Basis (Fin (fusionRuleOf k V c a b)) k (V c ⟶ V a ⊗ V b)
  sixj : ∀ a b c d : I, Matrix (LeftLabel (fusionRuleOf k V) a b c d)
    (RightLabel (fusionRuleOf k V) a b c d) k
  isSixjSymbolsOf : IsSixjSymbolsOf k V basis sixj
  sixjInv : ∀ a b c d : I, Matrix (RightLabel (fusionRuleOf k V) a b c d)
    (LeftLabel (fusionRuleOf k V) a b c d) k
  sixjInv_spec : ∀ (a b c d : I) (y : RightLabel (fusionRuleOf k V) a b c d),
    basis a y.1 d y.2.1 ≫ V a ◁ basis b c y.1 y.2.2 ≫ (α_ _ _ _).inv =
      ∑ x, sixjInv a b c d y x • (basis x.1 c d x.2.1 ≫ basis a b x.1 x.2.2 ▷ V c)
  sqrtDim : I → k
  sqrtDim_sq : ∀ i, sqrtDim i ^ 2 = unitScalar B k (leftDim (V i))
  toStateSumTQFT : StateSumTQFT S (fusionRuleOf k V) (normalizedSixj sqrtDim sixj)
    (fun a b c d => (normalizedSixj sqrtDim (fun a b c d => (sixjInv a b c d)ᵀ) a b c d)ᵀ)
    fun i => unitScalar B k (leftDim (V i))

end SixjStateSum
