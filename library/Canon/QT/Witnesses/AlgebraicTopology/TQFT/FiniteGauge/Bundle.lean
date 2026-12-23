import Canon.AlgebraicTopology.TQFT.FiniteGauge.Bundle
import Canon.AlgebraicTopology.TQFT.FiniteGauge.Bundle.Sanity
import Mathlib.Topology.Instances.ZMod


open MulOpposite PrincipalBundle

noncomputable section

namespace QT.Witnesses.AlgebraicTopology.TQFT.FiniteGauge.Bundle

def foldTwist (b : Bool) : Multiplicative (ZMod 2) :=
  if b then Multiplicative.ofAdd 1 else 1

def foldBundleMap :
    BundleMap (trivialBundle (Γ := Multiplicative (ZMod 2)) Bool)
      (trivialBundle (Γ := Multiplicative (ZMod 2)) PUnit) where
  toFun := ⟨fun x : Bool × Multiplicative (ZMod 2) => (PUnit.unit, foldTwist x.1 * x.2),
    continuous_of_discreteTopology⟩
  baseMap := ContinuousMap.const Bool PUnit.unit
  proj_comp _ := rfl
  map_smul _ _ := Prod.ext rfl (mul_assoc _ _ _).symm

theorem foldBundleMap_not_injective : ¬ Function.Injective foldBundleMap.toFun := by
  intro h
  have := @h (false, Multiplicative.ofAdd 1) (true, 1) (by decide)
  simp at this

end QT.Witnesses.AlgebraicTopology.TQFT.FiniteGauge.Bundle
