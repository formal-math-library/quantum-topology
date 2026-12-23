import Canon.RepresentationTheory.RepresentationRing
import Mathlib.Topology.Instances.ZMod

/-!
# The virtual representations `γ = 1 - σ` and `δ = σ - 1` of `ℤ/2`

The group `ℤ/2` is `Multiplicative (ZMod 2)` with the discrete topology, and `RO(ℤ/2)` is
`FDRep.realRepresentationRing (Multiplicative (ZMod 2))`.  The two classes of the title are
given together, as the pair `FDRep.realRepresentationRing.gammaDelta`.
-/

namespace Representation

/-- The real sign representation of `ℤ/2` on `ℝ`: the class of `k` acts as multiplication by
`(-1) ^ k`, so the generator acts by `-1`. -/
noncomputable def signZTwo : Representation ℝ (Multiplicative (ZMod 2)) ℝ where
  toFun g := (-1 : ℝ) ^ (Multiplicative.toAdd g).val • LinearMap.id
  map_one' := by
    rw [toAdd_one, ZMod.val_zero, pow_zero, one_smul]
    rfl
  map_mul' g h := by
    rw [toAdd_mul, ZMod.val_add, ← neg_one_pow_eq_pow_mod_two, pow_add]
    exact LinearMap.ext fun x => mul_assoc _ _ x

end Representation

namespace FDRep.realRepresentationRing

/-- The virtual representations `γ = 1 - σ` and `δ = σ - 1` of `ℤ/2`, as the pair `(γ, δ)` of
elements of the real representation ring `RO(ℤ/2)`: here `1` is the class of the trivial
representation on `ℝ` and `σ` is the class of the sign representation on `ℝ`.

The twists `X^γ` and `X^δ` of a `ℤ/2`-spectrum by these classes are `GSpectrum.gammaTwist` and
`GSpectrum.deltaTwist`; `GSpectrum.naturalAction` takes the classes themselves.

See more: freed-hopkins-reflection-positivity-invertible-phases p.47
See more: freed-hopkins-reflection-positivity-invertible-phases p.47
Convention: the two classes are given together as the ordered pair (γ, δ); ℤ/2 is the discrete group `Multiplicative (ZMod 2)`, for which RO is the whole Grothendieck ring of finite-dimensional real representations. -/
noncomputable def gammaDelta :
    realRepresentationRing (Multiplicative (ZMod 2)) ×
      realRepresentationRing (Multiplicative (ZMod 2)) :=
  (ofRep (Representation.trivial ℝ (Multiplicative (ZMod 2)) ℝ) (fun _ => continuous_const) -
      ofRep Representation.signZTwo (fun _ => continuous_of_discreteTopology),
    ofRep Representation.signZTwo (fun _ => continuous_of_discreteTopology) -
      ofRep (Representation.trivial ℝ (Multiplicative (ZMod 2)) ℝ) (fun _ => continuous_const))

end FDRep.realRepresentationRing
