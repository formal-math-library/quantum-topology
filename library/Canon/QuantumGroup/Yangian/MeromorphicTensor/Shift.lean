/-
Maps of modules into shifted and rotated modules.
-/
import Canon.QuantumGroup.QuantumAffine
import Canon.QuantumGroup.Yangian.DrinfeldTensor

/-!
# Maps into shifted and rotated modules

The translations `τ_a` of the plane act on the Yangian, `y(u) ↦ y(u - a)`, and the dilations on the
quantum loop algebra, `Y(z) ↦ Y(z / ζ)`.  A linear map is a map into the pullback of a module
along one of these automorphisms when it carries each generator to the image of that generator.

## Main definitions

* `StatementNotions.MeromorphicTensor.IsShiftMap C ħ a f`: `f` is a map of Yangian modules
  `M → N(a)`.
* `StatementNotions.MeromorphicTensor.IsRotationMap C q ζ f`: `f` is a map of quantum loop modules
  `M → N(ζ)`.
-/

noncomputable section

universe u v w

namespace StatementNotions.MeromorphicTensor

open QuantumGroup

variable {I : Type u} (C : CartanDatum I)

/-- The linear map `f` is a map of Yangian modules `M → N(a)`, where `N(a)` is the pullback of `N`
along the shift automorphism `τ_a(y_r) = ∑_{k ≤ r} (r choose k) a^(r-k) y_k` for `y` one of `ξ_i`,
`x^±_i`, that is `y(u) ↦ y(u - a)`: it carries the action of each generator to that of its image.

See more: gautam-toledano-laredo-meromorphic-tensor-equivalence p.14 -/
structure IsShiftMap (ħ : ℂ) {M : Type v} [AddCommGroup M] [Module ℂ M]
    [Module (Yangian C ħ) M] [IsScalarTower ℂ (Yangian C ħ) M] {N : Type w} [AddCommGroup N]
    [Module ℂ N] [Module (Yangian C ħ) N] [IsScalarTower ℂ (Yangian C ħ) N] (a : ℂ)
    (f : M →ₗ[ℂ] N) : Prop where
  /-- The commuting generators are shifted by `a`. -/
  xi_apply (i : I) (r : ℕ) (m : M) :
    f (Yangian.xi C ħ i r • m) = Yangian.shiftedOp (fun k => Yangian.xi C ħ i k • f m) a r
  /-- The raising and lowering generators are shifted by `a`. -/
  x_apply (s : Bool) (i : I) (r : ℕ) (m : M) :
    f (Yangian.x C ħ s i r • m) = Yangian.shiftedOp (fun k => Yangian.x C ħ s i k • f m) a r

/-- The linear map `f` is a map of quantum loop modules `M → N(ζ)`, where `N(ζ)` is the pullback
of `N` along the loop rotation `Y_k ↦ ζ^k Y_k` for `Y` one of `Ψ^±_i`, `X^±_i`: it carries the
action of each generator to that of its image.

See more: gautam-toledano-laredo-meromorphic-tensor-equivalence p.15
Convention: `Ψ^±_{i,±n}` is `φ^±_{i,±n}`; the central `c^{1/2}`, which is `1` in the source's algebra, is fixed by the rotation. -/
structure IsRotationMap (q : ℂˣ) {M : Type v} [AddCommGroup M] [Module ℂ M]
    [Module (QuantumAffine C q) M] [IsScalarTower ℂ (QuantumAffine C q) M] {N : Type w}
    [AddCommGroup N] [Module ℂ N] [Module (QuantumAffine C q) N]
    [IsScalarTower ℂ (QuantumAffine C q) N] (ζ : ℂˣ) (f : M →ₗ[ℂ] N) : Prop where
  /-- The central element is fixed. -/
  cHalf_apply (m : M) : f (QuantumAffine.cHalf C q 1 • m) = QuantumAffine.cHalf C q 1 • f m
  /-- The Cartan currents are rotated by `ζ`. -/
  phi_apply (s : ℤˣ) (i : I) (n : ℕ) (m : M) :
    f (QuantumAffine.phi C q s i ((s : ℤ) * n) • m) =
      (ζ : ℂ) ^ ((s : ℤ) * n) • QuantumAffine.phi C q s i ((s : ℤ) * n) • f m
  /-- The raising and lowering currents are rotated by `ζ`. -/
  x_apply (s : ℤˣ) (i : I) (k : ℤ) (m : M) :
    f (QuantumAffine.x C q s i k • m) = (ζ : ℂ) ^ k • QuantumAffine.x C q s i k • f m

end StatementNotions.MeromorphicTensor

end
