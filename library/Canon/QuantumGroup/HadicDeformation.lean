/-
Deformations of modules of a Lie algebra to weight representations of the h-adic quantum group.
-/
import Mathlib.Algebra.Lie.Basis.Basic
import Mathlib.Algebra.Lie.Semisimple.Basic
import Mathlib.LinearAlgebra.FiniteDimensional.Defs
import Canon.QuantumGroup.HadicWeightRep

/-!
# Deformations of a module of a Lie algebra to the h-adic quantum group

Let `𝔤` be a complex semisimple Lie algebra of finite dimension with Chevalley generators `h i`, `e i`, `f i` and Cartan
subalgebra `𝔥`, and let `V` be a module of `𝔤`.  At `ħ = 0` the h-adic quantum group `U_ħ(𝔤)` is
the enveloping algebra of `𝔤`, and a module of `U_ħ(𝔤)` that is free over the ring `ℂ⟦X⟧` of
formal power series in `ħ = X` is a deformation of `V` when its reduction modulo `ħ` is `V`.

## Main definitions

* `QuantumGroup.HadicWeightRep.IsDeformation b M V π`: the weight representation `M` of the
  h-adic quantum group deforms the module `V` of the Lie algebra, along the reduction `π`.
-/

open PowerSeries

namespace QuantumGroup.HadicWeightRep

variable {g : Type*} [LieRing g] [LieAlgebra ℂ g] {ι : Type*} [Fintype ι] [DecidableEq ι]
  {H : LieSubalgebra ℂ g} {Λ : AddSubgroup (Module.Dual ℂ H)}
  {B : LinearMap.BilinForm ℂ (Module.Dual ℂ H)}

/-- The weight representation `M` of the h-adic quantum group `U_ħ(𝔤)` is a **deformation of the
module** `V` of the semisimple Lie algebra `𝔤`, of finite dimension, along the map `π : M → V`.  Here `𝔤` has Chevalley
generators `h i`, `e i`, `f i` and Cartan subalgebra `𝔥`, the simple roots `α i` of the quantum
group are those of `𝔤`, and `M` is free of finite rank over the ring `ℂ⟦X⟧` of formal power
series in `ħ = X`.  The map `π` is reduction modulo `ħ`: it is additive with
`π (a • m) = a(0) • π m` for a power series `a` with constant coefficient `a(0)`, it is onto and
it vanishes only on `ħ M`, so that it identifies `M / ħ M` with `V`; and it carries the
operators `H x`, `E i` and `F i` of `M` to the action on `V` of `x` in `𝔥`, of `e i` and of
`f i`.  For every `i` the elements `h i`, `e i`, `f i` form an `sl₂`-triple, `h i = ⁅e i, f i⁆`
being the coroot of the simple root `α i`.  The form `B` of the quantum group is a form of `𝔤`:
every simple root has a square length `(α i, α i)` that is not zero, and
`(l, α i) = (α i, α i) / 2 * l (h i)` for every linear form `l` on `𝔥`, so that the coroot of
`α i` for the form is `h i` and the quantum group has the Cartan matrix of `𝔤`.

See more: egno-tensor-categories p.286
Convention: `b` is Mathlib's `LieAlgebra.Basis`: Chevalley generators `h i`, `e i`, `f i`, roots `α i = b.baseSupp i`, coroots `b.h' i = h i`. `𝔤` semisimple (simple in the source). `M` free over `ℂ⟦X⟧`, `M/XM ≅ V`, so the same weights; `B` of any scale: half the invariant form: `q = exp (ħ/2)`. -/
def IsDeformation [FiniteDimensional ℂ g] [LieAlgebra.IsSemisimple ℂ g]
    (b : LieAlgebra.Basis ι H) [IsCartanForm B b.baseSupp]
    [Fact (∀ i, b.baseSupp i ∈ Λ)] (M : HadicWeightRep Λ B b.baseSupp) (V : Type*)
    [AddCommGroup V] [Module ℂ V] [LieRingModule g V] [LieModule ℂ g V]
    (π : M.M →ₛₗ[(constantCoeff : ℂ⟦X⟧ →+* ℂ)] V) : Prop :=
  Function.Surjective π ∧ (∀ m, π m = 0 → ∃ m', m = (X : ℂ⟦X⟧) • m') ∧
    (∀ (x : H) (m : M.M), π (M.H x m) = ⁅(x : g), π m⁆) ∧
    (∀ i (m : M.M), π (M.E i m) = ⁅b.e i, π m⁆) ∧ (∀ i (m : M.M), π (M.F i m) = ⁅b.f i, π m⁆) ∧
    ∀ i, IsSl2Triple ((b.h' i : H) : g) (b.e i) (b.f i) ∧
      B (b.baseSupp i) (b.baseSupp i) ≠ 0 ∧ ∀ l : Module.Dual ℂ H,
      pairing B l (b.baseSupp i) = B (b.baseSupp i) (b.baseSupp i) / 2 * l (b.h' i)

end QuantumGroup.HadicWeightRep
