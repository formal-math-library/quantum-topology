/-
Left, right and iterated dual modules over a Hopf algebra with invertible antipode.
-/
import Mathlib.Algebra.Category.ModuleCat.Basic
import Mathlib.LinearAlgebra.Dual.Defs
import Mathlib.RingTheory.HopfAlgebra.Convolution

/-!
# Dual modules over a Hopf algebra

For a module `X` over a Hopf algebra `H` over a field `k`, the space `X* = Hom_k(X, k)` carries
two structures of `H`-module: in the left dual `∨X` an element `h` acts on a functional through
the antipode `γ` of `H`, in the right dual `X^∨` through the inverse of the antipode.  Taking
right duals `m` times, or left duals `-m` times, gives the module `X^(m∨)` for every integer `m`.

## Main definitions

* `HopfAlgebra.HModule k H`: the modules over the `k`-algebra `H`, each given as a `k`-module with
  an algebra homomorphism from `H` to its endomorphisms.
* `HopfAlgebra.HModule.leftDual X`, `HopfAlgebra.HModule.rightDual hS X`: the two duals.
* `HopfAlgebra.HModule.iterDual hS X m`: the module `X^(m∨)`.
-/

universe u v w

namespace HopfAlgebra

/-- A module over the `k`-algebra `H`, given as a `k`-module `X` together with a homomorphism of
`k`-algebras from `H` to the `k`-linear endomorphisms of `X`; the element `h` acts by the image
of `h`.  The underlying `k`-module lies in any universe that contains that of `k`, so that its
dual lies in the same universe. -/
def HModule (k : Type u) (H : Type v) [CommRing k] [Ring H] [Algebra k H] :
    Type (max (max u w + 1) v) :=
  Σ X : ModuleCat.{max u w} k, H →ₐ[k] Module.End k X

namespace HModule

section Basic

variable {k : Type u} {H : Type v} [CommRing k] [Ring H] [Algebra k H]

/-- The underlying `k`-module of a module over `H`. -/
abbrev carrier (X : HModule.{u, v, w} k H) : Type (max u w) := X.1

/-- The action of `H` on a module, as a homomorphism of algebras to the endomorphisms. -/
abbrev ρ (X : HModule.{u, v, w} k H) : H →ₐ[k] Module.End k X.carrier := X.2

/-- The module over `H` on the `k`-module `X` with the action `ρ`. -/
abbrev of (X : Type (max u w)) [AddCommGroup X] [Module k X] (ρ : H →ₐ[k] Module.End k X) :
    HModule.{u, v, w} k H :=
  ⟨ModuleCat.of k X, ρ⟩

end Basic

variable {k : Type u} {H : Type v} [Field k] [Ring H] [HopfAlgebra k H]

/-- The dual space `X*` of an `H`-module `X`, with `h` acting on a functional `ξ` by
`(h.ξ)(x) = ξ(σ(h).x)`, for a linear map `σ` of `H` that fixes `1` and reverses products. -/
noncomputable def dualAlong (σ : H →ₗ[k] H) (h1 : σ 1 = 1)
    (hmul : ∀ a b, σ (a * b) = σ b * σ a) (X : HModule.{u, v, w} k H) : HModule.{u, v, w} k H :=
  of (Module.Dual k X.carrier)
    { toFun a := (X.ρ (σ a)).dualMap
      map_one' := LinearMap.ext fun ξ => LinearMap.ext fun x => by
        simp only [h1, map_one, LinearMap.dualMap_apply, Module.End.one_apply]
      map_mul' a b := LinearMap.ext fun ξ => LinearMap.ext fun x => by
        simp only [hmul, map_mul, LinearMap.dualMap_apply, Module.End.mul_apply]
      map_zero' := LinearMap.ext fun ξ => LinearMap.ext fun x => by
        simp only [map_zero, LinearMap.dualMap_apply, LinearMap.zero_apply]
      map_add' a b := LinearMap.ext fun ξ => LinearMap.ext fun x => by
        simp only [map_add, LinearMap.dualMap_apply, LinearMap.add_apply]
      commutes' c := LinearMap.ext fun ξ => LinearMap.ext fun x => by
        simp only [Algebra.algebraMap_eq_smul_one, map_smul, h1, map_one,
          LinearMap.dualMap_apply, LinearMap.smul_apply, Module.End.one_apply, smul_eq_mul] }

/-- The left dual `∨X` of an `H`-module `X`: the dual space `X*` with
`(h.ξ)(x) = ξ(γ(h).x)`, where `γ` is the antipode of `H`. -/
noncomputable def leftDual (X : HModule.{u, v, w} k H) : HModule.{u, v, w} k H :=
  dualAlong (antipode k) antipode_one antipode_mul_antidistrib X

/-- The inverse of a bijective antipode, as a linear map. -/
noncomputable def antipodeInv (hS : Function.Bijective (antipode k : H →ₗ[k] H)) : H →ₗ[k] H :=
  (LinearEquiv.ofBijective (antipode k) hS).symm.toLinearMap

/-- The antipode of the value of its inverse. -/
theorem antipode_antipodeInv (hS : Function.Bijective (antipode k : H →ₗ[k] H)) (y : H) :
    antipode k (antipodeInv hS y) = y :=
  (LinearEquiv.ofBijective (antipode k) hS).apply_symm_apply y

/-- The right dual `X^∨` of a module `X` over a Hopf algebra `H` whose antipode `γ` is
invertible: the dual space `X*` with `(h.ξ)(x) = ξ(γ⁻¹(h).x)`. -/
noncomputable def rightDual (hS : Function.Bijective (antipode k : H →ₗ[k] H))
    (X : HModule.{u, v, w} k H) : HModule.{u, v, w} k H :=
  dualAlong (antipodeInv hS)
    (hS.1 (by rw [antipode_antipodeInv, antipode_one]))
    (fun a b => hS.1 (by
      rw [antipode_antipodeInv, antipode_mul_antidistrib, antipode_antipodeInv,
        antipode_antipodeInv]))
    X

/-- The iterated dual `X^(m∨)` of a module `X` over a Hopf algebra `H` over a field `k` whose
antipode `γ` is invertible, for an integer `m`.  The module `X^(0∨)` is `X`; for `m > 0` it is the
right dual taken `m` times, where the right dual `X^∨` is the space `X*` of linear functionals
with `(h.ξ)(x) = ξ(γ⁻¹(h).x)`; for `m < 0` it is the left dual taken `-m` times, where the left
dual `∨X` is `X*` with `(h.ξ)(x) = ξ(γ(h).x)`.  So `X^(1∨) = X^∨` and `X^(-1∨) = ∨X`.

The modules `(∨X)^∨` and `∨(X^∨)` are not identified with `X` by this definition; evaluation is
an isomorphism of `X` onto each of them exactly when `X` is finite-dimensional.

See more: lyubashenko-invariants-mcg p.3; lyubashenko-invariants-mcg p.3 -/
noncomputable def iterDual (hS : Function.Bijective (antipode k : H →ₗ[k] H))
    (X : HModule.{u, v, w} k H) : ℤ → HModule.{u, v, w} k H
  | Int.ofNat n => (rightDual hS)^[n] X
  | Int.negSucc n => leftDual^[n + 1] X

end HModule

end HopfAlgebra
