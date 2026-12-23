import Canon.Subfactor.CentralVectors
import Canon.Subfactor.TensorPowerToTower

/-!
# The space `V_k` of central vectors over a Jones tower

Let `T`, `e`, `tr` be the Jones tower of an inclusion `N ⊆ M` of factors of type II₁ of finite
index, so that `T 0 ⊆ T 1` is a copy of `N ⊆ M` and `T k` is Jones's `M_(k - 1)`. The tensor
power `M ⊗_N ⋯ ⊗_N M` with `k` factors is an `N`-`N` bimodule, and its central vectors, those `ξ`
with `n ξ = ξ n` for every `n` in `N`, form the space `V_k`. Jones's map `θ`
(`Subfactor.tensorPowerToTower`) carries `V_k` onto the relative commutant `N' ∩ M_(k - 1)`.

## Main definitions

* `Subfactor.towerCentralVectors h k`: the space `V_k` of the Jones tower `h`.
-/

namespace Subfactor

open scoped TensorProduct
open MulOpposite

universe u

variable {B : Type u} [Ring B] [StarRing B] [Algebra ℂ B] [StarModule ℂ B]
  {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {N M : VonNeumannAlgebra H} {T : ℕ → StarSubalgebra ℂ B} {e : ℕ → B} {tr : B →ₗ[ℂ] ℂ}

/-- The space `V_k` of `N`-central vectors of the Jones tower `T`, `e`, `tr` of an inclusion
`N ⊆ M` of factors of type II₁ of finite index, for a positive integer `k`: the complex vector
space of the central vectors of the `N`-`N` bimodule `M ⊗_N M ⊗_N ⋯ ⊗_N M` with `k` factors `M`,
that is, of the vectors `ξ` of the tensor power with `n ξ = ξ n` for every `n` in `N`, where
`n ξ` multiplies the first factor by `n` on the left and `ξ n` multiplies the last factor by `n`
on the right. It is a subspace of the domain of Jones's map `θ` onto the level `M_(k - 1)`.

See more: jones-planar-algebras-i p.83
See more: jones-planar-algebras-i p.86
See more: jones-planar-algebras-i p.83
Convention: `N ⊆ M` is the copy `T 0 ⊆ T 1` inside the tower, as for `Subfactor.tensorPowerToTower`, so the tensor power is `Subfactor.TensorPower (baseLevel T) k`, the algebraic one; the space depends on the tower only through these two levels. -/
def towerCentralVectors (_h : IsJonesTower N M T e tr) (k : ℕ+) :
    Submodule ℂ (TensorPower (baseLevel T) k) where
  carrier := {ξ | ∀ n : baseLevel T,
    ((n : T 1) ⊗ₜ[ℂ] op (1 : T 1)) • ξ = ((1 : T 1) ⊗ₜ[ℂ] op (n : T 1)) • ξ}
  add_mem' := fun hs ht n => by rw [smul_add, smul_add, hs n, ht n]
  zero_mem' := fun n => by rw [smul_zero, smul_zero]
  smul_mem' := fun c t ht n => by
    rw [smul_comm ((n : T 1) ⊗ₜ[ℂ] op (1 : T 1)) c t,
      smul_comm ((1 : T 1) ⊗ₜ[ℂ] op (n : T 1)) c t, ht n]

end Subfactor
