import Canon.Subfactor.Bimodule
import Canon.Subfactor.RenormalizedProduct
import Canon.Lemmas.Subfactor.RenormalizedProductComm
import Canon.Lemmas.Subfactor.TensorPower
import Canon.Lemmas.Subfactor.WordProduct
import Mathlib.LinearAlgebra.Multilinear.Basic

/-!
# The map `θ` from the tensor powers over `N` to the levels of the Jones tower

Let `T`, `e`, `tr` be the Jones tower of an inclusion `N ⊆ M` of factors of type II₁ of finite
index, so that `T 0 ⊆ T 1` is a copy of `N ⊆ M` and `T (k + 1)` is Jones's `M_k`. Jones's map `θ`
sends a tensor `x_0 ⊗ x_1 ⊗ ⋯ ⊗ x_k` of the tensor power of `M` over `N` with `k + 1` factors to
the element `x_0 v_1 x_1 v_2 ⋯ v_k x_k` of `M_k`, where `v_i = E i ⋯ E 1` is the descending
product of the renormalised Jones projections. It is through `θ` that the central vectors of the
tensor powers are identified with the higher relative commutants.

## Main definitions

* `Subfactor.baseLevel T`: the level `T 0` as a subalgebra of the algebra `T 1`.
* `Subfactor.towerWord h k`: the multilinear map `(x_0, …, x_k) ↦ x_0 v_1 x_1 ⋯ v_k x_k`.
* `Subfactor.tensorPowerToTower h k`: the map `θ` on the tensor power with `k + 1` factors.
-/

namespace Subfactor

universe u

variable {B : Type u} [Ring B] [StarRing B] [Algebra ℂ B] [StarModule ℂ B]
  {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {N M : VonNeumannAlgebra H} {T : ℕ → StarSubalgebra ℂ B} {e : ℕ → B} {tr : B →ₗ[ℂ] ℂ}

/-- The level `T 0` of a tower of star-subalgebras, as a subalgebra of the algebra `T 1`: the
elements of `T 1` that lie in `T 0`. -/
def baseLevel (T : ℕ → StarSubalgebra ℂ B) : Subalgebra ℂ (T 1) :=
  Subalgebra.comap (T 1).subtype.toAlgHom (T 0).toSubalgebra

/-- The word `x_0 * v_1 * x_1 * v_2 * ⋯ * v_k * x_k` of the level `T (k + 1)` of a Jones tower,
as a multilinear map of `x_0, …, x_k` in `T 1`: the product, in the order of the indices, of the
elements `v_i * x_i`, where `v_i = renormalizedProduct h i` and `v_0 = 1`. -/
noncomputable def towerWord (h : IsJonesTower N M T e tr) (k : ℕ) :
    MultilinearMap ℂ (fun _ : Fin (k + 1) => T 1) (T (k + 1)) :=
  (MultilinearMap.mkPiAlgebraFin ℂ (k + 1) (T (k + 1))).compLinearMap fun i =>
    (LinearMap.mulLeft ℂ
        (StarSubalgebra.inclusion (h.isAlgebraic.mono_le (Nat.succ_le_succ (Nat.le_of_lt_succ i.2)))
          (renormalizedProduct h i))).comp
      (StarSubalgebra.inclusion
        (h.isAlgebraic.mono_le (Nat.succ_le_succ k.zero_le))).toAlgHom.toLinearMap

/-- The word is balanced over `T 0`: an element of `T 0` can be moved from the right of `x_i` to
the left of `x_(i + 1)`, because it commutes with `v_(i + 1)`. -/
theorem towerWord_balanced (h : IsJonesTower N M T e tr) (k : ℕ) (m : Fin (k + 1) → T 1)
    (i : Fin k) (n : baseLevel T) :
    towerWord h k (Function.update m i.castSucc (m i.castSucc * n)) =
      towerWord h k (Function.update m i.succ (n * m i.succ)) := by
  have hcomm : StarSubalgebra.inclusion
        (h.isAlgebraic.mono_le (Nat.succ_le_succ (Nat.le_of_lt_succ i.succ.2)))
        (renormalizedProduct h i.succ) *
      StarSubalgebra.inclusion (h.isAlgebraic.mono_le (Nat.succ_le_succ k.zero_le)) (n : T 1) =
      StarSubalgebra.inclusion (h.isAlgebraic.mono_le (Nat.succ_le_succ k.zero_le)) (n : T 1) *
        StarSubalgebra.inclusion
          (h.isAlgebraic.mono_le (Nat.succ_le_succ (Nat.le_of_lt_succ i.succ.2)))
          (renormalizedProduct h i.succ) :=
    Subtype.ext (show (renormalizedProduct h i.succ : B) * ((n : T 1) : B) =
      ((n : T 1) : B) * (renormalizedProduct h i.succ : B) from
        renormalizedProduct_mul_comm h _ n.2)
  have key := prod_ofFn_mul_update_eq
    (fun j : Fin (k + 1) => StarSubalgebra.inclusion
      (h.isAlgebraic.mono_le (Nat.succ_le_succ (Nat.le_of_lt_succ j.2))) (renormalizedProduct h j))
    (fun j => StarSubalgebra.inclusion (h.isAlgebraic.mono_le (Nat.succ_le_succ k.zero_le)) (m j))
    i (StarSubalgebra.inclusion (h.isAlgebraic.mono_le (Nat.succ_le_succ k.zero_le)) (n : T 1))
    hcomm
  simp only [towerWord, MultilinearMap.compLinearMap_apply, MultilinearMap.mkPiAlgebraFin_apply,
    LinearMap.comp_apply, LinearMap.mulLeft_apply]
  have hu : ∀ (c : Fin (k + 1)) (x : T 1) (j : Fin (k + 1)),
      (StarSubalgebra.inclusion
          (h.isAlgebraic.mono_le (Nat.succ_le_succ k.zero_le))).toAlgHom.toLinearMap
          (Function.update m c x j) =
        Function.update (fun j => StarSubalgebra.inclusion
          (h.isAlgebraic.mono_le (Nat.succ_le_succ k.zero_le)) (m j)) c
          (StarSubalgebra.inclusion (h.isAlgebraic.mono_le (Nat.succ_le_succ k.zero_le)) x) j :=
    fun c x j => Function.apply_update (fun _ => StarSubalgebra.inclusion
      (h.isAlgebraic.mono_le (Nat.succ_le_succ k.zero_le))) m c x j
  simp only [hu, map_mul]
  exact key

/-- Jones's map `θ` from the tensor power `M ⊗_N M ⊗_N ⋯ ⊗_N M` with `k + 1` factors to the level
`M_k` of the Jones tower `T`, `e`, `tr` of `N ⊆ M`: the linear map that sends
`x_0 ⊗ x_1 ⊗ ⋯ ⊗ x_k` to `x_0 * v_1 * x_1 * v_2 * ⋯ * v_k * x_k`, where
`v_i = E i * E (i - 1) * ⋯ * E 1` is the descending product of the renormalised Jones
projections `E j = δ • e j`. For `k = 0` it is the identity of `M`.

See more: jones-planar-algebras-i p.83
Convention: `N ⊆ M` is the copy `T 0 ⊆ T 1` inside the tower, the level `T (k + 1)` is Jones's `M_k`, and the tensor power with `k + 1` factors is `Subfactor.TensorPower (baseLevel T) (k + 1)`, which is `Subfactor.TensorPowerSucc (baseLevel T) k`; that the map is well defined on the tensor power over `N` rests on `v_i` commuting with `N`. -/
noncomputable def tensorPowerToTower (h : IsJonesTower N M T e tr) (k : ℕ) :
    TensorPowerSucc (baseLevel T) k →ₗ[ℂ] T (k + 1) :=
  TensorPowerSucc.lift (baseLevel T) k (towerWord h k) (towerWord_balanced h k)

end Subfactor
