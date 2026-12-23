import Canon.Published.Burau.BigelowBraids
import Canon.Lemmas.Braid.Perm
import Canon.Lemmas.Burau.BigelowKernel

/-!
# Tests for Bigelow's braids on five strands

* The commutator of the two braids is a non-trivial element of the kernel of the reduced Burau
  representation.
* The first braid exchanges the end points of two strands, and the second one is pure.
-/

namespace Published.Burau

namespace BigelowBraidsSanity

open Braid.BraidGroup

/-- The first braid in terms of its word. -/
theorem mk_bigelowA : mk 5 (FreeGroup.mk _root_.Burau.bigelowA) = bigelowA := by
  rfl

/-- The second braid in terms of its word. -/
theorem mk_bigelowB : mk 5 (FreeGroup.mk _root_.Burau.bigelowB) = bigelowB := by
  rfl

/-- The matrices of the two braids in the reduced Burau representation commute. -/
theorem reducedBurau_commute :
    _root_.Burau.reducedBurau 5 (bigelowA * bigelowB) =
      _root_.Burau.reducedBurau 5 (bigelowB * bigelowA) :=
  _root_.Burau.reducedBurau_bigelow_comm le_rfl

/-- The two braids do not commute. -/
theorem mul_ne_mul : bigelowA * bigelowB ≠ bigelowB * bigelowA :=
  _root_.Burau.bigelow_not_comm le_rfl

/-- The commutator of the two braids is a non-trivial element of the kernel of the reduced Burau
representation. -/
theorem commutator_mem_ker :
    bigelowA⁻¹ * bigelowB⁻¹ * bigelowA * bigelowB ∈ (_root_.Burau.reducedBurau 5).ker ∧
      bigelowA⁻¹ * bigelowB⁻¹ * bigelowA * bigelowB ≠ 1 := by
  have h : bigelowA⁻¹ * bigelowB⁻¹ * bigelowA * bigelowB =
      (bigelowB * bigelowA)⁻¹ * (bigelowA * bigelowB) := by group
  rw [h, MonoidHom.mem_ker, map_mul, map_inv, reducedBurau_commute, inv_mul_cancel]
  exact ⟨rfl, fun e => mul_ne_mul (inv_mul_eq_one.1 e).symm⟩

/-- The first braid is a half twist: it exchanges the end points of two strands. -/
theorem toPerm_bigelowA : toPerm 5 bigelowA = Equiv.swap 1 3 := by
  simp only [bigelowA, straightenA, map_mul, map_inv, map_pow, toPerm_σ_eq_swap]
  decide +kernel

/-- The second braid is pure: every strand ends where it starts. -/
theorem toPerm_bigelowB : toPerm 5 bigelowB = 1 := by
  simp only [bigelowB, straightenB, map_mul, map_inv, map_pow, toPerm_σ_eq_swap]
  decide +kernel

end BigelowBraidsSanity

end Published.Burau
