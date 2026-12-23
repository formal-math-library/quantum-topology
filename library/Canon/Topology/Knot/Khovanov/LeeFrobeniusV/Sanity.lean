import Canon.Topology.Knot.Khovanov.LeeFrobeniusV
import Canon.Topology.Knot.Khovanov.FrobeniusV
import Canon.Topology.Knot.Khovanov.Lee.Widening.Agreement
import Canon.Khovanov.Lee
import Mathlib.Tactic.Module

/-!
# Tests for Lee's TQFT `A′`

`A′` lives on the dual numbers `ℚ[ε]`, with `v₊ = 1` and `v₋ = ε`. The tests give

* the values of the four maps on the basis, as the source prints them;
* the unit and the counit are those of Khovanov's `A`, the merge and the split are not: they
  differ from those of `A` by `v₋ ⊗ v₋ ↦ v₊` and by `v₋ ↦ v₊ ⊗ v₊`;
* the laws of a commutative Frobenius algebra, and the algebra `ℚ[x]/(x² - 1)`;
* Lee's generators `a = v₋ + v₊` and `b = v₋ - v₊`, which diagonalise the merge and the split
  and form a basis;
* the values of the closed surfaces of genus `0`, `1`, `2`, `3`: `0`, `2`, `0`, `8`;
* the merge and the split have the structure constants from which the differential of Lee's
  complex `CKh′` of a link diagram is built (`KhovanovB.leeDifferential`), and they are the
  maps `Khovanov.Lee.mul` and `Khovanov.Lee.comul`.
-/

namespace Khovanov.LeeFrobeniusVSanity

open scoped TensorProduct
open DualNumber (eps)

section Values

/-- `ι(1) = v₊`. -/
theorem unit_one : leeFrobeniusV.1 1 = 1 := by
  simp [leeFrobeniusV]

/-- `m′(u ⊗ w)` is the product of `u` and `w` in `ℚ[ε]` plus the product of their coefficients
of `v₋`, times `v₊`. -/
theorem mul_tmul (u w : DualNumber ℚ) :
    leeFrobeniusV.2.1 (u ⊗ₜ[ℚ] w) = u * w + (u.snd * w.snd) • (1 : DualNumber ℚ) := by
  simp [leeFrobeniusV]

/-- The values of the merge on the basis: `m′(v₊ ⊗ v₊) = v₊`, `m′(v₋ ⊗ v₋) = v₊`,
`m′(v₊ ⊗ v₋) = v₋` and `m′(v₋ ⊗ v₊) = v₋`. -/
theorem mul_basis :
    leeFrobeniusV.2.1 ((1 : DualNumber ℚ) ⊗ₜ[ℚ] (1 : DualNumber ℚ)) = 1 ∧
      leeFrobeniusV.2.1 (eps ⊗ₜ[ℚ] (eps : DualNumber ℚ)) = 1 ∧
      leeFrobeniusV.2.1 ((1 : DualNumber ℚ) ⊗ₜ[ℚ] eps) = eps ∧
      leeFrobeniusV.2.1 (eps ⊗ₜ[ℚ] (1 : DualNumber ℚ)) = eps := by
  simp [mul_tmul]

/-- `Δ′(v₊) = v₊ ⊗ v₋ + v₋ ⊗ v₊`. -/
theorem comul_one : leeFrobeniusV.2.2.1 1 =
    (1 : DualNumber ℚ) ⊗ₜ[ℚ] eps + eps ⊗ₜ[ℚ] (1 : DualNumber ℚ) := by
  simp [leeFrobeniusV]

/-- `Δ′(v₋) = v₋ ⊗ v₋ + v₊ ⊗ v₊`. -/
theorem comul_eps : leeFrobeniusV.2.2.1 eps =
    eps ⊗ₜ[ℚ] (eps : DualNumber ℚ) + (1 : DualNumber ℚ) ⊗ₜ[ℚ] (1 : DualNumber ℚ) := by
  simp [leeFrobeniusV]

/-- The split of `r v₊ + s v₋`. -/
theorem comul_apply (u : DualNumber ℚ) : leeFrobeniusV.2.2.1 u =
    u.fst • ((1 : DualNumber ℚ) ⊗ₜ[ℚ] eps + eps ⊗ₜ[ℚ] (1 : DualNumber ℚ)) +
      u.snd • (eps ⊗ₜ[ℚ] (eps : DualNumber ℚ) + (1 : DualNumber ℚ) ⊗ₜ[ℚ] (1 : DualNumber ℚ)) := by
  simp [leeFrobeniusV]

/-- `ε(v₊) = 0` and `ε(v₋) = 1`. -/
theorem counit_basis : leeFrobeniusV.2.2.2 1 = 0 ∧ leeFrobeniusV.2.2.2 eps = 1 := by
  simp [leeFrobeniusV]

/-- The counit of `r v₊ + s v₋` is `s`. -/
theorem counit_apply (u : DualNumber ℚ) : leeFrobeniusV.2.2.2 u = u.snd :=
  rfl

end Values

section Khovanov

/-- The unit and the counit are the same maps as in Khovanov's TQFT `A`. -/
theorem unit_counit_eq_gradedFrobeniusV :
    leeFrobeniusV.1 = (gradedFrobeniusV ℚ).1 ∧ leeFrobeniusV.2.2.2 = (gradedFrobeniusV ℚ).2.2.2.1 :=
  ⟨rfl, rfl⟩

/-- The merge is not that of Khovanov's `A`: the two differ at `v₋ ⊗ v₋`, which `A′` sends to
`v₊` and `A` to `0`; they differ by the map `u ⊗ w ↦ (coefficient of v₋ in u) (coefficient of
v₋ in w) v₊`. -/
theorem mul_ne_gradedFrobeniusV :
    leeFrobeniusV.2.1 (eps ⊗ₜ[ℚ] (eps : DualNumber ℚ)) ≠
        (gradedFrobeniusV ℚ).2.1 (eps ⊗ₜ[ℚ] (eps : DualNumber ℚ)) ∧
      ∀ u w : DualNumber ℚ, leeFrobeniusV.2.1 (u ⊗ₜ[ℚ] w) =
        (gradedFrobeniusV ℚ).2.1 (u ⊗ₜ[ℚ] w) + (u.snd * w.snd) • (1 : DualNumber ℚ) := by
  refine ⟨?_, fun u w => ?_⟩
  · rw [mul_basis.2.1]
    simp [gradedFrobeniusV]
  · rw [mul_tmul]
    simp [gradedFrobeniusV]

/-- The split is not that of Khovanov's `A`: the two differ at `v₋`, where `A′` has the
further term `v₊ ⊗ v₊`; they agree at `v₊`. -/
theorem comul_ne_gradedFrobeniusV :
    leeFrobeniusV.2.2.1 eps = (gradedFrobeniusV ℚ).2.2.1 eps +
        (1 : DualNumber ℚ) ⊗ₜ[ℚ] (1 : DualNumber ℚ) ∧
      leeFrobeniusV.2.2.1 eps ≠ (gradedFrobeniusV ℚ).2.2.1 eps ∧
      leeFrobeniusV.2.2.1 1 = (gradedFrobeniusV ℚ).2.2.1 1 := by
  have h : leeFrobeniusV.2.2.1 eps = (gradedFrobeniusV ℚ).2.2.1 eps +
      (1 : DualNumber ℚ) ⊗ₜ[ℚ] (1 : DualNumber ℚ) := by
    simp [leeFrobeniusV, gradedFrobeniusV]
  refine ⟨h, fun h' => ?_, by simp [leeFrobeniusV, gradedFrobeniusV]⟩
  rw [h] at h'
  have h1 := congrArg (fun t => (LinearMap.mul' ℚ (DualNumber ℚ) t).fst) (add_eq_left.1 h')
  simp at h1

end Khovanov

section Laws

/-- Every vector is `r v₊ + s v₋`. -/
private theorem eq_fst_smul_one_add_snd_smul_eps (u : DualNumber ℚ) :
    u = u.fst • (1 : DualNumber ℚ) + u.snd • eps := by
  ext <;> simp

/-- The merge is associative and commutative, and `v₊ = ι(1)` is a unit for it. -/
theorem mul_laws (u w z : DualNumber ℚ) :
    leeFrobeniusV.2.1 (leeFrobeniusV.2.1 (u ⊗ₜ[ℚ] w) ⊗ₜ[ℚ] z) =
        leeFrobeniusV.2.1 (u ⊗ₜ[ℚ] leeFrobeniusV.2.1 (w ⊗ₜ[ℚ] z)) ∧
      leeFrobeniusV.2.1 (u ⊗ₜ[ℚ] w) = leeFrobeniusV.2.1 (w ⊗ₜ[ℚ] u) ∧
      leeFrobeniusV.2.1 (leeFrobeniusV.1 1 ⊗ₜ[ℚ] u) = u := by
  simp only [mul_tmul, unit_one]
  refine ⟨?_, ?_, ?_⟩ <;> ext <;> simp <;> ring

/-- Left counit law: `(ε ⊗ id) ∘ Δ′ = id`. -/
theorem counit_rTensor_comul (u : DualNumber ℚ) :
    TensorProduct.lid ℚ (DualNumber ℚ)
      (leeFrobeniusV.2.2.2.rTensor (DualNumber ℚ) (leeFrobeniusV.2.2.1 u)) = u := by
  rw [comul_apply]
  ext <;> simp [counit_apply]

/-- Right counit law: `(id ⊗ ε) ∘ Δ′ = id`. -/
theorem counit_lTensor_comul (u : DualNumber ℚ) :
    TensorProduct.rid ℚ (DualNumber ℚ)
      (leeFrobeniusV.2.2.2.lTensor (DualNumber ℚ) (leeFrobeniusV.2.2.1 u)) = u := by
  rw [comul_apply]
  ext <;> simp [counit_apply]

/-- Coassociativity: `(Δ′ ⊗ id) ∘ Δ′ = (id ⊗ Δ′) ∘ Δ′`. -/
theorem comul_coassoc (u : DualNumber ℚ) :
    TensorProduct.assoc ℚ (DualNumber ℚ) (DualNumber ℚ) (DualNumber ℚ)
        (leeFrobeniusV.2.2.1.rTensor (DualNumber ℚ) (leeFrobeniusV.2.2.1 u)) =
      leeFrobeniusV.2.2.1.lTensor (DualNumber ℚ) (leeFrobeniusV.2.2.1 u) := by
  rw [comul_apply]
  simp [comul_one, comul_eps, TensorProduct.tmul_add, TensorProduct.add_tmul]
  module

/-- Cocommutativity: swapping the two factors fixes `Δ′(u)`. -/
theorem comm_comul (u : DualNumber ℚ) :
    TensorProduct.comm ℚ (DualNumber ℚ) (DualNumber ℚ) (leeFrobeniusV.2.2.1 u) =
      leeFrobeniusV.2.2.1 u := by
  rw [comul_apply]
  simp [add_comm]

/-- The form `(u, w) ↦ ε(m′(u ⊗ w))` is nondegenerate. -/
theorem eq_zero_of_counit_mul_eq_zero (u : DualNumber ℚ)
    (h : ∀ w, leeFrobeniusV.2.2.2 (leeFrobeniusV.2.1 (u ⊗ₜ[ℚ] w)) = 0) : u = 0 := by
  have h1 := h 1
  have h2 := h eps
  simp [mul_tmul, counit_apply] at h1 h2
  ext
  · simpa using h2
  · simpa using h1

/-- The Frobenius law, first half: `(m′ ⊗ id) ∘ (id ⊗ Δ′) = Δ′ ∘ m′`. -/
theorem mul_rTensor_comul (u w : DualNumber ℚ) :
    leeFrobeniusV.2.1.rTensor (DualNumber ℚ)
        ((TensorProduct.assoc ℚ (DualNumber ℚ) (DualNumber ℚ) (DualNumber ℚ)).symm
          (u ⊗ₜ[ℚ] leeFrobeniusV.2.2.1 w)) =
      leeFrobeniusV.2.2.1 (leeFrobeniusV.2.1 (u ⊗ₜ[ℚ] w)) := by
  rw [eq_fst_smul_one_add_snd_smul_eps u, eq_fst_smul_one_add_snd_smul_eps w]
  simp [comul_apply, mul_tmul, TensorProduct.tmul_add, TensorProduct.add_tmul,
    TensorProduct.tmul_smul, TensorProduct.smul_tmul', smul_smul, mul_comm]
  simp only [← TensorProduct.smul_tmul', add_smul, TensorProduct.add_tmul]
  module

/-- The Frobenius law, second half: `(id ⊗ m′) ∘ (Δ′ ⊗ id) = Δ′ ∘ m′`. -/
theorem mul_lTensor_comul (u w : DualNumber ℚ) :
    leeFrobeniusV.2.1.lTensor (DualNumber ℚ)
        (TensorProduct.assoc ℚ (DualNumber ℚ) (DualNumber ℚ) (DualNumber ℚ)
          (leeFrobeniusV.2.2.1 u ⊗ₜ[ℚ] w)) =
      leeFrobeniusV.2.2.1 (leeFrobeniusV.2.1 (u ⊗ₜ[ℚ] w)) := by
  rw [eq_fst_smul_one_add_snd_smul_eps u, eq_fst_smul_one_add_snd_smul_eps w]
  simp [comul_apply, mul_tmul, TensorProduct.tmul_add, TensorProduct.add_tmul,
    TensorProduct.tmul_smul, TensorProduct.smul_tmul', smul_smul, mul_comm]
  simp only [← TensorProduct.smul_tmul', add_smul, TensorProduct.add_tmul]
  module

/-- Splitting and then merging is the merge with `2 v₋`. -/
theorem mul_comul (u : DualNumber ℚ) :
    leeFrobeniusV.2.1 (leeFrobeniusV.2.2.1 u) =
      leeFrobeniusV.2.1 (((2 : ℚ) • (eps : DualNumber ℚ)) ⊗ₜ[ℚ] u) := by
  rw [comul_apply]
  ext <;> simp [mul_tmul] <;> ring

end Laws

section Surfaces

/-- The sphere has the value `0`: the counit of the unit. -/
theorem counit_unit : leeFrobeniusV.2.2.2 (leeFrobeniusV.1 1) = 0 := by
  simp [unit_one, counit_apply]

/-- The torus has the value `2`, the dimension of `V`. -/
theorem counit_mul_comul_unit :
    leeFrobeniusV.2.2.2 (leeFrobeniusV.2.1 (leeFrobeniusV.2.2.1 (leeFrobeniusV.1 1))) = 2 := by
  simp [mul_comul, mul_tmul, unit_one, counit_apply]

/-- The closed surface of genus `2` has the value `0`, and that of genus `3` the value `8`. -/
theorem counit_handles :
    leeFrobeniusV.2.2.2 (leeFrobeniusV.2.1 (leeFrobeniusV.2.2.1
        (leeFrobeniusV.2.1 (leeFrobeniusV.2.2.1 (leeFrobeniusV.1 1))))) = 0 ∧
      leeFrobeniusV.2.2.2 (leeFrobeniusV.2.1 (leeFrobeniusV.2.2.1 (leeFrobeniusV.2.1
        (leeFrobeniusV.2.2.1 (leeFrobeniusV.2.1 (leeFrobeniusV.2.2.1
          (leeFrobeniusV.1 1))))))) = 8 := by
  refine ⟨?_, ?_⟩
  · simp [mul_comul, mul_tmul, unit_one, counit_apply]
  · simp [mul_comul, mul_tmul, unit_one, counit_apply]
    norm_num

/-- The closed surface of genus `3` tells `A′` from Khovanov's TQFT `A`, in which its value is
`0`. -/
theorem counit_handles_ne_gradedFrobeniusV :
    leeFrobeniusV.2.2.2 (leeFrobeniusV.2.1 (leeFrobeniusV.2.2.1 (leeFrobeniusV.2.1
        (leeFrobeniusV.2.2.1 (leeFrobeniusV.2.1 (leeFrobeniusV.2.2.1
          (leeFrobeniusV.1 1))))))) ≠
      (gradedFrobeniusV ℚ).2.2.2.1 ((gradedFrobeniusV ℚ).2.1 ((gradedFrobeniusV ℚ).2.2.1
        ((gradedFrobeniusV ℚ).2.1 ((gradedFrobeniusV ℚ).2.2.1 ((gradedFrobeniusV ℚ).2.1
          ((gradedFrobeniusV ℚ).2.2.1 ((gradedFrobeniusV ℚ).1 1))))))) := by
  rw [counit_handles.2]
  simp [gradedFrobeniusV]

end Surfaces

section Generators

/-- Lee's generators `a = v₋ + v₊` and `b = v₋ - v₊` diagonalise the merge:
`m′(a ⊗ a) = 2a`, `m′(b ⊗ b) = -2b` and `m′(a ⊗ b) = m′(b ⊗ a) = 0`. -/
theorem mul_generators :
    leeFrobeniusV.2.1 ((eps + 1 : DualNumber ℚ) ⊗ₜ[ℚ] (eps + 1 : DualNumber ℚ)) =
        (2 : ℚ) • (eps + 1 : DualNumber ℚ) ∧
      leeFrobeniusV.2.1 ((eps - 1 : DualNumber ℚ) ⊗ₜ[ℚ] (eps - 1 : DualNumber ℚ)) =
        (-2 : ℚ) • (eps - 1 : DualNumber ℚ) ∧
      leeFrobeniusV.2.1 ((eps + 1 : DualNumber ℚ) ⊗ₜ[ℚ] (eps - 1 : DualNumber ℚ)) = 0 ∧
      leeFrobeniusV.2.1 ((eps - 1 : DualNumber ℚ) ⊗ₜ[ℚ] (eps + 1 : DualNumber ℚ)) = 0 := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> ext <;> simp [mul_tmul] <;> norm_num

/-- Lee's generators are group-like for the split: `Δ′(a) = a ⊗ a` and `Δ′(b) = b ⊗ b`. -/
theorem comul_generators :
    leeFrobeniusV.2.2.1 (eps + 1 : DualNumber ℚ) =
        (eps + 1 : DualNumber ℚ) ⊗ₜ[ℚ] (eps + 1 : DualNumber ℚ) ∧
      leeFrobeniusV.2.2.1 (eps - 1 : DualNumber ℚ) =
        (eps - 1 : DualNumber ℚ) ⊗ₜ[ℚ] (eps - 1 : DualNumber ℚ) := by
  refine ⟨?_, ?_⟩ <;>
    simp [comul_apply, TensorProduct.add_tmul, TensorProduct.tmul_add, TensorProduct.sub_tmul,
      TensorProduct.tmul_sub] <;> abel

/-- Lee's generators form a basis of `V`, the space of the unknot: every vector is a unique
combination of `a` and `b`. -/
theorem existsUnique_generators (u : DualNumber ℚ) :
    ∃! c : ℚ × ℚ, u = c.1 • (eps + 1 : DualNumber ℚ) + c.2 • (eps - 1 : DualNumber ℚ) := by
  refine ⟨((u.fst + u.snd) / 2, (u.snd - u.fst) / 2), ?_, ?_⟩
  · ext <;> simp <;> ring
  · rintro ⟨c, d⟩ h
    have h1 := congrArg TrivSqZeroExt.fst h
    have h2 := congrArg TrivSqZeroExt.snd h
    simp at h1 h2
    refine Prod.ext ?_ ?_
    · change c = (u.fst + u.snd) / 2
      rw [h1, h2]
      ring
    · change d = (u.snd - u.fst) / 2
      rw [h1, h2]
      ring

end Generators

section Links

/-- The vector `v₊` for `false` and `v₋` for `true`: the labels of the enhanced states that
generate Lee's complex of a link diagram. -/
def basisVec (s : Bool) : DualNumber ℚ :=
  if s then eps else 1

/-- The merge has the structure constants `KhovanovB.leeMulCoeff`, from which the differential
`KhovanovB.leeDifferential` of Lee's complex `CKh′` of a link diagram is built along the edges
of the cube that merge two circles. -/
theorem mul_basisVec (s t : Bool) :
    leeFrobeniusV.2.1 (basisVec s ⊗ₜ[ℚ] basisVec t) =
      ∑ r : Bool, (KhovanovB.leeMulCoeff s t r : ℚ) • basisVec r := by
  cases s <;> cases t <;> simp [basisVec, mul_tmul, KhovanovB.leeMulCoeff]

/-- The split has the structure constants `KhovanovB.leeComulCoeff`, from which the differential
`KhovanovB.leeDifferential` of Lee's complex `CKh′` of a link diagram is built along the edges
of the cube that split a circle. -/
theorem comul_basisVec (s : Bool) :
    leeFrobeniusV.2.2.1 (basisVec s) =
      ∑ t : Bool, ∑ r : Bool,
        (KhovanovB.leeComulCoeff s t r : ℚ) • (basisVec t ⊗ₜ[ℚ] basisVec r) := by
  cases s
  · simp [basisVec, comul_one, KhovanovB.leeComulCoeff, add_comm]
  · simp [basisVec, comul_eps, KhovanovB.leeComulCoeff]

/-- The merge and the split are the maps `m′` and `Δ′` of `Khovanov.Lee` over `ℚ`. -/
theorem mul_comul_eq_lee :
    leeFrobeniusV.2.1 = Lee.mul ℚ ∧ leeFrobeniusV.2.2.1 = Lee.comul ℚ := by
  refine ⟨TensorProduct.ext' fun u w => ?_, LinearMap.ext fun u => ?_⟩
  · rw [mul_tmul]
    simp [Lee.mul, Lee.mulPhi, Algebra.algebraMap_eq_smul_one]
  · rw [comul_apply]
    simp [Lee.comul, Lee.comulPhi, Khovanov.comul, smul_add]
    abel

/-- With the merge, `V` is the algebra `ℚ[x]/(x² - 1)`: the linear isomorphism `v₊ ↦ 1`,
`v₋ ↦ x` carries the merge to the product, and the counit to the form of the Frobenius
algebra `Khovanov.Lee.frobeniusAlgebra`. -/
theorem equiv_mul (u w : DualNumber ℚ) :
    Lee.equiv ℚ (leeFrobeniusV.2.1 (u ⊗ₜ[ℚ] w)) = Lee.equiv ℚ u * Lee.equiv ℚ w ∧
      (Lee.frobeniusAlgebra ℚ).form (Lee.equiv ℚ u) = leeFrobeniusV.2.2.2 u := by
  rw [mul_comul_eq_lee.1]
  exact ⟨Lee.Agreement.equiv_mul ℚ u w, rfl⟩

end Links

end Khovanov.LeeFrobeniusVSanity
