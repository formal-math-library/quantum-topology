import Canon.Other.Proofs.Lemmas.QuantumGroup.Reductive.CentralTwist
import Canon.Other.Proofs.QuantumInvariant.Evaluation

/-!
# The level of an integral representation

In a chosen basis of the lattice the level of a representation is the largest sum of the absolute
values of the coordinates of its weights. It is subadditive for tensor products and invariant
under duality, and only finitely many weights have at most a given norm.

## Main definitions

* `Canon.RootDatum.weightNorm`: the sum of the absolute values of the coordinates of a weight.
* `Canon.RepQFd.level`: the level of a representation.
-/

open scoped TensorProduct LaurentPolynomial
open CategoryTheory MonoidalCategory

noncomputable section

namespace Canon

universe v w

variable {I : Type w} {D : CartanDatum I} {X : Type v} [AddCommGroup X] {R : RootDatum D X}
  [Module.Free ℤ X] [Module.Finite ℤ X]

variable (X) in
/-- The chosen basis of the lattice. -/
abbrev RootDatum.latticeBasis : Module.Basis (Module.Free.ChooseBasisIndex ℤ X) ℤ X :=
  Module.Free.chooseBasis ℤ X

/-- The sum of the absolute values of the coordinates of a weight. -/
def RootDatum.weightNorm (x : X) : ℕ :=
  ∑ i, ((RootDatum.latticeBasis X).repr x i).natAbs

open RootDatum (weightNorm)

theorem weightNorm_zero : weightNorm (0 : X) = 0 := by simp [weightNorm]

theorem weightNorm_neg (x : X) : weightNorm (-x) = weightNorm x := by simp [weightNorm]

theorem weightNorm_add (x y : X) : weightNorm (x + y) ≤ weightNorm x + weightNorm y := by
  simp only [weightNorm, map_add, ← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun i _ => Int.natAbs_add_le _ _

theorem weightNorm_zsmul (n : ℤ) (x : X) : weightNorm (n • x) = n.natAbs * weightNorm x := by
  simp [weightNorm, Finset.mul_sum, Int.natAbs_mul]

theorem weightNorm_sum_le {ι : Type*} (s : Finset ι) (x : ι → X) :
    weightNorm (∑ i ∈ s, x i) ≤ ∑ i ∈ s, weightNorm (x i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [weightNorm_zero]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    exact (weightNorm_add _ _).trans (Nat.add_le_add_left ih _)

/-- A linear endomorphism of the lattice changes norms at most by a factor. -/
theorem exists_weightNorm_apply_le (c : X →ₗ[ℤ] X) :
    ∃ C : ℕ, ∀ x, weightNorm (c x) ≤ C * weightNorm x := by
  let B := RootDatum.latticeBasis X
  refine ⟨∑ i, weightNorm (c (B i)), fun x => ?_⟩
  conv_lhs => rw [← B.sum_repr x]
  simp only [map_sum, map_smul]
  refine (weightNorm_sum_le _ _).trans ?_
  rw [Finset.sum_mul]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [weightNorm_zsmul, mul_comm]
  refine Nat.mul_le_mul_left _ ?_
  exact Finset.single_le_sum (f := fun i => (B.repr x i).natAbs) (fun _ _ => Nat.zero_le _)
    (Finset.mem_univ i)

/-- Only finitely many weights have norm at most `N`. -/
theorem finite_setOf_weightNorm_le (N : ℕ) : {x : X | weightNorm x ≤ N}.Finite := by
  let e := (RootDatum.latticeBasis X).equivFun
  refine ((Set.Finite.pi fun _ => Set.finite_Icc (-(N : ℤ)) N).preimage e.injective.injOn).subset
    fun x hx i _ => ?_
  have h : ((RootDatum.latticeBasis X).repr x i).natAbs ≤ N :=
    (Finset.single_le_sum (f := fun i => ((RootDatum.latticeBasis X).repr x i).natAbs)
      (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)).trans hx
  change -(N : ℤ) ≤ (RootDatum.latticeBasis X).repr x i ∧
    (RootDatum.latticeBasis X).repr x i ≤ (N : ℤ)
  omega

namespace RepQFd

open WeightRepresentation

variable {d : ℕ}

open Classical in
/-- The largest norm of a weight of a representation. -/
def level (V : RepQFd R d) : ℕ :=
  (V.obj.exists_weights.choose.filter fun μ => V.obj.weightSpace μ ≠ ⊥).sup weightNorm

theorem level_le_iff {V : RepQFd R d} {N : ℕ} :
    level V ≤ N ↔ ∀ μ, V.obj.weightSpace μ ≠ ⊥ → weightNorm μ ≤ N := by
  classical
  rw [level, Finset.sup_le_iff]
  refine ⟨fun h μ hμ => h μ (Finset.mem_filter.2 ⟨?_, hμ⟩), fun h μ hμ =>
    h μ (Finset.mem_filter.1 hμ).2⟩
  by_contra hμ'
  exact hμ (V.obj.exists_weights.choose_spec μ hμ')

theorem weightNorm_le_level {V : RepQFd R d} {μ : X} {v : V.obj.space}
    (hv : v ∈ V.obj.weightSpace μ) (h0 : v ≠ 0) : weightNorm μ ≤ level V :=
  level_le_iff.1 le_rfl μ fun h => h0 (by rwa [h, Submodule.mem_bot] at hv)

theorem level_unit : level (𝟙_ (RepQFd R d)) = 0 :=
  Nat.le_zero.1 <| level_le_iff.2 fun μ hμ => by
    by_contra h
    exact hμ (unit_weightSpace_eq_bot R _ fun e => h (by rw [e, weightNorm_zero]))

theorem level_centralLine {χ : X} (hχ : ∀ i, R.coroot i χ = 0) :
    level (centralLine d hχ) ≤ weightNorm χ :=
  level_le_iff.2 fun μ hμ => by
    by_contra h
    exact hμ (weightSpace_centralLine_eq_bot hχ fun e => h (by rw [e]))

/-- The level of a tensor product is at most the sum of the levels. -/
theorem level_tensor (V W : RepQFd R d) : level (V ⊗ W) ≤ level V + level W :=
  level_le_iff.2 fun l hl => by
    by_contra h
    refine hl (le_bot_iff.1 (V.obj.tensorWeightSpace_le W.obj fun μ ν hμν v hv w hw => ?_))
    rw [Submodule.mem_bot]
    by_cases hv0 : v = 0
    · rw [hv0, TensorProduct.zero_tmul]
    by_cases hw0 : w = 0
    · rw [hw0, TensorProduct.tmul_zero]
    exfalso
    have h₁ := weightNorm_le_level hv hv0
    have h₂ := weightNorm_le_level hw hw0
    have h₃ := weightNorm_add μ ν
    rw [hμν] at h₃
    omega

/-- A representation and its dual have the same weights up to sign. -/
theorem level_rightDual (V : RepQFd R d) : level Vᘁ ≤ level V :=
  level_le_iff.2 fun μ hμ => by
    obtain ⟨φ, hφ, hφ0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot
      (show V.obj.dualWeightSpace μ ≠ ⊥ from hμ)
    rw [← weightNorm_neg]
    by_contra h
    refine hφ0 (show (φ : Module.Dual ℤ[T;T⁻¹] V.obj.space) = 0 from
      V.obj.ext_weight fun ν v hv => ?_)
    rcases eq_or_ne ν (-μ) with rfl | hν
    · by_cases hv0 : v = 0
      · rw [hv0]
        exact map_zero (φ : Module.Dual ℤ[T;T⁻¹] V.obj.space)
      · exact absurd (weightNorm_le_level hv hv0) h
    · exact V.obj.mem_dualWeightSpace.1 hφ ν hν v hv

/-- The level of a line of ends is at most the sum of those of its colours. -/
theorem level_endsObject : ∀ s : List (TangleEnd (RepQFd R d)),
    level (endsObject id s) ≤ (s.map fun a => level a.1).sum
  | [] => level_unit.le
  | (V, o) :: s => by
    refine (level_tensor _ _).trans (Nat.add_le_add ?_ (level_endsObject s))
    cases o
    · exact level_rightDual V
    · exact le_rfl

end RepQFd

end Canon

end
