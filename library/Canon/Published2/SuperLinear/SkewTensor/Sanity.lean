/-
Tests for the skew-symmetric tensors on a super vector space.
-/
import Canon.Published2.SuperLinear.Coordinates
import Canon.Published2.SuperLinear.SkewTensor
import Canon.Topology.Knot.FiniteType.LieWeightSystem.Super.Sanity

/-!
# Tests for the skew-symmetric tensors on a super vector space

The condition on coordinates, the tensors made from two vectors, the purely even case, and two
squares of basis vectors of `ℚ^(1|1)`.
-/

namespace Published2.SuperLinear.SkewTensorSanity

open scoped TensorProduct

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V] (𝒱 : ZMod 2 → Submodule K V)
  [DirectSum.Decomposition 𝒱]

private lemma mem_iff (x : V ⊗[K] V) :
    x ∈ skewTensors 𝒱 ↔ TensorProduct.superSwap 𝒱 x = -x :=
  Iff.rfl

/-- Value. In a basis of homogeneous vectors of degrees `ε a`, a tensor is skew-symmetric exactly
when its coordinates satisfy `x_ca = -(-1)^(ε a ε c) x_ac`. -/
theorem mem_skewTensors_iff {ι : Type*} (b : Module.Basis ι K V) (ε : ι → ZMod 2)
    (hb : ∀ a, b a ∈ 𝒱 (ε a)) (x : V ⊗[K] V) :
    x ∈ skewTensors 𝒱 ↔ ∀ a c, (b.tensorProduct b).repr x (c, a) =
      -((-1 : K) ^ ((ε a).val * (ε c).val) * (b.tensorProduct b).repr x (a, c)) := by
  have two : ∀ i : ZMod 2, i = 0 ∨ i = 1 := by decide
  have key : ∀ a c, (b.tensorProduct b).repr (TensorProduct.superSwap 𝒱 x) (c, a) =
      (-1 : K) ^ ((ε a).val * (ε c).val) * (b.tensorProduct b).repr x (a, c) := by
    intro a c
    have hlin : Finsupp.lapply (c, a) ∘ₗ (b.tensorProduct b).repr.toLinearMap ∘ₗ
        (TensorProduct.superSwap 𝒱).toLinearMap = (-1 : K) ^ ((ε a).val * (ε c).val) •
          (Finsupp.lapply (a, c) ∘ₗ (b.tensorProduct b).repr.toLinearMap) := by
      refine (b.tensorProduct b).ext fun ⟨i, j⟩ => ?_
      rw [LinearMap.comp_apply, LinearMap.comp_apply, Module.Basis.tensorProduct_apply,
        LinearEquiv.coe_coe, LinearEquiv.coe_coe,
        LieSuperWeightSanity.superSwap_tmul 𝒱 (hb i) (hb j)]
      by_cases hi : i = a
      · by_cases hj : j = c
        · subst hi hj
          rcases two (ε i) with h0 | h0 <;> rcases two (ε j) with h1 | h1 <;>
            simp [h0, h1, ZMod.val_one]
        · simp [hj]
      · simp [hi]
    exact LinearMap.congr_fun hlin x
  rw [mem_iff, ← (b.tensorProduct b).repr.injective.eq_iff, Finsupp.ext_iff, Prod.forall,
    forall_comm]
  refine forall₂_congr fun a c => ?_
  rw [key, map_neg, Finsupp.neg_apply, eq_neg_iff_add_eq_zero, eq_neg_iff_add_eq_zero, add_comm]

/-- Example. For even vectors `u ⊗ v - v ⊗ u` is skew-symmetric. -/
theorem sub_mem_skewTensors {u v : V} (hu : u ∈ 𝒱 0) (hv : v ∈ 𝒱 0) :
    u ⊗ₜ[K] v - v ⊗ₜ[K] u ∈ skewTensors 𝒱 := by
  rw [mem_iff, map_sub, LieSuperWeightSanity.superSwap_tmul_of_even_left 𝒱 hu hv,
    LieSuperWeightSanity.superSwap_tmul_of_even_left 𝒱 hv hu, neg_sub]

/-- Example. For odd vectors `u ⊗ v + v ⊗ u` is skew-symmetric. -/
theorem add_mem_skewTensors {u v : V} (hu : u ∈ 𝒱 1) (hv : v ∈ 𝒱 1) :
    u ⊗ₜ[K] v + v ⊗ₜ[K] u ∈ skewTensors 𝒱 := by
  rw [mem_iff, map_add, LieSuperWeightSanity.superSwap_tmul_of_odd 𝒱 hu hv,
    LieSuperWeightSanity.superSwap_tmul_of_odd 𝒱 hv hu, neg_add, add_comm]

/-- Link. When the odd part is zero, these are the tensors that change sign under the exchange of
the factors. -/
theorem mem_skewTensors_of_odd_eq_bot (h : 𝒱 1 = ⊥) (x : V ⊗[K] V) :
    x ∈ skewTensors 𝒱 ↔ TensorProduct.comm K V V x = -x := by
  rw [mem_iff, LieSuperWeightSanity.superSwap_eq_comm_of_odd_eq_bot 𝒱 h]

/-- Example and non-example. On `ℚ^(1|1)` the square of the odd basis vector is skew-symmetric and
that of the even one is not. -/
theorem square_mem_skewTensors [DirectSum.Decomposition (coordinateSpace ℚ ![0, 1]).part] :
    (![0, 1] : Fin 2 → ℚ) ⊗ₜ[ℚ] (![0, 1] : Fin 2 → ℚ) ∈
        skewTensors (coordinateSpace ℚ ![0, 1]).part ∧
      (![1, 0] : Fin 2 → ℚ) ⊗ₜ[ℚ] (![1, 0] : Fin 2 → ℚ) ∉
        skewTensors (coordinateSpace ℚ ![0, 1]).part := by
  constructor
  · rw [mem_iff, LieSuperWeightSanity.superSwap_tmul_of_odd] <;>
      exact fun a ha => by fin_cases a <;> simp_all
  · have hu : (![1, 0] : Fin 2 → ℚ) ∈ (coordinateSpace ℚ ![0, 1]).part 0 :=
      fun a ha => by fin_cases a <;> simp_all
    rw [mem_iff, LieSuperWeightSanity.superSwap_tmul_of_even_left _ hu hu]
    intro h
    have h1 := congrArg (TensorProduct.lift ((LinearMap.mul ℚ ℚ).compl₁₂
      (LinearMap.proj (0 : Fin 2)) (LinearMap.proj (0 : Fin 2)))) h
    simp at h1
    norm_num at h1

end Published2.SuperLinear.SkewTensorSanity
