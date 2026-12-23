/-
Tests for the quartic trace identity.
-/
import Canon.Published3.RootSystem.QuarticTraceIdentity
import Mathlib.Algebra.Lie.Weights.Killing
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FieldSimp

/-!
# Tests for the quartic trace identity

* For the roots of a semisimple Lie algebra it is the identity `Tr (ad X)⁴ = c (Tr (ad X)²)²` on the
  Cartan subalgebra (`hasQuarticTraceIdentity_root_iff`).
* It holds in the types `A₂` and `G₂`, with Okubo's constant `5 / (2 (2 + dim 𝔤))`, that is `1 / 4`
  and `5 / 32`, and fails in the type `B₂` for every constant.
* The polarised form: the sum of the products of four values is a multiple of the symmetrised
  product of two quadratic sums.
-/

namespace Published3.QuarticTraceSanity

/-! ### The adjoint representation -/

section Killing

open LieAlgebra LieAlgebra.IsKilling LieModule

variable {K L : Type*} [Field K] [CharZero K] [LieRing L] [LieAlgebra K L] [FiniteDimensional K L]
  [IsKilling K L] {H : LieSubalgebra K L} [H.IsCartanSubalgebra] [IsTriangularizable K H L]

/-- A power of `ad X` acts on a root space by the power of the value of the root. -/
theorem pow_apply_of_mem_rootSpace (x : H) (n : ℕ) {α : Weight K H L} {y : L}
    (hy : y ∈ rootSpace H α) : (toEnd K H L x ^ n) y = α x ^ n • y := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ', Module.End.mul_apply, ih, map_smul, toEnd_apply_apply,
      lie_eq_smul_of_mem_rootSpace hy, smul_smul, pow_succ]

/-- The trace of a power of `ad X`, for `X` in the Cartan subalgebra, is the sum of the powers of
the values of the roots. -/
theorem trace_pow_eq_sum (x : H) {n : ℕ} (hn : n ≠ 0) :
    LinearMap.trace K L (toEnd K H L x ^ n) = ∑ α : H.root, α.1 x ^ n := by
  classical
  have hmaps (χ : Weight K H L) : Set.MapsTo (toEnd K H L x ^ n) (rootSpace H χ) (rootSpace H χ) :=
    fun y hy => by
      rw [SetLike.mem_coe, pow_apply_of_mem_rootSpace x n hy]
      exact SMulMemClass.smul_mem _ hy
  have hds := DirectSum.isInternal_submodule_of_iSupIndep_of_iSup_eq_top
    (LieSubmodule.iSupIndep_toSubmodule.mpr <| iSupIndep_genWeightSpace' K H L)
    (LieSubmodule.iSup_toSubmodule_eq_top.mpr <| iSup_genWeightSpace_eq_top' K H L)
  have htr (χ : Weight K H L) :
      LinearMap.trace K _ ((toEnd K H L x ^ n).restrict (hmaps χ)) =
        χ x ^ n * Module.finrank K (rootSpace H χ) := by
    rw [← LinearMap.trace_one, ← smul_eq_mul, ← map_smul]
    congr 1
    ext y
    exact pow_apply_of_mem_rootSpace x n y.2
  rw [LinearMap.trace_eq_sum_trace_restrict hds hmaps]
  refine (Finset.sum_congr rfl fun χ _ => htr χ).trans ?_
  rw [Finset.sum_coe_sort H.root fun α => α x ^ n]
  refine (Finset.sum_subset (Finset.subset_univ H.root) fun χ _ hχ => ?_).symm.trans
    (Finset.sum_congr rfl fun χ hχ => ?_)
  · have h0 : χ.IsZero := by simpa using hχ
    rw [h0, Pi.zero_apply, zero_pow hn, zero_mul]
  · rw [finrank_rootSpace_eq_one χ (by simpa using hχ), Nat.cast_one, mul_one]

/-- For the roots of a semisimple Lie algebra the identity is Okubo's for the adjoint
representation: `Tr (ad X)⁴ = c (Tr (ad X)²)²` for all `X` in the Cartan subalgebra. -/
theorem hasQuarticTraceIdentity_root_iff (c : K) :
    HasQuarticTraceIdentity (fun α : H.root => α.1.toLinear) c ↔
      ∀ x : H, LinearMap.trace K L (toEnd K H L x ^ 4) =
        c * LinearMap.trace K L (toEnd K H L x ^ 2) ^ 2 := by
  refine forall_congr' fun x => ?_
  rw [trace_pow_eq_sum x four_ne_zero, trace_pow_eq_sum x two_ne_zero]
  rfl

end Killing

/-! ### Root systems of rank two -/

/-- The linear form with the coefficients `β` on the simple roots, in the coordinates of a vector
that are the values of the simple roots. -/
def form (β : Fin 2 → ℤ) : Module.Dual ℚ (Fin 2 → ℚ) :=
  (β 0 : ℚ) • LinearMap.proj 0 + (β 1 : ℚ) • LinearMap.proj 1

/-- The type `A₂`, of dimension `8`: the constant is `5 / 20 = 1 / 4`. -/
theorem hasQuarticTraceIdentity_A2 :
    HasQuarticTraceIdentity
      (fun i => form (![![1, 0], ![0, 1], ![1, 1], ![-1, 0], ![0, -1], ![-1, -1]] i)) (1 / 4) := by
  intro x
  simp [Fin.sum_univ_succ, form]
  ring

/-- The type `G₂`, of dimension `14`: the constant is `5 / 32`. -/
theorem hasQuarticTraceIdentity_G2 :
    HasQuarticTraceIdentity
      (fun i => form (![![1, 0], ![0, 1], ![1, 1], ![2, 1], ![3, 1], ![3, 2], ![-1, 0], ![0, -1],
        ![-1, -1], ![-2, -1], ![-3, -1], ![-3, -2]] i)) (5 / 32) := by
  intro x
  simp [Fin.sum_univ_succ, form]
  ring

/-- In the type `B₂` the identity holds for no constant. -/
theorem not_hasQuarticTraceIdentity_B2 (c : ℚ) :
    ¬ HasQuarticTraceIdentity
      (fun i => form (![![1, 0], ![0, 1], ![1, 1], ![2, 1], ![-1, 0], ![0, -1], ![-1, -1],
        ![-2, -1]] i)) c := by
  intro h
  have h1 := h ![1, 0]
  have h2 := h ![0, 1]
  simp [Fin.sum_univ_succ, form] at h1 h2
  linarith

/-! ### The polarised form -/

/-- The polarised form of the identity: the sum of the products of four values is a multiple of the
symmetrised product of two quadratic sums. -/
theorem hasQuarticTraceIdentity_iff_polarised {ι K V : Type*} [Fintype ι] [Field K] [CharZero K]
    [AddCommGroup V] [Module K V] {φ : ι → Module.Dual K V} {c : K} :
    HasQuarticTraceIdentity φ c ↔ ∀ x y z w : V,
      3 * ∑ i, φ i x * φ i y * φ i z * φ i w =
        c * ((∑ i, φ i x * φ i y) * (∑ i, φ i z * φ i w) +
          (∑ i, φ i x * φ i z) * (∑ i, φ i y * φ i w) +
          (∑ i, φ i x * φ i w) * ∑ i, φ i y * φ i z) := by
  constructor
  · intro h x y z w
    -- the quadratic sums are bilinear
    have hadd (a b : V) : ∑ i, φ i (a + b) ^ 2 =
        ∑ i, φ i a ^ 2 + 2 * ∑ i, φ i a * φ i b + ∑ i, φ i b ^ 2 := by
      rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun i _ => by rw [map_add]; ring
    have hl (a b d : V) : ∑ i, φ i (a + b) * φ i d = ∑ i, φ i a * φ i d + ∑ i, φ i b * φ i d := by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun i _ => by rw [map_add]; ring
    have key : 24 * ∑ i, φ i x * φ i y * φ i z * φ i w =
        ∑ i, φ i (x + y + z + w) ^ 4 - ∑ i, φ i (x + y + z) ^ 4 - ∑ i, φ i (x + y + w) ^ 4 -
          ∑ i, φ i (x + z + w) ^ 4 - ∑ i, φ i (y + z + w) ^ 4 + ∑ i, φ i (x + y) ^ 4 +
          ∑ i, φ i (x + z) ^ 4 + ∑ i, φ i (x + w) ^ 4 + ∑ i, φ i (y + z) ^ 4 +
          ∑ i, φ i (y + w) ^ 4 + ∑ i, φ i (z + w) ^ 4 - ∑ i, φ i x ^ 4 - ∑ i, φ i y ^ 4 -
          ∑ i, φ i z ^ 4 - ∑ i, φ i w ^ 4 := by
      simp only [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun i _ => by simp only [map_add]; ring
    have h8 : (8 : K) ≠ 0 := by norm_num
    refine mul_left_cancel₀ h8 ?_
    simp only [h _, hadd, hl] at key
    linear_combination key
  · intro h x
    have h3 : (3 : K) ≠ 0 := by norm_num
    refine mul_left_cancel₀ h3 ?_
    have h1 := h x x x x
    simp only [← pow_two] at h1
    simp only [pow_succ, pow_zero, one_mul] at h1 ⊢
    linear_combination h1

end Published3.QuarticTraceSanity
