import Canon.RepresentationTheory.Categorification.QuantumSLTwo.FlagAction
import Canon.RingTheory.NilHecke.Basic
import Mathlib.Algebra.DualNumber
import Mathlib.Algebra.Algebra.Hom.Rat
import Mathlib.RingTheory.Ideal.Quotient.Basic
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Tactic.LinearCombination

open MvPolynomial Finset

namespace KhovanovLauda

open FlagRing

/-- A generating relation is zero in the flag ring. -/
theorem flagRelations_mk_eq_zero {N : ℕ} {ns : List ℤ} {r : MvPolynomial (FlagVar N ns.length) ℚ}
    (h : r ∈ flagRelations N ns) : Ideal.Quotient.mk (Ideal.span (flagRelations N ns)) r = 0 :=
  Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.subset_span h)

/-- `c₀(U_i) = 1`. -/
theorem flagChernU_zero (N ℓ : ℕ) (i : Fin ℓ) : flagChernU N i 0 = 1 := rfl

/-- `c₀(ℂ^N/U_i) = 1`. -/
theorem flagChernQ_zero (N ℓ : ℕ) (i : Fin ℓ) : flagChernQ N i 0 = 1 := rfl

/-- The word `E1_n`. -/
def pathE (n : ℤ) : @Quiver.Path Weight _ n (n + 2 : ℤ) := Quiver.Path.nil.cons (Gen.E n)

/-- The word `F1_{n+2}`. -/
def pathF (n : ℤ) : @Quiver.Path Weight _ (n + 2 : ℤ) n := Quiver.Path.nil.cons (Gen.F n)

/-- The constant term of `c_j(U_i)`. -/
theorem constantCoeff_flagChernU (N ℓ : ℕ) (i : Fin ℓ) (j : ℕ) :
    constantCoeff (flagChernU N i j) = if j = 0 then 1 else 0 := by
  cases j with
  | zero => simp [flagChernU]
  | succ j => simp only [flagChernU]; split_ifs <;> simp_all

/-- The constant term of `c_j(ℂ^N/U_i)`. -/
theorem constantCoeff_flagChernQ (N ℓ : ℕ) (i : Fin ℓ) (j : ℕ) :
    constantCoeff (flagChernQ N i j) = if j = 0 then 1 else 0 := by
  cases j with
  | zero => simp [flagChernQ]
  | succ j => simp only [flagChernQ]; split_ifs <;> simp_all

/-- Test (7.1): `Γ_N(1_n) = 0` for `n` of the wrong parity and for `n > N` (here `N = 2`).
Catalogue: qt-con-flag-variety-categorification-of-the-idempotented-quantum-sl. -/
theorem flagRing_subsingleton_of_not_weight :
    Subsingleton (FlagRing 2 [1]) ∧ Subsingleton (FlagRing 2 [4]) := by
  refine ⟨?_, ?_⟩ <;>
  · rw [Ideal.Quotient.subsingleton_iff, Ideal.eq_top_iff_one]
    refine Ideal.subset_span (Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr ⟨?_, rfl⟩)
    rintro ⟨-, h, -⟩
    have := h _ (List.mem_singleton_self _)
    omega

/-- Non-degeneracy: `Γ_N(1_0) = H*(Gr(1, 2))` is not the zero ring.
Catalogue: qt-con-flag-variety-categorification-of-the-idempotented-quantum-sl. -/
theorem flagRing_nontrivial : Nontrivial (FlagRing 2 [0]) := by
  rw [Ideal.Quotient.nontrivial_iff]
  intro htop
  have hle : Ideal.span (flagRelations 2 [0]) ≤ RingHom.ker (constantCoeff :
      MvPolynomial (FlagVar 2 [(0 : ℤ)].length) ℚ →+* ℚ) := by
    rw [Ideal.span_le]
    intro r hr
    rw [SetLike.mem_coe, RingHom.mem_ker]
    rcases hr with ⟨i, d, rfl⟩ | ⟨i, i', d, -, rfl⟩ | ⟨i, j, -, rfl⟩ | ⟨i, j, -, rfl⟩ |
      ⟨i, -, rfl⟩ | ⟨hw, -⟩
    · rw [map_sum]
      refine Finset.sum_eq_zero fun j hj => ?_
      rw [map_mul, constantCoeff_flagChernU, constantCoeff_flagChernQ]
      split_ifs <;> first | omega | simp
    · split_ifs <;> simp [constantCoeff_flagChernU]
    · simp
    · simp
    · simp
    · exact absurd ⟨by simp, fun n hn => by simp at hn; omega,
        fun i i' h => by have := i'.2; simp only [List.length_singleton] at this; omega⟩ hw
  have h1 := hle (htop ▸ Submodule.mem_top : (1 : MvPolynomial (FlagVar 2 [(0 : ℤ)].length) ℚ) ∈ _)
  simp at h1

/-- Test (7.3): `Γ_N(E1_n) = H_{k,k+1}{1 - N + k}`: labels `[n, n + 2]`, shift `1 - N + k`.
Catalogue: qt-con-flag-variety-categorification-of-the-idempotented-quantum-sl. -/
theorem gamma_E (N : ℕ) (n : ℤ) :
    regions (pathE n) = [n, n + 2] ∧ wordGammaShift N (pathE n) = 1 - N + (n + N) / 2 := by
  simp [pathE, regions, wordGammaShift, Gen.gammaShift, weightIndex]

/-- The shifts of `FE1_n` and `EF1_{m+2}` are the `{1 - N}` of (7.6)-(7.9).
Catalogue: qt-con-flag-variety-categorification-of-the-idempotented-quantum-sl. -/
theorem wordGammaShift_cup (N : ℕ) (n : ℤ) :
    wordGammaShift N ((pathE n).cons (Gen.F n)) = 1 - N ∧
      wordGammaShift N ((pathF n).cons (Gen.E n)) = 1 - N := by
  simp only [pathE, pathF, wordGammaShift, Gen.gammaShift, weightIndex]
  omega

/-- The dot on `E1_n` is `ξ = -(x_{1,n} + y_{1,n+2})` (6.5), the first Chern class of
`U_{k+1}/U_k`.
Catalogue: qt-def-n-on-the-dot-generators-zn-n-as-multiplication-by. -/
theorem gammaDot_one (N : ℕ) (n : ℤ) :
    gammaDot N n 1 = -(chernU ⟨0, by simp⟩ 1 + chernQ ⟨1, by simp⟩ 1) := by
  have h1 := Ideal.subset_span (s := flagRelations N [n, n + 2])
    (Or.inl ⟨⟨1, by simp⟩, 0, rfl⟩)
  have h2 := Ideal.subset_span (s := flagRelations N [n, n + 2])
    (Or.inr (Or.inl ⟨⟨0, by simp⟩, ⟨1, by simp⟩, 0, rfl, rfl⟩))
  rw [if_pos (by simp)] at h2
  simp only [gammaDot, LinearMap.mulLeft_apply, mul_one, chernU, chernQ, xi,
    if_neg (show ¬ (1 : ℤ) < 0 by omega), Int.toNat_one, ← map_add, ← map_neg, Ideal.Quotient.eq]
  convert Ideal.sub_mem _ h1 h2 using 1
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, Nat.sub_zero, Nat.sub_self,
    flagChernU_zero, flagChernQ_zero]
  ring

/-- The dot on `F1_{n+2}` is `ξ = -(x_{1,n} + y_{1,n+2})`, the same class on `H_{k+1,k}`.
Catalogue: qt-def-n-on-the-dot-generators-zn-n-as-multiplication-by. -/
theorem gammaDotF_one (N : ℕ) (n : ℤ) :
    gammaDotF N n 1 = -(chernU ⟨1, by simp⟩ 1 + chernQ ⟨0, by simp⟩ 1) := by
  have h1 := Ideal.subset_span (s := flagRelations N [n + 2, n])
    (Or.inl ⟨⟨0, by simp⟩, 0, rfl⟩)
  have h2 := Ideal.subset_span (s := flagRelations N [n + 2, n])
    (Or.inr (Or.inl ⟨⟨0, by simp⟩, ⟨1, by simp⟩, 0, rfl, rfl⟩))
  rw [if_neg (by simp; omega)] at h2
  simp only [gammaDotF, LinearMap.mulLeft_apply, mul_one, chernU, chernQ, xi,
    if_neg (show ¬ (1 : ℤ) < 0 by omega), Int.toNat_one, ← map_add, ← map_neg, Ideal.Quotient.eq]
  convert Ideal.sub_mem _ h1 h2 using 1
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, Nat.sub_zero, Nat.sub_self,
    flagChernU_zero, flagChernQ_zero]
  ring

/-- `divDiff` is the divided difference: `(a - b) ∂(a^{m₁} b^{m₂}) = a^{m₁} b^{m₂} - a^{m₂} b^{m₁}`.
Catalogue: qt-def-demazure-divided-difference-operator-represented-on-flag-var. -/
theorem mul_divDiff {A : Type*} [CommRing A] (a b : A) (m₁ m₂ : ℕ) :
    (a - b) * divDiff a b m₁ m₂ = a ^ m₁ * b ^ m₂ - a ^ m₂ * b ^ m₁ := by
  have h1 := geom_sum₂_mul b a m₁
  have h2 := geom_sum₂_mul b a m₂
  unfold divDiff
  linear_combination (-a ^ m₂) * h1 + a ^ m₁ * h2

/-- Test (Remark 7.4): `Γ(U_n)(ξ₁^m ξ₂^m) = 0`.
Catalogue: qt-def-demazure-divided-difference-operator-represented-on-flag-var. -/
theorem gammaCross_diag (N : ℕ) (n : ℤ) (m : ℕ) : gammaCross N n m m = 0 := by
  simp [gammaCross, divDiff]

/-- `∂(a f) - b ∂(f) = f` on `f = a^{m₁} b^{m₂}`. -/
theorem divDiff_succ_left {A : Type*} [CommRing A] (a b : A) (m₁ m₂ : ℕ) :
    divDiff a b (m₁ + 1) m₂ - b * divDiff a b m₁ m₂ = a ^ m₁ * b ^ m₂ := by
  have hs : ∑ j ∈ range (m₁ + 1), b ^ j * a ^ (m₁ + 1 - 1 - j) =
      a * ∑ j ∈ range m₁, b ^ j * a ^ (m₁ - 1 - j) + b ^ m₁ := by
    rw [Finset.sum_range_succ, Finset.mul_sum]
    congr 1
    · refine Finset.sum_congr rfl fun j hj => ?_
      rw [Finset.mem_range] at hj
      rw [show m₁ + 1 - 1 - j = m₁ - 1 - j + 1 by omega, pow_succ]
      ring
    · simp
  have h1 := geom_sum₂_mul b a m₁
  have h2 := geom_sum₂_mul b a m₂
  unfold divDiff
  linear_combination a ^ m₂ * hs + (-a ^ m₂) * h1 + a ^ m₁ * h2

/-- NilHecke (5.11), as in `Generators.NilHecke`: `Γ(U_n)(ξ_left f) - ξ_right Γ(U_n)(f) = f` on
`f = ξ_left^{m₁} ξ_right^{m₂}`.
Catalogue: qt-def-demazure-divided-difference-operator-represented-on-flag-var. -/
theorem gammaCross_nilHecke (N : ℕ) (n : ℤ) (m₁ m₂ : ℕ) :
    gammaCross N n (m₁ + 1) m₂ - xi ⟨0, by simp⟩ * gammaCross N n m₁ m₂ =
      xi ⟨1, by simp⟩ ^ m₁ * xi ⟨0, by simp⟩ ^ m₂ := by
  simp only [gammaCross]
  rw [divDiff_succ_left]

/-- The cap (7.8) sends the top class `ξ^{N-k-1}` of the fibre to `1` (`N = 2`, `k = 0`).
Catalogue: qt-def-n-on-the-biadjointness-cup-cap-2-morphisms-of-u. -/
theorem gammaCapEF_top : gammaCapEF 2 (-2) 1 0 = 1 := by
  norm_num [gammaCapEF, weightIndex, chernU, flagChernU]

/-- The cap (7.8) vanishes below the fibre dimension (`N = 2`, `k = 0`, degree `0`).
Catalogue: qt-def-n-on-the-biadjointness-cup-cap-2-morphisms-of-u. -/
theorem gammaCapEF_below : gammaCapEF 2 (-2) 0 0 = 0 := by
  norm_num [gammaCapEF, weightIndex, chernU]

/-- The cup (7.6) for `N = 2` at weight `0`: `1 ↦ ξ₁ + ξ₂` (the middle dumbbell `x_{1,2}` is `0`).
Catalogue: qt-def-n-on-the-biadjointness-cup-cap-2-morphisms-of-u. -/
theorem gammaCupEF_two : gammaCupEF 2 0 = xi ⟨0, by simp⟩ + xi ⟨1, by simp⟩ := by
  have hK : (weightIndex 2 0).toNat = 1 := by norm_num [weightIndex]
  have h0 : chernU (N := 2) (ns := [0, 0 + 2, 0]) ⟨1, by simp⟩ ((0 : ℕ) : ℤ) = 1 := by
    simp [chernU, flagChernU]
  have hc : chernU (N := 2) (ns := [0, 0 + 2, 0]) ⟨1, by simp⟩ ((1 : ℕ) : ℤ) = 0 := by
    have h1 := Ideal.subset_span (s := flagRelations 2 [0, 0 + 2, 0])
      (Or.inl ⟨⟨1, by simp⟩, 0, rfl⟩)
    have h2 := Ideal.subset_span (s := flagRelations 2 [0, 0 + 2, 0])
      (Or.inr (Or.inr (Or.inr (Or.inl ⟨⟨1, by simp⟩, ⟨0, by omega⟩, by simp, rfl⟩))))
    simp only [chernU, Nat.cast_one, if_neg (show ¬ (1 : ℤ) < 0 by omega), Int.toNat_one,
      Ideal.Quotient.eq_zero_iff_mem]
    convert Ideal.sub_mem _ h1 h2 using 1
    simp [Finset.sum_range_succ, flagChernU, flagChernQ]
  simp only [gammaCupEF, hK]
  simp at h0 hc
  simp [Finset.sum_range_succ, h0, hc]

/-- The fake bubble relation (7.41) in degree `2` (`N = 2`, weight `0`): `M₀Q₁ + M₁Q₀ = 0`.
Catalogue: qt-def-image-of-fake-bubbles-under-n. -/
theorem gammaBubble_relation : gammaCwBubble 2 0 0 * gammaCcwBubble 2 0 1 +
    gammaCwBubble 2 0 1 * gammaCcwBubble 2 0 0 = 0 := by
  have h := flagRelations_mk_eq_zero (N := 2) (ns := [0]) (Or.inl ⟨⟨0, by simp⟩, 0, rfl⟩)
  norm_num [Finset.sum_range_succ, flagChernU, flagChernQ] at h
  norm_num [gammaCwBubble, gammaCcwBubble, weightIndex, Finset.sum_range_succ, chernU, chernQ,
    flagChernU, flagChernQ] at h ⊢
  linear_combination (-2 : FlagRing 2 [0]) * h

/-- The counterclockwise bubble is cap ∘ cup: `Q₁ = Γ(cap)(ξ₁) + Γ(cap)(ξ₂)` (`N = 2`, weight `0`,
where `Γ(cup)(1) = ξ₁ + ξ₂`).
Catalogue: qt-def-image-of-fake-bubbles-under-n. -/
theorem gammaCcwBubble_eq_cap : gammaCcwBubble 2 0 1 = gammaCapEF 2 0 1 0 + gammaCapEF 2 0 0 1 := by
  norm_num [gammaCcwBubble, gammaCapEF, weightIndex, Finset.sum_range_succ, chernU, flagChernU]
  ring

/-- Degree-zero bubbles are `1`, as `UStarRepresentation.degreeZeroBubble` requires.
Catalogue: qt-def-image-of-fake-bubbles-under-n. -/
theorem gammaBubble_zero (N : ℕ) (n : ℤ) : gammaCwBubble N n 0 = 1 ∧ gammaCcwBubble N n 0 = 1 := by
  simp [gammaCwBubble, gammaCcwBubble, chernU, chernQ, flagChernU, flagChernQ]

/-- Degenerate case: `H_{0,1}` (`N = 1`, `n = -1`) is a point, so the dot acts by `0`.
Catalogue: qt-def-n-on-the-dot-generators-zn-n-as-multiplication-by. -/
theorem gammaDot_point : gammaDot 1 (-1) 1 = 0 := by
  have hu : chernU (N := 1) (ns := [-1, -1 + 2]) ⟨0, by simp⟩ 1 = 0 := by
    have := flagRelations_mk_eq_zero (N := 1) (ns := [-1, -1 + 2])
      (r := X (.u ⟨0, by simp⟩ ⟨0, by omega⟩))
      (Or.inr (Or.inr (Or.inl ⟨⟨0, by simp⟩, ⟨0, by omega⟩, by norm_num, rfl⟩)))
    exact this
  have hq : chernQ (N := 1) (ns := [-1, -1 + 2]) ⟨1, by simp⟩ 1 = 0 := by
    have := flagRelations_mk_eq_zero (N := 1) (ns := [-1, -1 + 2])
      (r := X (.q ⟨1, by simp⟩ ⟨0, by omega⟩))
      (Or.inr (Or.inr (Or.inr (Or.inl ⟨⟨1, by simp⟩, ⟨0, by omega⟩, by norm_num, rfl⟩))))
    exact this
  rw [gammaDot_one, hu, hq, add_zero, neg_zero]

/-- `Γ(z_n)` is a bimodule map over the end maps (6.19)-(6.20) and raises degree by `2`.
Catalogue: qt-def-n-on-the-dot-generators-zn-n-as-multiplication-by. -/
theorem gammaDot_bimodule_degree (N : ℕ) (n d : ℤ) :
    (∀ (a : FlagRing N [n]) x, gammaDot N n (headHom rfl a * x) = headHom rfl a * gammaDot N n x) ∧
    (∀ (a : FlagRing N [n + 2]) x,
      gammaDot N n (lastHom rfl a * x) = lastHom rfl a * gammaDot N n x) ∧
    ∀ x ∈ gradedPiece d, gammaDot N n x ∈ gradedPiece (d + 2) := by
  refine ⟨fun a x => mul_left_comm _ _ _, fun a x => mul_left_comm _ _ _, fun x hx => ?_⟩
  obtain ⟨p, hp, rfl⟩ := hx
  refine ⟨X (.xi ⟨0, by simp⟩) * p, ?_, by simp [gammaDot, xi]⟩
  rw [SetLike.mem_coe, mem_weightedHomogeneousSubmodule]
  convert (isWeightedHomogeneous_X ℚ (flagDegree N) (FlagVar.xi ⟨0, by simp⟩)).mul hp using 1
  simp only [flagDegree]
  ring

/-- Reuse: `divDiff` is Canon's Demazure operator `∂₀(P) = (P - s₀ P)/(X₁ - X₀)` on `ℚ[X₀, X₁]`,
with the same sign: `divDiff X₁ X₀ m₁ m₂ = ∂₀(X₁^{m₁} X₀^{m₂})`.
Catalogue: qt-def-demazure-divided-difference-operator-represented-on-flag-var. -/
theorem divDiff_eq_demazure (m₁ m₂ : ℕ) :
    divDiff (X 1 : MvPolynomial (Fin 2) ℚ) (X 0) m₁ m₂ =
      demazure ℚ (0 : Fin 1) (X 1 ^ m₁ * X 0 ^ m₂) := by
  have hk : (X (0 : Fin 1).succ - X (0 : Fin 1).castSucc) * divDiff (X 1) (X 0) m₁ m₂ =
      (X 1 ^ m₁ * X 0 ^ m₂ : MvPolynomial (Fin 2) ℚ) -
        rename (Equiv.Perm.coxeterGen 1 0) (X 1 ^ m₁ * X 0 ^ m₂) := by
    simp only [Fin.succ_zero_eq_one, Fin.castSucc_zero, mul_divDiff, map_mul, map_pow, rename_X,
      Equiv.Perm.coxeterGen_eq_swap]
    simp
    ring
  have hd : (X (0 : Fin 1).succ - X (0 : Fin 1).castSucc : MvPolynomial (Fin 2) ℚ) ≠ 0 :=
    sub_ne_zero.mpr (X_injective.ne (Fin.castSucc_lt_succ (i := 0)).ne')
  have h : (X (0 : Fin 1).succ - X (0 : Fin 1).castSucc) *
      demazure ℚ (0 : Fin 1) (X 1 ^ m₁ * X 0 ^ m₂) =
      (X 1 ^ m₁ * X 0 ^ m₂ : MvPolynomial (Fin 2) ℚ) -
        rename (Equiv.Perm.coxeterGen 1 0) (X 1 ^ m₁ * X 0 ^ m₂) :=
    Classical.epsilon_spec (p := fun Q => (X (0 : Fin 1).succ - X (0 : Fin 1).castSucc) * Q =
      (X 1 ^ m₁ * X 0 ^ m₂ : MvPolynomial (Fin 2) ℚ) -
        rename (Equiv.Perm.coxeterGen 1 0) (X 1 ^ m₁ * X 0 ^ m₂)) ⟨_, hk⟩
  exact mul_left_cancel₀ hd (hk.trans h.symm)

/-- `Γ(Û_n)(ξ_left) = -1`: divided difference by `ξ_right - ξ_left`.
Catalogue: qt-def-demazure-divided-difference-operator-represented-on-flag-var. -/
theorem gammaCrossF_one_zero (N : ℕ) (n : ℤ) : gammaCrossF N n 1 0 = -1 := by
  simp [gammaCrossF, divDiff]

/-- Test (Remark 7.4) for `Û_n`: `Γ(Û_n)(ξ₁^m ξ₂^m) = 0`.
Catalogue: qt-def-demazure-divided-difference-operator-represented-on-flag-var. -/
theorem gammaCrossF_diag (N : ℕ) (n : ℤ) (m : ℕ) : gammaCrossF N n m m = 0 := by
  simp [gammaCrossF, divDiff]

/-- The cap (7.9) for `N = 1` at weight `1` (`k = 1`): `1 ↦ y₀ = 1`.
Catalogue: qt-def-n-on-the-biadjointness-cup-cap-2-morphisms-of-u. -/
theorem gammaCapFE_point : gammaCapFE 1 (-1) 0 0 = 1 := by
  norm_num [gammaCapFE, weightIndex, chernQ, flagChernQ]

/-- The cap (7.9) vanishes below the fibre dimension (`N = 2`, weight `2`, degree `0`).
Catalogue: qt-def-n-on-the-biadjointness-cup-cap-2-morphisms-of-u. -/
theorem gammaCapFE_below : gammaCapFE 2 0 0 0 = 0 := by
  norm_num [gammaCapFE, weightIndex, chernQ]

/-- The cup (7.7) for `N = 2` into `H_{1,0,1}`: `1 ↦ ξ₁ + ξ₂` (the middle dumbbell `y_{1,-2}` is
`0`, while the outer `y_{1,0}` is not).
Catalogue: qt-def-n-on-the-biadjointness-cup-cap-2-morphisms-of-u. -/
theorem gammaCupFE_two : gammaCupFE 2 (-2) = xi ⟨0, by simp⟩ + xi ⟨1, by simp⟩ := by
  have hK : (((2 : ℕ) : ℤ) - weightIndex 2 (-2 + 2)).toNat = 1 := by norm_num [weightIndex]
  have h0 : chernQ (N := 2) (ns := [-2 + 2, -2, -2 + 2]) ⟨1, by simp⟩ ((0 : ℕ) : ℤ) = 1 := by
    simp [chernQ, flagChernQ]
  have hc : chernQ (N := 2) (ns := [-2 + 2, -2, -2 + 2]) ⟨1, by simp⟩ ((1 : ℕ) : ℤ) = 0 := by
    have h1 := Ideal.subset_span (s := flagRelations 2 [-2 + 2, -2, -2 + 2])
      (Or.inl ⟨⟨1, by simp⟩, 0, rfl⟩)
    have h2 := Ideal.subset_span (s := flagRelations 2 [-2 + 2, -2, -2 + 2])
      (Or.inr (Or.inr (Or.inl ⟨⟨1, by simp⟩, ⟨0, by omega⟩, by simp, rfl⟩)))
    simp only [chernQ, Nat.cast_one, if_neg (show ¬ (1 : ℤ) < 0 by omega), Int.toNat_one,
      Ideal.Quotient.eq_zero_iff_mem]
    convert Ideal.sub_mem _ h1 h2 using 1
    simp [Finset.sum_range_succ, flagChernU, flagChernQ]
  simp only [gammaCupFE, hK]
  simp at h0 hc
  simp [Finset.sum_range_succ, h0, hc]

/-- A signed Chern class of non-positive degree `d` is `1` if `d = 0` and `0` otherwise. -/
theorem neg_one_pow_mul_chernU_of_nonpos {N : ℕ} {ns : List ℤ} (i : Fin ns.length) {d : ℤ}
    (hd : d ≤ 0) : (-1 : FlagRing N ns) ^ d.natAbs * chernU i d = if d = 0 then 1 else 0 := by
  rcases hd.lt_or_eq with h | rfl
  · simp [chernU, h, h.ne]
  · simp [chernU, flagChernU]

/-- A signed Chern class of non-positive degree `d` is `1` if `d = 0` and `0` otherwise. -/
theorem neg_one_pow_mul_chernQ_of_nonpos {N : ℕ} {ns : List ℤ} (i : Fin ns.length) {d : ℤ}
    (hd : d ≤ 0) : (-1 : FlagRing N ns) ^ d.natAbs * chernQ i d = if d = 0 then 1 else 0 := by
  rcases hd.lt_or_eq with h | rfl
  · simp [chernQ, h, h.ne]
  · simp [chernQ, flagChernQ]

/-- A double sum over `l ≤ K`, `j ≤ K - l` with one non-zero term `(0, j₀)`. -/
theorem sum_range_sum_range_eq_single {R : Type*} [AddCommMonoid R] (K j₀ : ℕ)
    (f : ℕ → ℕ → R) (hj₀ : j₀ ≤ K) (h : ∀ l j, l ≤ K → j ≤ K - l → (l ≠ 0 ∨ j ≠ j₀) → f l j = 0) :
    ∑ l ∈ range (K + 1), ∑ j ∈ range (K - l + 1), f l j = f 0 j₀ := by
  rw [Finset.sum_eq_single 0]
  · rw [Finset.sum_eq_single j₀]
    · intro j hj hne
      rw [Finset.mem_range] at hj
      exact h 0 j (Nat.zero_le _) (by omega) (Or.inr hne)
    · intro hj
      rw [Finset.mem_range] at hj
      omega
  · intro l hl hne
    rw [Finset.mem_range] at hl
    exact Finset.sum_eq_zero fun j hj => by
      rw [Finset.mem_range] at hj
      exact h l j (by omega) (by omega) (Or.inl hne)
  · intro h0
    simp at h0

/-- The cap (7.9) below and at the top degree `k` of the fibre (`0 ≤ k < N`).
Catalogue: qt-def-n-on-the-biadjointness-cup-cap-2-morphisms-of-u. -/
theorem gammaCapFE_of_le (N : ℕ) (n : ℤ) (h₁ : -(N : ℤ) ≤ n) (h₃ : (n + N) % 2 = 0)
    (m₁ m₂ : ℕ) (h : m₁ + m₂ ≤ (weightIndex N n).toNat) :
    gammaCapFE N n m₁ m₂ = if m₁ + m₂ = (weightIndex N n).toNat then 1 else 0 := by
  have hK : ((weightIndex N n).toNat : ℤ) = weightIndex N n :=
    Int.toNat_of_nonneg (by simp only [weightIndex]; omega)
  have hw : weightIndex N (n + 2) = weightIndex N n + 1 := by simp only [weightIndex]; omega
  simp only [gammaCapFE]
  rw [neg_one_pow_mul_chernQ_of_nonpos _ (by omega)]
  split_ifs <;> first | rfl | omega

/-- The cap (7.8) below and at the top degree `N - k - 1` of the fibre (`0 ≤ k < N`).
Catalogue: qt-def-n-on-the-biadjointness-cup-cap-2-morphisms-of-u. -/
theorem gammaCapEF_of_le (N : ℕ) (n : ℤ) (h₂ : n + 2 ≤ N) (h₃ : (n + N) % 2 = 0)
    (m₁ m₂ : ℕ) (h : m₁ + m₂ ≤ (N - weightIndex N (n + 2)).toNat) :
    gammaCapEF N n m₁ m₂ = if m₁ + m₂ = (N - weightIndex N (n + 2)).toNat then 1 else 0 := by
  have hw : weightIndex N (n + 2) = weightIndex N n + 1 := by simp only [weightIndex]; omega
  have hK : ((N - weightIndex N (n + 2)).toNat : ℤ) = N - weightIndex N (n + 2) :=
    Int.toNat_of_nonneg (by simp only [weightIndex]; omega)
  simp only [gammaCapEF]
  rw [neg_one_pow_mul_chernU_of_nonpos _ (by omega)]
  split_ifs <;> first | rfl | omega

/-- Test (Lemma 7.5), zigzag on `Γ(E1_n) = H_{k,k+1}`, cup at the source: `Γ(cup)(1)` of (7.6)
in `H_{k,k+1,k}`, tensored with `E1_n`, then the cap (7.9) on the last two strands (its end classes
`x_{ℓ,n+2}` and `ξ₁` pass through; `ξ₂^j` goes to `gammaCapFE N n j 0` at the right end), is `1`.
Catalogue: qt-def-n-on-the-biadjointness-cup-cap-2-morphisms-of-u. -/
theorem gamma_zigzag_E_source (N : ℕ) (n : ℤ) (h₁ : -(N : ℤ) ≤ n) (h₂ : n + 2 ≤ N)
    (h₃ : (n + N) % 2 = 0) :
    ∑ l ∈ range ((weightIndex N n).toNat + 1), ∑ j ∈ range ((weightIndex N n).toNat - l + 1),
      (-1) ^ l * xi (ns := [n, n + 2]) ⟨0, by simp⟩ ^ ((weightIndex N n).toNat - l - j) *
        lastHom (ns := [n, n + 2]) (n := n + 2) rfl (gammaCapFE N n j 0) *
          chernU ⟨1, by simp⟩ l = 1 := by
  rw [sum_range_sum_range_eq_single _ (weightIndex N n).toNat _ le_rfl]
  · simp [gammaCapFE_of_le N n h₁ h₃ (weightIndex N n).toNat 0 (by simp),
      chernU, flagChernU, map_one]
  · intro l j hl hj hne
    simp [gammaCapFE_of_le N n h₁ h₃ j 0 (by omega), show j ≠ (weightIndex N n).toNat by omega]

/-- Test (Lemma 7.5), zigzag on `Γ(E1_n) = H_{k,k+1}`, cup at the target: `Γ(cup)(1)` of (7.7)
in `H_{k+1,k,k+1}` after `E1_n`, then the cap (7.8) on the first two strands, is `1`.
Catalogue: qt-def-n-on-the-biadjointness-cup-cap-2-morphisms-of-u. -/
theorem gamma_zigzag_E_target (N : ℕ) (n : ℤ) (h₁ : -(N : ℤ) ≤ n) (h₂ : n + 2 ≤ N)
    (h₃ : (n + N) % 2 = 0) :
    ∑ l ∈ range ((N - weightIndex N (n + 2)).toNat + 1),
      ∑ j ∈ range ((N - weightIndex N (n + 2)).toNat - l + 1),
        (-1) ^ l * headHom (ns := [n, n + 2]) (n := n) rfl
          (gammaCapEF N n 0 ((N - weightIndex N (n + 2)).toNat - l - j)) *
          xi ⟨0, by simp⟩ ^ j * chernQ ⟨0, by simp⟩ l = 1 := by
  rw [sum_range_sum_range_eq_single _ 0 _ (Nat.zero_le _)]
  · simp [gammaCapEF_of_le N n h₂ h₃ 0 (N - weightIndex N (n + 2)).toNat (by simp),
      chernQ, flagChernQ, map_one]
  · intro l j hl hj hne
    simp [gammaCapEF_of_le N n h₂ h₃ 0 ((N - weightIndex N (n + 2)).toNat - l - j) (by omega),
      show (N - weightIndex N (n + 2)).toNat - l - j ≠ (N - weightIndex N (n + 2)).toNat by omega]

/-- Test (Lemma 7.5), zigzag on `Γ(F1_{n+2}) = H_{k+1,k}`, cup at the source: `Γ(cup)(1)` of
(7.7), tensored with `F1_{n+2}`, then the cap (7.8) on the last two strands, is `1`.
Catalogue: qt-def-n-on-the-biadjointness-cup-cap-2-morphisms-of-u. -/
theorem gamma_zigzag_F_source (N : ℕ) (n : ℤ) (h₁ : -(N : ℤ) ≤ n) (h₂ : n + 2 ≤ N)
    (h₃ : (n + N) % 2 = 0) :
    ∑ l ∈ range ((N - weightIndex N (n + 2)).toNat + 1),
      ∑ j ∈ range ((N - weightIndex N (n + 2)).toNat - l + 1),
        (-1) ^ l *
          xi (ns := [n + 2, n]) ⟨0, by simp⟩ ^ ((N - weightIndex N (n + 2)).toNat - l - j) *
          lastHom (ns := [n + 2, n]) (n := n) rfl (gammaCapEF N n j 0) *
          chernQ ⟨1, by simp⟩ l = 1 := by
  rw [sum_range_sum_range_eq_single _ (N - weightIndex N (n + 2)).toNat _ le_rfl]
  · simp [gammaCapEF_of_le N n h₂ h₃ (N - weightIndex N (n + 2)).toNat 0 (by simp),
      chernQ, flagChernQ, map_one]
  · intro l j hl hj hne
    simp [gammaCapEF_of_le N n h₂ h₃ j 0 (by omega),
      show j ≠ (N - weightIndex N (n + 2)).toNat by omega]

/-- Test (Lemma 7.5), zigzag on `Γ(F1_{n+2}) = H_{k+1,k}`, cup at the target: `Γ(cup)(1)` of
(7.6) after `F1_{n+2}`, then the cap (7.9) on the first two strands, is `1`.
Catalogue: qt-def-n-on-the-biadjointness-cup-cap-2-morphisms-of-u. -/
theorem gamma_zigzag_F_target (N : ℕ) (n : ℤ) (h₁ : -(N : ℤ) ≤ n) (h₂ : n + 2 ≤ N)
    (h₃ : (n + N) % 2 = 0) :
    ∑ l ∈ range ((weightIndex N n).toNat + 1), ∑ j ∈ range ((weightIndex N n).toNat - l + 1),
      (-1) ^ l * headHom (ns := [n + 2, n]) (n := n + 2) rfl
        (gammaCapFE N n 0 ((weightIndex N n).toNat - l - j)) *
        xi ⟨0, by simp⟩ ^ j * chernU ⟨0, by simp⟩ l = 1 := by
  rw [sum_range_sum_range_eq_single _ 0 _ (Nat.zero_le _)]
  · simp [gammaCapFE_of_le N n h₁ h₃ 0 (weightIndex N n).toNat (by simp),
      chernU, flagChernU, map_one]
  · intro l j hl hj hne
    simp [gammaCapFE_of_le N n h₁ h₃ 0 ((weightIndex N n).toNat - l - j) (by omega),
      show (weightIndex N n).toNat - l - j ≠ (weightIndex N n).toNat by omega]

/-- The point of `H*(ℙ¹) = ℚ[ξ]/ξ²` used to evaluate `FlagRing 2 [-2, 0]`:
`c₁(U₁) ↦ ε`, `c₁(ℂ²/U₁) ↦ -ε`, `ξ₀ ↦ ε`, all other generators `↦ 0`. -/
def pOneEval : FlagVar 2 [(-2 : ℤ), 0].length → DualNumber ℚ
  | .u i j => if i.val = 1 ∧ j.val = 0 then DualNumber.eps else 0
  | .q i j => if i.val = 1 ∧ j.val = 0 then -DualNumber.eps else 0
  | .xi i => if i.val = 0 then DualNumber.eps else 0

/-- `pOneEval` on `c_j(U_i)`. -/
theorem aeval_pOneEval_flagChernU (i : Fin [(-2 : ℤ), 0].length) (j : ℕ) :
    aeval pOneEval (flagChernU 2 i j) =
      if j = 0 then 1 else if i.val = 1 ∧ j = 1 then DualNumber.eps else 0 := by
  rcases j with _ | _ | _ | j <;> simp [flagChernU, pOneEval]

/-- `pOneEval` on `c_j(ℂ²/U_i)`. -/
theorem aeval_pOneEval_flagChernQ (i : Fin [(-2 : ℤ), 0].length) (j : ℕ) :
    aeval pOneEval (flagChernQ 2 i j) =
      if j = 0 then 1 else if i.val = 1 ∧ j = 1 then -DualNumber.eps else 0 := by
  rcases j with _ | _ | _ | j <;> simp [flagChernQ, pOneEval]

/-- Non-degeneracy with two positions: `ξ₀ ≠ 0` in `FlagRing 2 [-2, 0] = H*(ℙ¹)`.
Catalogue: qt-con-flag-variety-categorification-of-the-idempotented-quantum-sl. -/
theorem xi_ne_zero_pOne : xi (N := 2) (ns := [-2, 0]) ⟨0, by simp⟩ ≠ 0 := by
  have hle : Ideal.span (flagRelations 2 [-2, 0]) ≤
      RingHom.ker (aeval (R := ℚ) pOneEval).toRingHom := by
    rw [Ideal.span_le]
    intro r hr
    rw [SetLike.mem_coe, RingHom.mem_ker]
    rcases hr with ⟨i, d, rfl⟩ | ⟨i, i', d, h, rfl⟩ | ⟨i, j, hj, rfl⟩ | ⟨i, j, hj, rfl⟩ |
      ⟨i, hi, rfl⟩ | ⟨hw, -⟩
    · simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, map_sum, map_mul,
        aeval_pOneEval_flagChernU, aeval_pOneEval_flagChernQ]
      rcases d with _ | _ | d
      · simp only [Finset.sum_range_succ, Finset.sum_range_zero]
        split_ifs <;> simp_all
      · simp [Finset.sum_range_succ, DualNumber.eps_mul_eps]
      · refine Finset.sum_eq_zero fun j hj => ?_
        rw [Finset.mem_range] at hj
        split_ifs <;> first | omega | simp
    · have h2 := i'.2
      simp only [List.length_cons, List.length_nil] at h2
      obtain rfl : i = ⟨0, by simp⟩ := Fin.ext (by show i.val = 0; omega)
      obtain rfl : i' = ⟨1, by simp⟩ := Fin.ext (by show i'.val = 1; omega)
      split_ifs with hc
      · simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, map_sub, map_add, map_mul, aeval_X,
          aeval_pOneEval_flagChernU]
        rcases d with _ | d <;> simp [pOneEval]
      · exact absurd (by simp) hc
    · have h2 := i.2
      simp only [List.length_cons, List.length_nil] at h2
      simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, aeval_X, pOneEval]
      rw [if_neg]
      rintro ⟨h1, h0⟩
      obtain rfl : i = ⟨1, by simp⟩ := Fin.ext h1
      simp [h0] at hj
    · simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, aeval_X, pOneEval]
      rw [if_neg]
      rintro ⟨h1, h0⟩
      obtain rfl : i = ⟨1, by simp⟩ := Fin.ext h1
      simp [h0] at hj
    · simp only [List.length_cons, List.length_nil] at hi
      simp [pOneEval, show i.val ≠ 0 by omega]
    · exact absurd ⟨by simp, by simp, fun i i' h => by
        have := i'.2
        simp only [List.length_cons, List.length_nil] at this
        obtain rfl : i = ⟨0, by simp⟩ := Fin.ext (by show i.val = 0; omega)
        obtain rfl : i' = ⟨1, by simp⟩ := Fin.ext (by show i'.val = 1; omega)
        simp⟩ hw
  intro h0
  have hmem : (X (.xi ⟨0, by simp⟩) : MvPolynomial (FlagVar 2 [(-2 : ℤ), 0].length) ℚ) ∈
      Ideal.span (flagRelations 2 [-2, 0]) := Ideal.Quotient.eq_zero_iff_mem.1 h0
  have h1 := congrArg TrivSqZeroExt.snd (RingHom.mem_ker.1 (hle hmem))
  simp [pOneEval] at h1

/-- Test (7.3) with its grading: `Γ_N(E1_n{s})` in degree `j` is `(H_{k,k+1})_{j-s-(1-N+k)}`
(`(M{r})_j = M_{j-r}`).
Catalogue: qt-con-flag-variety-categorification-of-the-idempotented-quantum-sl. -/
theorem gammaOne_E (N : ℕ) (n s j : ℤ) (f : GammaOneCarrier N [(pathE n, s)]) :
    f ∈ GammaOne N [(pathE n, s)] j ↔
      (show FlagRing N [n, n + 2] from f ⟨0, Nat.zero_lt_one⟩) ∈
        gradedPiece (j - s - (1 - N + (n + N) / 2)) := by
  have hs : gammaOneShift N [(pathE n, s)] ⟨0, by simp⟩ = s + (1 - N + (n + N) / 2) := by
    simp [gammaOneShift, (gamma_E N n).2]
  simp only [GammaOne, Submodule.mem_pi, Set.mem_univ, true_implies]
  constructor
  · intro h
    rw [sub_sub, ← hs]
    exact h _
  · intro h i
    obtain rfl : i = ⟨0, by simp⟩ := Fin.ext (by
      show i.val = 0
      have := i.2
      simp only [List.length_singleton] at this
      omega)
    rw [hs, ← sub_sub]
    exact h

/-- `Γ_N` of the empty formal sum is the zero module in every degree.
Catalogue: qt-con-flag-variety-categorification-of-the-idempotented-quantum-sl. -/
theorem gammaOne_nil_subsingleton (N : ℕ) {a b : Weight} (j : ℤ) :
    Subsingleton (GammaOne N ([] : OneMorphism a b) j) :=
  ⟨fun x y => Subtype.ext (funext fun i => Fin.elim0 i)⟩

/-- Membership in `Γ_N` of a single shifted word `p{s}`. -/
theorem mem_gammaOne_singleton (N : ℕ) {a b : Weight} (s j : ℤ) (p : Quiver.Path a b)
    (v : GammaOneCarrier N ([(p, s)] : OneMorphism a b)) :
    v ∈ GammaOne N ([(p, s)] : OneMorphism a b) j ↔
      v ⟨0, Nat.zero_lt_one⟩ ∈ gradedPiece (j - (s + wordGammaShift N p)) := by
  simp only [GammaOne, Submodule.mem_pi, Set.mem_univ, true_implies]
  constructor
  · intro h
    exact h _
  · intro h i
    obtain rfl : i = ⟨0, Nat.zero_lt_one⟩ := Fin.ext (Nat.lt_one_iff.1 i.2)
    exact h

/-- The graded pieces multiply. -/
theorem mul_mem_gradedPiece {N : ℕ} {ns : List ℤ} {x y : FlagRing N ns} {d e : ℤ}
    (hx : x ∈ gradedPiece d) (hy : y ∈ gradedPiece e) : x * y ∈ gradedPiece (d + e) := by
  obtain ⟨p, hp, rfl⟩ := hx
  obtain ⟨q, hq, rfl⟩ := hy
  refine ⟨p * q, ?_, by simp⟩
  rw [SetLike.mem_coe, mem_weightedHomogeneousSubmodule] at hp hq ⊢
  exact hp.mul hq

/-- `1` has degree `0`. -/
theorem one_mem_gradedPiece {N : ℕ} {ns : List ℤ} : (1 : FlagRing N ns) ∈ gradedPiece 0 := by
  refine ⟨1, ?_, by simp⟩
  rw [SetLike.mem_coe, mem_weightedHomogeneousSubmodule]
  exact isWeightedHomogeneous_one ℚ _

/-- Powers of a homogeneous element. -/
theorem pow_mem_gradedPiece {N : ℕ} {ns : List ℤ} {x : FlagRing N ns} {d : ℤ}
    (hx : x ∈ gradedPiece d) (k : ℕ) : x ^ k ∈ gradedPiece (k * d) := by
  induction k with
  | zero => simpa using one_mem_gradedPiece
  | succ k ih =>
    rw [pow_succ]
    convert mul_mem_gradedPiece ih hx using 2
    push_cast
    ring

/-- `ξ` has degree `2`. -/
theorem xi_mem_gradedPiece {N : ℕ} {ns : List ℤ} (i : Fin ns.length) :
    xi (N := N) i ∈ gradedPiece 2 := by
  refine ⟨X (.xi i), ?_, rfl⟩
  rw [SetLike.mem_coe, mem_weightedHomogeneousSubmodule]
  exact isWeightedHomogeneous_X ℚ (flagDegree N) (FlagVar.xi i)

/-- `c_l(U_i)` has degree `2l`. -/
theorem chernU_mem_gradedPiece {N : ℕ} {ns : List ℤ} (i : Fin ns.length) (l : ℕ) :
    chernU (N := N) i l ∈ gradedPiece (2 * (l : ℤ)) := by
  rw [chernU, if_neg (by omega), Int.toNat_natCast]
  rcases l with _ | j
  · simpa [flagChernU] using one_mem_gradedPiece (N := N) (ns := ns)
  · simp only [flagChernU]
    split_ifs with h
    · refine ⟨X (.u i ⟨j, h⟩), ?_, rfl⟩
      rw [SetLike.mem_coe, mem_weightedHomogeneousSubmodule]
      convert isWeightedHomogeneous_X ℚ (flagDegree N) (FlagVar.u i ⟨j, h⟩) using 1
      simp [flagDegree]
    · rw [map_zero]
      exact zero_mem _

/-- `c_l(ℂ^N/U_i)` has degree `2l`. -/
theorem chernQ_mem_gradedPiece {N : ℕ} {ns : List ℤ} (i : Fin ns.length) (l : ℕ) :
    chernQ (N := N) i l ∈ gradedPiece (2 * (l : ℤ)) := by
  rw [chernQ, if_neg (by omega), Int.toNat_natCast]
  rcases l with _ | j
  · simpa [flagChernQ] using one_mem_gradedPiece (N := N) (ns := ns)
  · simp only [flagChernQ]
    split_ifs with h
    · refine ⟨X (.q i ⟨j, h⟩), ?_, rfl⟩
      rw [SetLike.mem_coe, mem_weightedHomogeneousSubmodule]
      convert isWeightedHomogeneous_X ℚ (flagDegree N) (FlagVar.q i ⟨j, h⟩) using 1
      simp [flagDegree]
    · rw [map_zero]
      exact zero_mem _

/-- The cup (7.6) is homogeneous of cohomological degree `2k = n + N`. -/
theorem gammaCupEF_mem_gradedPiece (N : ℕ) (n : ℤ) (h₁ : -(N : ℤ) ≤ n) (h₃ : (n + N) % 2 = 0) :
    gammaCupEF N n ∈ gradedPiece (n + N) := by
  have hK : (2 * ((weightIndex N n).toNat : ℤ)) = n + N := by
    rw [Int.toNat_of_nonneg (by simp only [weightIndex]; omega)]
    simp only [weightIndex]
    omega
  rw [← hK]
  simp only [gammaCupEF]
  refine Submodule.sum_mem _ fun l hl => Submodule.sum_mem _ fun j hj => ?_
  rw [Finset.mem_range] at hl hj
  rw [show 2 * (((weightIndex N n).toNat : ℕ) : ℤ) =
    (l : ℤ) * 0 + (((weightIndex N n).toNat - l - j : ℕ) : ℤ) * 2 + (j : ℤ) * 2 + 2 * (l : ℤ) by
      omega]
  exact mul_mem_gradedPiece (mul_mem_gradedPiece (mul_mem_gradedPiece
    (pow_mem_gradedPiece (neg_mem one_mem_gradedPiece) l)
    (pow_mem_gradedPiece (xi_mem_gradedPiece _) _))
    (pow_mem_gradedPiece (xi_mem_gradedPiece _) j)) (chernU_mem_gradedPiece _ l)

/-- The cup (7.7) is homogeneous of cohomological degree `2(N - k) = N - m - 2`. -/
theorem gammaCupFE_mem_gradedPiece (N : ℕ) (m : ℤ) (h₂ : m + 2 ≤ N) (h₃ : (m + N) % 2 = 0) :
    gammaCupFE N m ∈ gradedPiece (N - (m + 2)) := by
  have hK : (2 * ((N - weightIndex N (m + 2)).toNat : ℤ)) = N - (m + 2) := by
    rw [Int.toNat_of_nonneg (by simp only [weightIndex]; omega)]
    simp only [weightIndex]
    omega
  rw [← hK]
  simp only [gammaCupFE]
  refine Submodule.sum_mem _ fun l hl => Submodule.sum_mem _ fun j hj => ?_
  rw [Finset.mem_range] at hl hj
  rw [show 2 * (((N - weightIndex N (m + 2)).toNat : ℕ) : ℤ) =
    (l : ℤ) * 0 + (((N - weightIndex N (m + 2)).toNat - l - j : ℕ) : ℤ) * 2 + (j : ℤ) * 2 +
      2 * (l : ℤ) by
      omega]
  exact mul_mem_gradedPiece (mul_mem_gradedPiece (mul_mem_gradedPiece
    (pow_mem_gradedPiece (neg_mem one_mem_gradedPiece) l)
    (pow_mem_gradedPiece (xi_mem_gradedPiece _) _))
    (pow_mem_gradedPiece (xi_mem_gradedPiece _) j)) (chernQ_mem_gradedPiece _ l)

/-- Test (p.55, (7.6)): `Γ_N(cup)(1)` lies in degree `1 + n` of `Γ_N(FE1_n) = H_{k,k+1,k}{1-N}`
(`(M{r})_j = M_{j-r}`), for every admissible `n` (`n = 2k - N`, `k ≥ 0`).
Catalogue: qt-con-flag-variety-categorification-of-the-idempotented-quantum-sl. -/
theorem gammaCupEF_mem_gammaOne (N : ℕ) (n : ℤ) (h₁ : -(N : ℤ) ≤ n) (h₃ : (n + N) % 2 = 0)
    (f : GammaOneCarrier N [((pathE n).cons (Gen.F n), 0)])
    (hf : (show FlagRing N [n, n + 2, n] from f ⟨0, Nat.zero_lt_one⟩) = gammaCupEF N n) :
    f ∈ GammaOne N [((pathE n).cons (Gen.F n), 0)] (1 + n) := by
  refine (mem_gammaOne_singleton N 0 (1 + n) ((pathE n).cons (Gen.F n)) f).2 ?_
  rw [(wordGammaShift_cup N n).1,
    show (1 + n - (0 + (1 - (N : ℤ)))) = n + N by omega]
  have h := gammaCupEF_mem_gradedPiece N n h₁ h₃
  rw [← hf] at h
  exact h

/-- Test (p.55, (7.7)): `Γ_N(cup-hat)(1)` lies in degree `1 - (m + 2)` of
`Γ_N(EF1_{m+2}) = H_{k,k-1,k}{1-N}`, for every admissible `m + 2 = 2k - N` (`k ≤ N`).
Catalogue: qt-con-flag-variety-categorification-of-the-idempotented-quantum-sl. -/
theorem gammaCupFE_mem_gammaOne (N : ℕ) (m : ℤ) (h₂ : m + 2 ≤ N) (h₃ : (m + N) % 2 = 0)
    (f : GammaOneCarrier N [((pathF m).cons (Gen.E m), 0)])
    (hf : (show FlagRing N [m + 2, m, m + 2] from f ⟨0, Nat.zero_lt_one⟩) = gammaCupFE N m) :
    f ∈ GammaOne N [((pathF m).cons (Gen.E m), 0)] (1 - (m + 2)) := by
  refine (mem_gammaOne_singleton N 0 (1 - (m + 2)) ((pathF m).cons (Gen.E m)) f).2 ?_
  rw [(wordGammaShift_cup N m).2,
    show (1 - (m + 2) - (0 + (1 - (N : ℤ)))) = N - (m + 2) by omega]
  have h := gammaCupFE_mem_gradedPiece N m h₂ h₃
  rw [← hf] at h
  exact h

/-- The structure map at position `p` sends `c_d(U)` to `c_d(U_p)` (6.19)-(6.20).
Catalogue: qt-con-flag-variety-categorification-of-the-idempotented-quantum-sl. -/
theorem positionHom_chernU {N : ℕ} {ns : List ℤ} (p : Fin ns.length) {n : ℤ}
    (hp : ns.get p = n) (d : ℤ) :
    positionHom (N := N) p hp (chernU ⟨0, Nat.zero_lt_one⟩ d) = chernU p d := by
  unfold chernU
  split_ifs
  · exact map_zero _
  · simp only [positionHom, Ideal.Quotient.lift_mk, RingHom.comp_apply, AlgHom.toRingHom_eq_coe,
      RingHom.coe_coe]
    congr 1
    rcases d.toNat with _ | j
    · simp only [flagChernU, map_one]
    · simp only [flagChernU]
      split_ifs <;> simp only [aeval_X, flagVarAt, map_zero]

/-- The structure map at position `p` sends `c_d(ℂ^N/U)` to `c_d(ℂ^N/U_p)` (6.19)-(6.20).
Catalogue: qt-con-flag-variety-categorification-of-the-idempotented-quantum-sl. -/
theorem positionHom_chernQ {N : ℕ} {ns : List ℤ} (p : Fin ns.length) {n : ℤ}
    (hp : ns.get p = n) (d : ℤ) :
    positionHom (N := N) p hp (chernQ ⟨0, Nat.zero_lt_one⟩ d) = chernQ p d := by
  unfold chernQ
  split_ifs
  · exact map_zero _
  · simp only [positionHom, Ideal.Quotient.lift_mk, RingHom.comp_apply, AlgHom.toRingHom_eq_coe,
      RingHom.coe_coe]
    congr 1
    rcases d.toNat with _ | j
    · simp only [flagChernQ, map_one]
    · simp only [flagChernQ]
      split_ifs <;> simp only [aeval_X, flagVarAt, map_zero]

/-- The structure map at position `p` sends the (zero) `ξ` of the one-region ring to `0`.
Catalogue: qt-con-flag-variety-categorification-of-the-idempotented-quantum-sl. -/
theorem positionHom_xi {N : ℕ} {ns : List ℤ} (p : Fin ns.length) {n : ℤ} (hp : ns.get p = n) :
    positionHom (N := N) p hp (xi ⟨0, Nat.zero_lt_one⟩) = 0 := by
  simp only [positionHom, xi, Ideal.Quotient.lift_mk, RingHom.comp_apply, AlgHom.toRingHom_eq_coe,
    RingHom.coe_coe, aeval_X, flagVarAt, map_zero]

/-- For admissible labels every relation has constant term `0`. -/
theorem span_flagRelations_le_ker_constantCoeff {N : ℕ} {ns : List ℤ} (hw : FlagWeights N ns) :
    Ideal.span (flagRelations N ns) ≤ RingHom.ker (constantCoeff :
      MvPolynomial (FlagVar N ns.length) ℚ →+* ℚ) := by
  rw [Ideal.span_le]
  intro r hr
  rw [SetLike.mem_coe, RingHom.mem_ker]
  rcases hr with ⟨i, d, rfl⟩ | ⟨i, i', d, -, rfl⟩ | ⟨i, j, -, rfl⟩ | ⟨i, j, -, rfl⟩ |
    ⟨i, -, rfl⟩ | ⟨hw', -⟩
  · rw [map_sum]
    refine Finset.sum_eq_zero fun j hj => ?_
    rw [map_mul, constantCoeff_flagChernU, constantCoeff_flagChernQ]
    split_ifs <;> first | omega | simp
  · split_ifs <;> simp [constantCoeff_flagChernU]
  · simp
  · simp
  · simp
  · exact absurd hw hw'

/-- The flag ring of admissible labels is not the zero ring. -/
theorem flagRing_nontrivial_of_weights {N : ℕ} {ns : List ℤ} (hw : FlagWeights N ns) :
    Nontrivial (FlagRing N ns) := by
  rw [Ideal.Quotient.nontrivial_iff]
  intro htop
  have h1 := span_flagRelations_le_ker_constantCoeff hw
    (htop ▸ Submodule.mem_top : (1 : MvPolynomial (FlagVar N ns.length) ℚ) ∈ _)
  simp at h1

/-- Exclusion for the grading: `1 ∉ (H*(Gr(1, 2)))_2`.
Catalogue: qt-con-flag-variety-categorification-of-the-idempotented-quantum-sl. -/
theorem one_not_mem_gradedPiece_two : (1 : FlagRing 2 [0]) ∉ gradedPiece 2 := by
  rintro ⟨p, hp, h⟩
  rw [SetLike.mem_coe, mem_weightedHomogeneousSubmodule] at hp
  have h0 : coeff 0 p = 0 := by
    by_contra hc
    have := hp hc
    simp at this
  have hmem : p - 1 ∈ Ideal.span (flagRelations 2 [0]) :=
    Ideal.Quotient.eq.1 (by rw [map_one]; exact h)
  have := span_flagRelations_le_ker_constantCoeff (by unfold FlagWeights; decide) hmem
  have hc : constantCoeff p = 0 := h0
  rw [RingHom.mem_ker, map_sub, map_one, hc] at this
  norm_num at this

/-- Exclusion: the zero map is not `Γ_N(U_n)` (`N = 2`, `n = -2`; `Γ(U)(ξ_left) = 1`).
Catalogue: qt-def-demazure-divided-difference-operator-represented-on-flag-var. -/
theorem not_isGammaCross_zero : ¬ IsGammaCross 2 (-2) 0 := by
  have := flagRing_nontrivial_of_weights (N := 2) (ns := [-2, -2 + 2, -2 + 4])
    (by unfold FlagWeights; decide)
  rintro ⟨-, -, h⟩
  have h10 := h 1 0
  rw [LinearMap.zero_apply, show gammaCross 2 (-2) 1 0 = 1 by simp [gammaCross, divDiff]] at h10
  exact zero_ne_one h10

/-- Exclusion: the zero map is not `Γ_N(Û_n)` (`N = 2`, `n = -2`; `Γ(Û)(ξ_left) = -1`).
Catalogue: qt-def-demazure-divided-difference-operator-represented-on-flag-var. -/
theorem not_isGammaCrossF_zero : ¬ IsGammaCrossF 2 (-2) 0 := by
  have := flagRing_nontrivial_of_weights (N := 2) (ns := [-2 + 4, -2 + 2, -2])
    (by unfold FlagWeights; decide)
  rintro ⟨-, -, h⟩
  have h10 := h 1 0
  rw [LinearMap.zero_apply, gammaCrossF_one_zero] at h10
  exact one_ne_zero (neg_eq_zero.1 h10.symm)

/-- Exclusion: the zero map is not the cap (7.8) (`N = 2`, `n = -2`; `ξ₁ ↦ 1`).
Catalogue: qt-def-n-on-the-biadjointness-cup-cap-2-morphisms-of-u. -/
theorem not_isGammaCapEF_zero : ¬ IsGammaCapEF 2 (-2) 0 := by
  have := flagRing_nontrivial_of_weights (N := 2) (ns := [-2]) (by unfold FlagWeights; decide)
  rintro ⟨-, -, h⟩
  have := h 1 0
  rw [LinearMap.zero_apply, gammaCapEF_top] at this
  exact zero_ne_one this

/-- Exclusion: the zero map is not the cap (7.9) (`N = 2`, `m = -2`; `1 ↦ 1`).
Catalogue: qt-def-n-on-the-biadjointness-cup-cap-2-morphisms-of-u. -/
theorem not_isGammaCapFE_zero : ¬ IsGammaCapFE 2 (-2) 0 := by
  have := flagRing_nontrivial_of_weights (N := 2) (ns := [-2 + 2])
    (by unfold FlagWeights; decide)
  rintro ⟨-, -, h⟩
  have := h 0 0
  norm_num [gammaCapFE, weightIndex, chernQ, flagChernQ] at this

/-- `c_{d+1}(U_i)` is `0` in the flag ring once every generator `c_j(U_i)` is. -/
theorem mk_flagChernU_succ_eq_zero {N : ℕ} {ns : List ℤ} (i : Fin ns.length)
    (hu : ∀ j : Fin N, Ideal.Quotient.mk (Ideal.span (flagRelations N ns)) (X (.u i j)) = 0)
    (d : ℕ) : Ideal.Quotient.mk (Ideal.span (flagRelations N ns)) (flagChernU N i (d + 1)) = 0 := by
  simp only [flagChernU]
  split_ifs with h
  · exact hu _
  · exact map_zero _

/-- `c_{d+1}(ℂ^N/U_i)` is `0` in the flag ring once every generator `c_j(ℂ^N/U_i)` is. -/
theorem mk_flagChernQ_succ_eq_zero {N : ℕ} {ns : List ℤ} (i : Fin ns.length)
    (hq : ∀ j : Fin N, Ideal.Quotient.mk (Ideal.span (flagRelations N ns)) (X (.q i j)) = 0)
    (d : ℕ) : Ideal.Quotient.mk (Ideal.span (flagRelations N ns)) (flagChernQ N i (d + 1)) = 0 := by
  simp only [flagChernQ]
  split_ifs with h
  · exact hq _
  · exact map_zero _

/-- At an extreme weight `n = ±N` (`k = 0` or `k = N`) every generator of `H_k` is `0`. -/
theorem mk_X_single_eq_zero {N : ℕ} {n : ℤ} (hn : n + N ≤ 0 ∨ (N : ℤ) - n ≤ 0)
    (v : FlagVar N [n].length) :
    Ideal.Quotient.mk (Ideal.span (flagRelations N [n])) (X v) = 0 := by
  have h0 (i : Fin [n].length) : i = ⟨0, Nat.zero_lt_one⟩ :=
    Fin.ext (Nat.lt_one_iff.1 i.2)
  have hrel (i : Fin [n].length) (d : ℕ) := flagRelations_mk_eq_zero (N := N) (ns := [n])
    (Or.inl ⟨i, d, rfl⟩)
  rcases hn with hn | hn
  · have hu (i : Fin [n].length) (j : Fin N) :
        Ideal.Quotient.mk (Ideal.span (flagRelations N [n])) (X (.u i j)) = 0 :=
      flagRelations_mk_eq_zero (Or.inr (Or.inr (Or.inl ⟨i, j, by
        rw [h0 i]; show n + N ≤ _; omega, rfl⟩)))
    rcases v with ⟨i, j⟩ | ⟨i, j⟩ | i
    · exact hu i j
    · have h := hrel i j
      rw [map_sum, Finset.sum_range_succ', Finset.sum_eq_zero fun l _ => by
        rw [map_mul, mk_flagChernU_succ_eq_zero i (hu i), zero_mul]] at h
      simpa [flagChernU, flagChernQ, j.2] using h
    · exact flagRelations_mk_eq_zero (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
        ⟨i, by rw [h0 i]; rfl, rfl⟩)))))
  · have hq (i : Fin [n].length) (j : Fin N) :
        Ideal.Quotient.mk (Ideal.span (flagRelations N [n])) (X (.q i j)) = 0 :=
      flagRelations_mk_eq_zero (Or.inr (Or.inr (Or.inr (Or.inl ⟨i, j, by
        rw [h0 i]; show _ - n ≤ _; omega, rfl⟩))))
    rcases v with ⟨i, j⟩ | ⟨i, j⟩ | i
    · have h := hrel i j
      rw [map_sum, Finset.sum_range_succ, Finset.sum_eq_zero fun l hl => by
        rw [Finset.mem_range] at hl
        rw [map_mul, show j.val + 1 - l = (j.val - l) + 1 by omega,
          mk_flagChernQ_succ_eq_zero i (hq i), mul_zero]] at h
      simpa [flagChernU, flagChernQ, j.2] using h
    · exact hq i j
    · exact flagRelations_mk_eq_zero (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
        ⟨i, by rw [h0 i]; rfl, rfl⟩)))))

/-- At an extreme weight `n = ±N`, `H_k = ℚ`: every element is a rational constant. -/
theorem exists_eq_algebraMap_single {N : ℕ} {n : ℤ} (hn : n + N ≤ 0 ∨ (N : ℤ) - n ≤ 0)
    (a : FlagRing N [n]) : ∃ c : ℚ, a = algebraMap ℚ _ c := by
  obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective a
  induction p using MvPolynomial.induction_on with
  | C c => exact ⟨c, rfl⟩
  | add p q hp hq =>
    obtain ⟨c, hc⟩ := hp
    obtain ⟨c', hc'⟩ := hq
    exact ⟨c + c', by rw [map_add, hc, hc', map_add]⟩
  | mul_X p v _ =>
    exact ⟨0, by rw [map_mul, mk_X_single_eq_zero hn, mul_zero, map_zero]⟩

/-- A `ℚ`-linear map is linear over any ring map out of a ring of rational constants. -/
theorem map_mul_of_exists_eq_algebraMap {R A B : Type*} [CommRing R] [Algebra ℚ R] [CommRing A]
    [Algebra ℚ A] [CommRing B] [Algebra ℚ B] (hR : ∀ a : R, ∃ c : ℚ, a = algebraMap ℚ R c)
    (f : A →ₗ[ℚ] B) (h : R →+* A) (h' : R →+* B) (a : R) (x : A) :
    f (h a * x) = h' a * f x := by
  obtain ⟨c, rfl⟩ := hR a
  have e := RingHom.congr_fun (RingHom.ext_rat (h.comp (algebraMap ℚ R)) (algebraMap ℚ A)) c
  have e' := RingHom.congr_fun (RingHom.ext_rat (h'.comp (algebraMap ℚ R)) (algebraMap ℚ B)) c
  rw [RingHom.comp_apply] at e e'
  rw [e, e', ← Algebra.smul_def, ← Algebra.smul_def, map_smul]

/-- For admissible labels, the constant coefficient `FlagRing N ns → ℚ` (restriction to a
point). -/
noncomputable def flagConstCoeff {N : ℕ} {ns : List ℤ} (hw : FlagWeights N ns) :
    FlagRing N ns →+* ℚ :=
  Ideal.Quotient.lift _ constantCoeff fun _ ha => span_flagRelations_le_ker_constantCoeff hw ha

/-- `flagConstCoeff` on a representative. -/
theorem flagConstCoeff_mk {N : ℕ} {ns : List ℤ} (hw : FlagWeights N ns)
    (p : MvPolynomial (FlagVar N ns.length) ℚ) :
    flagConstCoeff hw (Ideal.Quotient.mk _ p) = constantCoeff p := rfl

/-- The constant coefficient as a `ℚ`-linear map into a ring `H_k`. -/
noncomputable def constCoeffMap {N : ℕ} {ns : List ℤ} (hw : FlagWeights N ns) (n : ℤ) :
    FlagRing N ns →ₗ[ℚ] FlagRing N [n] :=
  ((algebraMap ℚ (FlagRing N [n])).comp (flagConstCoeff hw)).toRatAlgHom.toLinearMap

/-- The constant coefficient of `ξ_i^{m₁} ξ_j^{m₂}`. -/
theorem constCoeffMap_xi_pow_mul {N : ℕ} {ns : List ℤ} (hw : FlagWeights N ns) (n : ℤ)
    (i j : Fin ns.length) (m₁ m₂ : ℕ) :
    constCoeffMap hw n (xi i ^ m₁ * xi j ^ m₂) = if m₁ + m₂ = 0 then 1 else 0 := by
  simp only [constCoeffMap, AlgHom.toLinearMap_apply, RingHom.toRatAlgHom_apply,
    RingHom.comp_apply, map_mul, map_pow, xi, flagConstCoeff_mk, constantCoeff_X]
  rcases m₁ with _ | m₁ <;> rcases m₂ with _ | m₂ <;> simp

/-- Non-vacuity (7.8): at `N = 1`, `n = -1` the constant coefficient `H_{0,1,0} → H_0 = ℚ`
satisfies `IsGammaCapEF`.
Catalogue: qt-def-n-on-the-biadjointness-cup-cap-2-morphisms-of-u. -/
theorem isGammaCapEF_witness :
    IsGammaCapEF 1 (-1) (constCoeffMap (by unfold FlagWeights; decide) (-1)) := by
  have hR := exists_eq_algebraMap_single (N := 1) (n := -1) (Or.inl (by norm_num))
  refine ⟨fun a x => map_mul_of_exists_eq_algebraMap hR _ _ (RingHom.id _) a x,
    fun a x => map_mul_of_exists_eq_algebraMap hR _ _ (RingHom.id _) a x, fun m₁ m₂ => ?_⟩
  rw [constCoeffMap_xi_pow_mul]
  have hw : weightIndex 1 (-1) = 0 := by decide
  simp only [gammaCapEF, hw]
  split_ifs with h
  · obtain ⟨rfl, rfl⟩ : m₁ = 0 ∧ m₂ = 0 := by omega
    norm_num [chernU, flagChernU]
  · rw [chernU, if_neg (by omega)]
    obtain ⟨d, hd⟩ : ∃ d : ℕ, ((m₁ : ℤ) + m₂ + 0 - (1 : ℕ) + 1).toNat = d + 1 :=
      ⟨m₁ + m₂ - 1, by omega⟩
    rw [hd, mk_flagChernU_succ_eq_zero _ (fun j => mk_X_single_eq_zero (Or.inl (by norm_num)) _),
      mul_zero]

/-- Non-vacuity (7.9): at `N = 1`, `m = -1` the constant coefficient `H_{1,0,1} → H_1 = ℚ`
satisfies `IsGammaCapFE`.
Catalogue: qt-def-n-on-the-biadjointness-cup-cap-2-morphisms-of-u. -/
theorem isGammaCapFE_witness :
    IsGammaCapFE 1 (-1) (constCoeffMap (by unfold FlagWeights; decide) (-1 + 2)) := by
  have hR := exists_eq_algebraMap_single (N := 1) (n := -1 + 2) (Or.inr (by norm_num))
  refine ⟨fun a x => map_mul_of_exists_eq_algebraMap hR _ _ (RingHom.id _) a x,
    fun a x => map_mul_of_exists_eq_algebraMap hR _ _ (RingHom.id _) a x, fun m₁ m₂ => ?_⟩
  rw [constCoeffMap_xi_pow_mul]
  have hw : weightIndex 1 (-1 + 2) = 1 := by decide
  simp only [gammaCapFE, hw]
  split_ifs with h
  · obtain ⟨rfl, rfl⟩ : m₁ = 0 ∧ m₂ = 0 := by omega
    norm_num [chernQ, flagChernQ]
  · rw [chernQ, if_neg (by omega)]
    obtain ⟨d, hd⟩ : ∃ d : ℕ, ((m₁ : ℤ) + m₂ + 1 - 1).toNat = d + 1 :=
      ⟨m₁ + m₂ - 1, by omega⟩
    rw [hd, mk_flagChernQ_succ_eq_zero _ (fun j => mk_X_single_eq_zero (Or.inr (by norm_num)) _),
      mul_zero]

/-- For `x² = 0`, `(-x)^{m₁} x^{m₂}` is `1`, `±x` or `0` by total degree. -/
theorem neg_pow_mul_pow_of_sq_eq_zero {A : Type*} [CommRing A] {x : A} (hx : x ^ 2 = 0)
    (m₁ m₂ : ℕ) :
    (-x) ^ m₁ * x ^ m₂ = if m₁ + m₂ = 0 then 1 else if m₁ + m₂ = 1 then (-1) ^ m₁ * x else 0 := by
  have h2 : ∀ e, (-x) ^ (e + 1 + 1) = 0 := fun e =>
    pow_eq_zero_of_le (m := 2) (by omega) (by rw [neg_sq]; exact hx)
  have h2' : ∀ e, x ^ (e + 1 + 1) = 0 := fun e => pow_eq_zero_of_le (m := 2) (by omega) hx
  rcases m₁ with _ | _ | m₁ <;> rcases m₂ with _ | _ | m₂ <;>
    (try simp only [h2, h2', zero_mul, mul_zero]) <;> split_ifs <;>
    first | omega | contradiction | linear_combination -hx | simp

/-- For `x² = 0`, the divided difference `∂((-x)^{m₁} x^{m₂})` is `(-1)^{m₂}` in total
degree `1` and `0` otherwise. -/
theorem divDiff_neg_of_sq_eq_zero {A : Type*} [CommRing A] {x : A} (hx : x ^ 2 = 0)
    (m₁ m₂ : ℕ) : divDiff (-x) x m₁ m₂ = if m₁ + m₂ = 1 then (-1) ^ m₂ else 0 := by
  by_cases hm : m₁ + m₂ ≤ 2
  · rcases m₁ with _ | _ | _ | m₁ <;> rcases m₂ with _ | _ | _ | m₂ <;> (try omega) <;>
      simp [divDiff, Finset.sum_range_succ]
  · rw [if_neg (by omega)]
    have key (a b c : ℕ) (h : 2 ≤ a + b + c) : (-x) ^ a * (x ^ b * (-x) ^ c) = 0 := by
      have : x ^ a * (x ^ b * x ^ c) = 0 := by
        rw [← pow_add, ← pow_add]; exact pow_eq_zero_of_le (by omega) hx
      rw [neg_pow, neg_pow]
      linear_combination ((-1) ^ a * (-1) ^ c) * this
    unfold divDiff
    rw [Finset.mul_sum, Finset.mul_sum, Finset.sum_eq_zero fun j hj => key _ _ _ (by
      rw [Finset.mem_range] at hj; omega), Finset.sum_eq_zero fun j hj => key _ _ _ (by
      rw [Finset.mem_range] at hj; omega), sub_zero]

/-- The point of `H*(ℙ¹) = ℚ[ε]/ε²` evaluating a three-region ring at `N = 2`:
`c₁(U₁) ↦ ε`, `c₁(ℂ²/U₁) ↦ -ε`, `ξ₀ ↦ s`, `ξ₁ ↦ -s`, all other generators `↦ 0`. -/
def pOneDualEval (ns : List ℤ) (s : DualNumber ℚ) : FlagVar 2 ns.length → DualNumber ℚ
  | .u i j => if i.val = 1 ∧ j.val = 0 then DualNumber.eps else 0
  | .q i j => if i.val = 1 ∧ j.val = 0 then -DualNumber.eps else 0
  | .xi i => if i.val = 0 then s else if i.val = 1 then -s else 0

/-- `pOneDualEval` on `c_j(U_i)`. -/
theorem aeval_pOneDualEval_flagChernU (ns : List ℤ) (s : DualNumber ℚ) (i : Fin ns.length) (j : ℕ) :
    aeval (pOneDualEval ns s) (flagChernU 2 i j) =
      if j = 0 then 1 else if i.val = 1 ∧ j = 1 then DualNumber.eps else 0 := by
  rcases j with _ | _ | _ | j <;> simp [flagChernU, pOneDualEval]

/-- `pOneDualEval` on `c_j(ℂ²/U_i)`. -/
theorem aeval_pOneDualEval_flagChernQ (ns : List ℤ) (s : DualNumber ℚ) (i : Fin ns.length) (j : ℕ) :
    aeval (pOneDualEval ns s) (flagChernQ 2 i j) =
      if j = 0 then 1 else if i.val = 1 ∧ j = 1 then -DualNumber.eps else 0 := by
  rcases j with _ | _ | _ | j <;> simp [flagChernQ, pOneDualEval]

/-- `pOneDualEval` kills the relations of `H_{0,1,2}` (with `s = ε`) and of `H_{2,1,0}`
(with `s = -ε`). -/
theorem span_le_ker_pOneDualEval {ns : List ℤ} {s : DualNumber ℚ}
    (h : ns = [-2, -2 + 2, -2 + 4] ∧ s = DualNumber.eps ∨
      ns = [-2 + 4, -2 + 2, -2] ∧ s = -DualNumber.eps) :
    Ideal.span (flagRelations 2 ns) ≤
      RingHom.ker (aeval (R := ℚ) (pOneDualEval ns s)).toRingHom := by
  rw [Ideal.span_le]
  intro r hr
  rw [SetLike.mem_coe, RingHom.mem_ker]
  rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
  rcases hr with ⟨i, d, rfl⟩ | ⟨i, i', d, h, rfl⟩ | ⟨i, j, hj, rfl⟩ | ⟨i, j, hj, rfl⟩ |
    ⟨i, hi, rfl⟩ | ⟨hw, -⟩
  all_goals first
    | exact absurd (by unfold FlagWeights; decide) hw
    | (simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, map_sum, map_mul,
          aeval_pOneDualEval_flagChernU, aeval_pOneDualEval_flagChernQ]
       rcases d with _ | _ | d
       · simp only [Finset.sum_range_succ, Finset.sum_range_zero]
         split_ifs <;> simp_all
       · simp [Finset.sum_range_succ, DualNumber.eps_mul_eps]
       · refine Finset.sum_eq_zero fun j hj => ?_
         rw [Finset.mem_range] at hj
         split_ifs <;> first | omega | simp)
    | (fin_cases i <;> fin_cases i' <;> simp at h <;>
       rcases d with _ | _ | _ | d <;> simp [flagChernU, pOneDualEval, DualNumber.eps_mul_eps])
    | (fin_cases i <;> fin_cases j <;> simp [pOneDualEval] at hj ⊢)
    | (fin_cases i <;> simp [pOneDualEval] at hi ⊢)

/-- `ξ₁ = -ξ₀` and `ξ₀² = 0` in `H_{0,1,2} = FlagRing 2 [-2, 0, 2]` (`= H*(ℙ¹)`). -/
theorem xi_rel_cross : (xi ⟨1, by simp⟩ + xi ⟨0, by simp⟩ : FlagRing 2 [-2, -2 + 2, -2 + 4]) = 0 ∧
    (xi ⟨0, by simp⟩ : FlagRing 2 [-2, -2 + 2, -2 + 4]) ^ 2 = 0 := by
  have hA := flagRelations_mk_eq_zero (N := 2) (ns := [-2, -2 + 2, -2 + 4])
    (Or.inr (Or.inl ⟨⟨0, by simp⟩, ⟨1, by simp⟩, 0, rfl, rfl⟩))
  have hB := flagRelations_mk_eq_zero (N := 2) (ns := [-2, -2 + 2, -2 + 4])
    (Or.inr (Or.inl ⟨⟨1, by simp⟩, ⟨2, by simp⟩, 0, rfl, rfl⟩))
  have hC := flagRelations_mk_eq_zero (N := 2) (ns := [-2, -2 + 2, -2 + 4])
    (Or.inr (Or.inl ⟨⟨1, by simp⟩, ⟨2, by simp⟩, 1, rfl, rfl⟩))
  have h00 := flagRelations_mk_eq_zero (N := 2) (ns := [-2, -2 + 2, -2 + 4])
    (Or.inr (Or.inr (Or.inl ⟨⟨0, by simp⟩, ⟨0, by simp⟩, by decide, rfl⟩)))
  have h11 := flagRelations_mk_eq_zero (N := 2) (ns := [-2, -2 + 2, -2 + 4])
    (Or.inr (Or.inr (Or.inl ⟨⟨1, by simp⟩, ⟨1, by simp⟩, by decide, rfl⟩)))
  have hq0 := flagRelations_mk_eq_zero (N := 2) (ns := [-2, -2 + 2, -2 + 4])
    (Or.inr (Or.inr (Or.inr (Or.inl ⟨⟨2, by simp⟩, ⟨0, by simp⟩, by decide, rfl⟩))))
  have hq1 := flagRelations_mk_eq_zero (N := 2) (ns := [-2, -2 + 2, -2 + 4])
    (Or.inr (Or.inr (Or.inr (Or.inl ⟨⟨2, by simp⟩, ⟨1, by simp⟩, by decide, rfl⟩))))
  have hs0 := flagRelations_mk_eq_zero (N := 2) (ns := [-2, -2 + 2, -2 + 4])
    (Or.inl ⟨⟨2, by simp⟩, 0, rfl⟩)
  have hs1 := flagRelations_mk_eq_zero (N := 2) (ns := [-2, -2 + 2, -2 + 4])
    (Or.inl ⟨⟨2, by simp⟩, 1, rfl⟩)
  rw [if_pos (by decide)] at hA hB hC
  simp only [flagChernU, flagChernQ, Finset.sum_range_succ, Finset.sum_range_zero, map_sub,
    map_add, map_mul, Nat.ofNat_pos, Nat.one_lt_ofNat, ↓reduceDIte, Nat.reduceSub,
    Nat.reduceAdd, zero_add, one_mul, mul_one] at hA hB hC hs0 hs1
  have hsum : xi (N := 2) (ns := [-2, -2 + 2, -2 + 4]) ⟨1, by simp⟩ + xi ⟨0, by simp⟩ = 0 := by
    simp only [xi]
    linear_combination -hB - hA + hs0 - hq0 - h00
  refine ⟨hsum, ?_⟩
  simp only [xi] at hsum ⊢
  linear_combination hC
    - (hs1 - hq1 - (Ideal.Quotient.mk _ (X (.u ⟨2, by simp⟩ ⟨0, by simp⟩))) * hq0)
    + h11 + (Ideal.Quotient.mk _ (X (.u ⟨1, by simp⟩ ⟨0, by simp⟩))) * hsum
    - (Ideal.Quotient.mk _ (X (.xi ⟨0, by simp⟩))) * (hA + h00)

/-- `ξ₁ = -ξ₀` and `ξ₀² = 0` in `H_{2,1,0} = FlagRing 2 [2, 0, -2]` (`= H*(ℙ¹)`). -/
theorem xi_rel_crossF : (xi ⟨1, by simp⟩ + xi ⟨0, by simp⟩ : FlagRing 2 [-2 + 4, -2 + 2, -2]) = 0 ∧
    (xi ⟨0, by simp⟩ : FlagRing 2 [-2 + 4, -2 + 2, -2]) ^ 2 = 0 := by
  have hA := flagRelations_mk_eq_zero (N := 2) (ns := [-2 + 4, -2 + 2, -2])
    (Or.inr (Or.inl ⟨⟨0, by simp⟩, ⟨1, by simp⟩, 0, rfl, rfl⟩))
  have hA1 := flagRelations_mk_eq_zero (N := 2) (ns := [-2 + 4, -2 + 2, -2])
    (Or.inr (Or.inl ⟨⟨0, by simp⟩, ⟨1, by simp⟩, 1, rfl, rfl⟩))
  have hB := flagRelations_mk_eq_zero (N := 2) (ns := [-2 + 4, -2 + 2, -2])
    (Or.inr (Or.inl ⟨⟨1, by simp⟩, ⟨2, by simp⟩, 0, rfl, rfl⟩))
  have h11 := flagRelations_mk_eq_zero (N := 2) (ns := [-2 + 4, -2 + 2, -2])
    (Or.inr (Or.inr (Or.inl ⟨⟨1, by simp⟩, ⟨1, by simp⟩, by decide, rfl⟩)))
  have h20 := flagRelations_mk_eq_zero (N := 2) (ns := [-2 + 4, -2 + 2, -2])
    (Or.inr (Or.inr (Or.inl ⟨⟨2, by simp⟩, ⟨0, by simp⟩, by decide, rfl⟩)))
  have hq0 := flagRelations_mk_eq_zero (N := 2) (ns := [-2 + 4, -2 + 2, -2])
    (Or.inr (Or.inr (Or.inr (Or.inl ⟨⟨0, by simp⟩, ⟨0, by simp⟩, by decide, rfl⟩))))
  have hq1 := flagRelations_mk_eq_zero (N := 2) (ns := [-2 + 4, -2 + 2, -2])
    (Or.inr (Or.inr (Or.inr (Or.inl ⟨⟨0, by simp⟩, ⟨1, by simp⟩, by decide, rfl⟩))))
  have hs0 := flagRelations_mk_eq_zero (N := 2) (ns := [-2 + 4, -2 + 2, -2])
    (Or.inl ⟨⟨0, by simp⟩, 0, rfl⟩)
  have hs1 := flagRelations_mk_eq_zero (N := 2) (ns := [-2 + 4, -2 + 2, -2])
    (Or.inl ⟨⟨0, by simp⟩, 1, rfl⟩)
  rw [if_neg (by decide)] at hA hA1 hB
  simp only [flagChernU, flagChernQ, Finset.sum_range_succ, Finset.sum_range_zero, map_sub,
    map_add, map_mul, Nat.ofNat_pos, Nat.one_lt_ofNat, ↓reduceDIte, Nat.reduceSub,
    Nat.reduceAdd, zero_add, one_mul, mul_one] at hA hA1 hB hs0 hs1
  have hsum : xi (N := 2) (ns := [-2 + 4, -2 + 2, -2]) ⟨1, by simp⟩ + xi ⟨0, by simp⟩ = 0 := by
    simp only [xi]
    linear_combination -hA - hB + hs0 - hq0 - h20
  refine ⟨hsum, ?_⟩
  simp only [xi] at hsum ⊢
  linear_combination hA1
    - (hs1 - hq1 - (Ideal.Quotient.mk _ (X (.u ⟨0, by simp⟩ ⟨0, by simp⟩))) * hq0)
    + h11 + (Ideal.Quotient.mk _ (X (.xi ⟨0, by simp⟩))) * (hB + h20)
    + (Ideal.Quotient.mk _ (X (.xi ⟨0, by simp⟩))) * hsum

/-- The evaluation `H_{0,1,2} → ℚ[ε]` or `H_{2,1,0} → ℚ[ε]` of `pOneDualEval`. -/
noncomputable def pOneDualEvalHom {ns : List ℤ} {s : DualNumber ℚ}
    (h : ns = [-2, -2 + 2, -2 + 4] ∧ s = DualNumber.eps ∨
      ns = [-2 + 4, -2 + 2, -2] ∧ s = -DualNumber.eps) : FlagRing 2 ns →+* DualNumber ℚ :=
  Ideal.Quotient.lift _ (aeval (pOneDualEval ns s)).toRingHom fun _ ha =>
    span_le_ker_pOneDualEval h ha

/-- `pOneDualEvalHom` on `ξ_i`. -/
theorem pOneDualEvalHom_xi {ns : List ℤ} {s : DualNumber ℚ}
    (h : ns = [-2, -2 + 2, -2 + 4] ∧ s = DualNumber.eps ∨
      ns = [-2 + 4, -2 + 2, -2] ∧ s = -DualNumber.eps) (i : Fin ns.length) :
    pOneDualEvalHom h (xi i) = if i.val = 0 then s else if i.val = 1 then -s else 0 := by
  simp only [pOneDualEvalHom, xi, Ideal.Quotient.lift_mk, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
    aeval_X, pOneDualEval]

/-- `x ↦ -(ε-coefficient of φ x)`, a `ℚ`-linear map to the rational constants. -/
noncomputable def negEpsCoeff {R : Type*} [CommRing R] [Algebra ℚ R] (φ : R →+* DualNumber ℚ) :
    R →ₗ[ℚ] R where
  toFun x := algebraMap ℚ R (-(φ x).snd)
  map_add' x y := by
    rw [map_add, TrivSqZeroExt.snd_add, neg_add, map_add]
  map_smul' c x := by
    rw [show φ (c • x) = c • φ x from map_smul φ.toRatAlgHom c x, TrivSqZeroExt.snd_smul,
      smul_eq_mul, RingHom.id_apply, Algebra.smul_def, ← map_mul, mul_neg]

/-- Non-vacuity (7.24): at `N = 2`, `n = -2`, on `H_{0,1,2} = H*(ℙ¹) = ℚ[ε]/ε²` (`ξ₀ = ε`,
`ξ₁ = -ε`) the map `a + bε ↦ -b` satisfies `IsGammaCross`.
Catalogue: qt-def-demazure-divided-difference-operator-represented-on-flag-var. -/
theorem isGammaCross_witness :
    IsGammaCross 2 (-2) (negEpsCoeff (pOneDualEvalHom (Or.inl ⟨rfl, rfl⟩))) := by
  refine ⟨fun a x => map_mul_of_exists_eq_algebraMap
      (exists_eq_algebraMap_single (Or.inl (by norm_num))) _ _ _ a x,
    fun a x => map_mul_of_exists_eq_algebraMap
      (exists_eq_algebraMap_single (Or.inr (by norm_num))) _ _ _ a x, fun m₁ m₂ => ?_⟩
  obtain ⟨hsum, hsq⟩ := xi_rel_cross
  rw [gammaCross, eq_neg_of_add_eq_zero_left hsum, divDiff_neg_of_sq_eq_zero hsq]
  simp only [negEpsCoeff, LinearMap.coe_mk, AddHom.coe_mk]
  rw [map_mul, map_pow, map_pow, map_neg (pOneDualEvalHom _), pOneDualEvalHom_xi]
  simp only [↓reduceIte]
  rw [neg_pow_mul_pow_of_sq_eq_zero (by rw [sq]; exact DualNumber.eps_mul_eps)]
  split_ifs with h0 h1 h1' <;> first | omega | skip
  · simp
  · rcases m₁ with _ | _ | m₁ <;> rcases m₂ with _ | _ | m₂ <;> first | omega | simp
  · simp

/-- Non-vacuity (7.24): at `N = 2`, `n = -2`, on `H_{2,1,0} = H*(ℙ¹)` (`ξ₁ = ε`, `ξ₀ = -ε`) the map
`a + bε ↦ -b` satisfies `IsGammaCrossF`.
Catalogue: qt-def-demazure-divided-difference-operator-represented-on-flag-var. -/
theorem isGammaCrossF_witness :
    IsGammaCrossF 2 (-2) (negEpsCoeff (pOneDualEvalHom (Or.inr ⟨rfl, rfl⟩))) := by
  refine ⟨fun a x => map_mul_of_exists_eq_algebraMap
      (exists_eq_algebraMap_single (Or.inr (by norm_num))) _ _ _ a x,
    fun a x => map_mul_of_exists_eq_algebraMap
      (exists_eq_algebraMap_single (Or.inl (by norm_num))) _ _ _ a x, fun m₁ m₂ => ?_⟩
  obtain ⟨hsum, hsq⟩ := xi_rel_crossF
  rw [gammaCrossF, eq_neg_of_add_eq_zero_left hsum, divDiff_neg_of_sq_eq_zero hsq]
  simp only [negEpsCoeff, LinearMap.coe_mk, AddHom.coe_mk]
  rw [map_mul, map_pow, map_pow, map_neg (pOneDualEvalHom _), pOneDualEvalHom_xi]
  simp only [↓reduceIte]
  rw [neg_pow_mul_pow_of_sq_eq_zero (by rw [neg_sq, sq]; exact DualNumber.eps_mul_eps)]
  split_ifs with h0 h1 h1' <;> first | omega | skip
  · simp
  · rcases m₁ with _ | _ | m₁ <;> rcases m₂ with _ | _ | m₂ <;> first | omega | simp
  · simp

/-- `Γ(ẑ_n)` is a bimodule map over the end maps (6.19)-(6.20) of `H_{k+1,k}` and raises degree
by `2`.
Catalogue: qt-def-n-on-the-dot-generators-zn-n-as-multiplication-by. -/
theorem gammaDotF_bimodule_degree (N : ℕ) (n d : ℤ) :
    (∀ (a : FlagRing N [n + 2]) x,
      gammaDotF N n (headHom rfl a * x) = headHom rfl a * gammaDotF N n x) ∧
    (∀ (a : FlagRing N [n]) x,
      gammaDotF N n (lastHom rfl a * x) = lastHom rfl a * gammaDotF N n x) ∧
    ∀ x ∈ gradedPiece d, gammaDotF N n x ∈ gradedPiece (d + 2) := by
  refine ⟨fun a x => mul_left_comm _ _ _, fun a x => mul_left_comm _ _ _, fun x hx => ?_⟩
  obtain ⟨p, hp, rfl⟩ := hx
  refine ⟨X (.xi ⟨0, by simp⟩) * p, ?_, by simp [gammaDotF, xi]⟩
  rw [SetLike.mem_coe, mem_weightedHomogeneousSubmodule]
  convert (isWeightedHomogeneous_X ℚ (flagDegree N) (FlagVar.xi ⟨0, by simp⟩)).mul hp using 1
  simp only [flagDegree]
  ring

/-- `Γ_N(1_0) = H*(Gr(1, 2))` is not the zero ring (from `flagRing_nontrivial`), so that `0 ≠ 1`
there is available to `simp`.
Catalogue: qt-con-flag-variety-categorification-of-the-idempotented-quantum-sl. -/
instance instNontrivialFlagRingTwoZero : Nontrivial (FlagRing 2 [0]) := flagRing_nontrivial

/-- The degree-zero clockwise bubble is `1` on the non-zero ring `H*(Gr(1, 2))` (`N = 2`, weight
`0`, `α = 0`: the single term `y₀ y₀`). Catches a summation bound in (7.40) that drops the top term
`ℓ = min(α, N - k)`: the bubble would then be the empty sum `0`.
Catalogue: qt-def-image-of-fake-bubbles-under-n. -/
theorem gammaCwBubble_two_zero_zero : gammaCwBubble 2 0 0 = 1 := (gammaBubble_zero 2 0).1

end KhovanovLauda

attribute [local simp] KhovanovLauda.gammaCwBubble

namespace KhovanovLauda

open FlagRing

/-- In `FlagRing 2 [0] = H*(Gr(1, 2)) = H*(ℙ¹)` the class `x₁ = c₁(U)` squares to `0`,
as `x₁² = 0` in the ring `H_1` of Grassmannian cohomology (`Grassmannian.Cohomology 2 1`). It
uses the relation `c(U) c(ℂ²/U) = 1` in degrees `1` and `2` together with `c₂(U) = 0` and
`c₂(ℂ²/U) = 0`, so a presentation that drops the quotient classes no longer forces it.
Catalogue: qt-con-flag-variety-categorification-of-the-idempotented-quantum-sl. -/
theorem chernU_one_sq_eq_zero_two_zero :
    chernU (N := 2) (ns := [0]) ⟨0, Nat.zero_lt_one⟩ 1 ^ 2 = 0 := by
  have h0 := flagRelations_mk_eq_zero (N := 2) (ns := [0])
    (Or.inl ⟨⟨0, Nat.zero_lt_one⟩, 0, rfl⟩)
  have h1 := flagRelations_mk_eq_zero (N := 2) (ns := [0])
    (Or.inl ⟨⟨0, Nat.zero_lt_one⟩, 1, rfl⟩)
  have hu := flagRelations_mk_eq_zero (N := 2) (ns := [0])
    (Or.inr (Or.inr (Or.inl ⟨⟨0, Nat.zero_lt_one⟩, ⟨1, by omega⟩, by decide, rfl⟩)))
  have hq := flagRelations_mk_eq_zero (N := 2) (ns := [0])
    (Or.inr (Or.inr (Or.inr (Or.inl ⟨⟨0, Nat.zero_lt_one⟩, ⟨1, by omega⟩, by decide, rfl⟩))))
  simp only [flagChernU, flagChernQ, Finset.sum_range_succ, Finset.sum_range_zero, map_add,
    map_mul, Nat.ofNat_pos, Nat.one_lt_ofNat, ↓reduceDIte, Nat.reduceSub, Nat.reduceAdd,
    zero_add, one_mul, mul_one] at h0 h1
  simp only [chernU, Int.reduceLT, ↓reduceIte, Int.toNat_one, flagChernU, Nat.ofNat_pos,
    ↓reduceDIte]
  linear_combination
    Ideal.Quotient.mk (Ideal.span (flagRelations 2 [0]))
      (X (.u ⟨0, Nat.zero_lt_one⟩ ⟨0, by omega⟩)) * h0 - h1 + hu + hq

end KhovanovLauda
