/-
Tests for the quantized enveloping algebra `U_q(𝔰𝔩ₙ)` over the field `ℚ(q)`.
-/
import Canon.QuantumGroup.UqSln
import Canon.QuantumGroup.GenericSlTwo
import Canon.Lemmas.QuantumGroup.UqSln

/-!
# Tests for `QuantumGroup.UqslnGeneric`

* The defining relations (1)–(5) of Khovanov and Lauda hold between the generators `E_i`, `F_i`,
  `K_i`, `K_i⁻¹`, with `i · i = 2`, `i · j = -1` for neighbours and `i · j = 0` otherwise; the
  Serre relation is written out for `𝔰𝔩₃` and the commutation of distant nodes for `𝔰𝔩₄`.
* The algebra is presented by these generators and relations: elements of any `ℚ(q)`-algebra
  that satisfy (1)–(5) are the images of the generators under exactly one algebra map, and the
  generators generate.
* Nothing collapses: the `E_i` and `F_i` are not zero, `E_i` and `F_i` do not commute, `K_i` has
  infinite order, the exponent of `q` in relation (2) is forced, and the `E` of neighbours do not
  commute; the vector representation on `ℚ(q)ⁿ` by matrix units exists.
* For `n = 2` the algebra is the generic quantum group of `𝔰𝔩₂`; for `n ≤ 1`, outside the
  source, it is the ground field.
-/

namespace QuantumGroup

namespace UqslnGeneric

variable {n : ℕ}

/-! ### The defining relations -/

/-- Relation (1): `K_i K_i⁻¹ = K_i⁻¹ K_i = 1`. -/
theorem K_mul_Kinv (i : Fin (n - 1)) :
    (K i : UqslnGeneric n) * Kinv i = 1 ∧ (Kinv i : UqslnGeneric n) * K i = 1 :=
  UqTypeA.K_mul_K_neg i

/-- Relation (1): the `K_i` commute. -/
theorem K_mul_K_comm (i j : Fin (n - 1)) : (K i : UqslnGeneric n) * K j = K j * K i :=
  Uq.K_comm _ _

/-- Relation (2): `K_i E_j K_i⁻¹ = q ^ (i · j) E_j`, where `i · i = 2`, `i · j = -1` for
neighbours and `i · j = 0` otherwise. -/
theorem K_mul_E_mul_Kinv (i j : Fin (n - 1)) :
    (K i : UqslnGeneric n) * E j * Kinv i =
      (RatFunc.X : RatFunc ℚ) ^
        (if i = j then 2 else if (i : ℕ) + 1 = j ∨ (j : ℕ) + 1 = i then -1 else 0 : ℤ) • E j :=
  UqTypeA.K_mul_E_mul_K_neg i j

/-- Relation (2): `K_i F_j K_i⁻¹ = q ^ (-(i · j)) F_j`. -/
theorem K_mul_F_mul_Kinv (i j : Fin (n - 1)) :
    (K i : UqslnGeneric n) * F j * Kinv i =
      (RatFunc.X : RatFunc ℚ) ^
        (-(if i = j then 2 else if (i : ℕ) + 1 = j ∨ (j : ℕ) + 1 = i then -1 else 0 : ℤ)) •
          F j :=
  UqTypeA.K_mul_F_mul_K_neg i j

/-- Relation (3): `E_i F_j - F_j E_i = δ_ij (K_i - K_i⁻¹) / (q - q⁻¹)`. -/
theorem E_mul_F_sub (i j : Fin (n - 1)) :
    (E i : UqslnGeneric n) * F j - F j * E i =
      if i = j then ((RatFunc.X : RatFunc ℚ) - RatFunc.X⁻¹)⁻¹ • (K i - Kinv i) else 0 :=
  UqTypeA.E_mul_F_sub i j

/-- Relation (4): `E_i² E_j - (q + q⁻¹) E_i E_j E_i + E_j E_i² = 0` for neighbours. -/
theorem serre_E {i j : Fin (n - 1)} (h : (i : ℕ) + 1 = j ∨ (j : ℕ) + 1 = i) :
    (E i : UqslnGeneric n) ^ 2 * E j - ((RatFunc.X : RatFunc ℚ) + RatFunc.X⁻¹) • (E i * E j * E i) +
      E j * E i ^ 2 = 0 :=
  UqTypeA.serre_E h

/-- Relation (4): `F_i² F_j - (q + q⁻¹) F_i F_j F_i + F_j F_i² = 0` for neighbours. -/
theorem serre_F {i j : Fin (n - 1)} (h : (i : ℕ) + 1 = j ∨ (j : ℕ) + 1 = i) :
    (F i : UqslnGeneric n) ^ 2 * F j - ((RatFunc.X : RatFunc ℚ) + RatFunc.X⁻¹) • (F i * F j * F i) +
      F j * F i ^ 2 = 0 :=
  UqTypeA.serre_F h

/-- Relation (5): `E_i E_j = E_j E_i` for different nodes that are not neighbours. -/
theorem E_mul_E_comm {i j : Fin (n - 1)} (hij : i ≠ j)
    (h : ¬((i : ℕ) + 1 = j ∨ (j : ℕ) + 1 = i)) : (E i : UqslnGeneric n) * E j = E j * E i :=
  UqTypeA.E_mul_E_comm hij h

/-- Relation (5): `F_i F_j = F_j F_i` for different nodes that are not neighbours. -/
theorem F_mul_F_comm {i j : Fin (n - 1)} (hij : i ≠ j)
    (h : ¬((i : ℕ) + 1 = j ∨ (j : ℕ) + 1 = i)) : (F i : UqslnGeneric n) * F j = F j * F i :=
  UqTypeA.F_mul_F_comm hij h

/-- Relation (4) in `U_q(𝔰𝔩₃)`: `E_1² E_2 - (q + q⁻¹) E_1 E_2 E_1 + E_2 E_1² = 0` for the two
nodes of the chain. -/
theorem serre_E_sl3 :
    (E (0 : Fin 2) : UqslnGeneric 3) ^ 2 * E (1 : Fin 2) -
        ((RatFunc.X : RatFunc ℚ) + RatFunc.X⁻¹) •
          (E (0 : Fin 2) * E (1 : Fin 2) * E (0 : Fin 2)) +
      E (1 : Fin 2) * E (0 : Fin 2) ^ 2 = 0 :=
  serre_E (n := 3) (i := (0 : Fin 2)) (j := (1 : Fin 2)) (Or.inl rfl)

/-- Relation (5) in `U_q(𝔰𝔩₄)`: the generators `E_1` and `E_3` of the two ends of the chain
commute. -/
theorem E_mul_E_comm_sl4 :
    (E (0 : Fin 3) : UqslnGeneric 4) * E (2 : Fin 3) = E (2 : Fin 3) * E (0 : Fin 3) :=
  E_mul_E_comm (n := 4) (i := (0 : Fin 3)) (j := (2 : Fin 3)) (by decide) (by decide)

/-! ### The presentation -/

/-- The universal property of the presentation, for `n = m + 1` and the `m` nodes of the chain:
write `c i j` for the integer `i · j` of the source.  In a `ℚ(q)`-algebra `B`, elements `e_i`,
`f_i`, `κ_i`, `κ'_i` that satisfy relations (1)–(5) are the images of `E_i`, `F_i`, `K_i`,
`K_i⁻¹` under exactly one algebra map from `U_q(𝔰𝔩ₙ)`. -/
theorem existsUnique_algHom (m : ℕ) {B : Type*} [Ring B] [Algebra (RatFunc ℚ) B]
    (c : Fin m → Fin m → ℤ)
    (hc : ∀ i j, c i j = if i = j then 2 else if (i : ℕ) + 1 = j ∨ (j : ℕ) + 1 = i then -1 else 0)
    (e f κ κ' : Fin m → B)
    (hκ : ∀ i, κ i * κ' i = 1 ∧ κ' i * κ i = 1) (hκκ : ∀ i j, κ i * κ j = κ j * κ i)
    (hκe : ∀ i j, κ i * e j * κ' i = (RatFunc.X : RatFunc ℚ) ^ c i j • e j)
    (hκf : ∀ i j, κ i * f j * κ' i = (RatFunc.X : RatFunc ℚ) ^ (-c i j) • f j)
    (hef : ∀ i j, e i * f j - f j * e i =
      if i = j then ((RatFunc.X : RatFunc ℚ) - RatFunc.X⁻¹)⁻¹ • (κ i - κ' i) else 0)
    (hse : ∀ i j, c i j = -1 →
      e i ^ 2 * e j - ((RatFunc.X : RatFunc ℚ) + RatFunc.X⁻¹) • (e i * e j * e i) +
        e j * e i ^ 2 = 0)
    (hsf : ∀ i j, c i j = -1 →
      f i ^ 2 * f j - ((RatFunc.X : RatFunc ℚ) + RatFunc.X⁻¹) • (f i * f j * f i) +
        f j * f i ^ 2 = 0)
    (hce : ∀ i j, c i j = 0 → e i * e j = e j * e i)
    (hcf : ∀ i j, c i j = 0 → f i * f j = f j * f i) :
    ∃! φ : UqslnGeneric (m + 1) →ₐ[RatFunc ℚ] B,
      (∀ i, φ (E i) = e i) ∧ (∀ i, φ (F i) = f i) ∧ (∀ i, φ (K i) = κ i) ∧
        ∀ i, φ (Kinv i) = κ' i := by
  have hadj : ∀ i j : Fin m, (i : ℕ) + 1 = j ∨ (j : ℕ) + 1 = i → c i j = -1 := by
    intro i j h
    have hij : i ≠ j := by
      rintro rfl
      omega
    rw [hc, if_neg hij, if_pos h]
  have hfar : ∀ i j : Fin m, i ≠ j → ¬((i : ℕ) + 1 = j ∨ (j : ℕ) + 1 = i) → c i j = 0 :=
    fun i j hij h => by rw [hc, if_neg hij, if_neg h]
  exact UqTypeA.existsUnique_algHom (m := m) e f κ κ' hκ hκκ
    (fun i j => (hκe i j).trans (by rw [hc]))
    (fun i j => (hκf i j).trans (by rw [hc]))
    hef (fun i j h => hse i j (hadj i j h)) (fun i j h => hsf i j (hadj i j h))
    (fun i j hij h => hce i j (hfar i j hij h)) (fun i j hij h => hcf i j (hfar i j hij h))

/-- The algebra is generated by the `E_i`, `F_i`, `K_i` and `K_i⁻¹`. -/
theorem adjoin_generators :
    Algebra.adjoin (RatFunc ℚ) (Set.range (E : Fin (n - 1) → UqslnGeneric n) ∪
      Set.range (F : Fin (n - 1) → UqslnGeneric n) ∪
      Set.range (K : Fin (n - 1) → UqslnGeneric n) ∪
      Set.range (Kinv : Fin (n - 1) → UqslnGeneric n)) = ⊤ :=
  UqTypeA.adjoin_generators

/-! ### Nothing collapses -/

/-- The generators `E_i` are not zero. -/
theorem E_ne_zero (i : Fin (n - 1)) : (E i : UqslnGeneric n) ≠ 0 :=
  UqTypeA.E_ne_zero i

/-- The generators `F_i` are not zero. -/
theorem F_ne_zero (i : Fin (n - 1)) : (F i : UqslnGeneric n) ≠ 0 :=
  UqTypeA.F_ne_zero i

/-- `E_i` and `F_i` do not commute: `K_i - K_i⁻¹` is not zero. -/
theorem E_mul_F_ne (i : Fin (n - 1)) : (E i : UqslnGeneric n) * F i ≠ F i * E i :=
  UqTypeA.E_mul_F_ne i

/-- `K_i` has infinite order; in particular `K_i ≠ 1`. -/
theorem K_pow_ne_one (i : Fin (n - 1)) {a : ℕ} (ha : a ≠ 0) : (K i : UqslnGeneric n) ^ a ≠ 1 :=
  UqTypeA.K_single_pow_ne_one i ha

/-- `K_i` is not its own inverse. -/
theorem K_ne_Kinv (i : Fin (n - 1)) : (K i : UqslnGeneric n) ≠ Kinv i :=
  UqTypeA.K_single_ne_K_neg i

/-- The exponent of `q` in relation (2) is forced: a scalar `c` with `K_i E_j K_i⁻¹ = c E_j` is
`q ^ (i · j)`, so that `q²`, `q⁻¹` and `1` cannot be exchanged. -/
theorem eq_zpow_of_K_mul_E_mul_Kinv (i j : Fin (n - 1)) (c : RatFunc ℚ)
    (h : (K i : UqslnGeneric n) * E j * Kinv i = c • E j) :
    c = RatFunc.X ^
      (if i = j then 2 else if (i : ℕ) + 1 = j ∨ (j : ℕ) + 1 = i then -1 else 0 : ℤ) :=
  UqTypeA.eq_zpow_of_K_mul_E_mul_K_neg i j c h

/-- The generators `E_i`, `E_j` of neighbours do not commute: relation (4) does not hide the
commutation of relation (5). -/
theorem E_mul_E_ne_of_adjacent {i j : Fin (n - 1)} (h : (i : ℕ) + 1 = j ∨ (j : ℕ) + 1 = i) :
    (E i : UqslnGeneric n) * E j ≠ E j * E i :=
  UqTypeA.E_mul_E_ne_of_adjacent h

/-- The vector representation of `U_q(𝔰𝔩_(m+1))` on `ℚ(q)^(m+1)`: `E_i` and `F_i` act by the
matrix units `e_(i, i+1)` and `e_(i+1, i)`, and `K_i` by the diagonal matrix with `q` in place
`i`, `q⁻¹` in place `i + 1` and `1` elsewhere. -/
theorem exists_algHom_vector (m : ℕ) :
    ∃ φ : UqslnGeneric (m + 1) →ₐ[RatFunc ℚ] Matrix (Fin (m + 1)) (Fin (m + 1)) (RatFunc ℚ),
      (∀ i : Fin m, φ (E i) = Matrix.single i.castSucc i.succ 1) ∧
      (∀ i : Fin m, φ (F i) = Matrix.single i.succ i.castSucc 1) ∧
      (∀ i : Fin m, φ (K i) = Matrix.diagonal fun a =>
        if a = i.castSucc then RatFunc.X else if a = i.succ then RatFunc.X⁻¹ else 1) ∧
      ∀ i : Fin m, φ (Kinv i) = Matrix.diagonal fun a =>
        if a = i.castSucc then RatFunc.X⁻¹ else if a = i.succ then RatFunc.X else 1 :=
  UqTypeA.exists_algHom_vector

/-! ### Small cases -/

/-- For `n = 2` the algebra is the algebra of the generic quantum group of `𝔰𝔩₂`. -/
theorem two_eq_genericSlTwo : UqslnGeneric 2 = GenericSlTwo ℚ :=
  rfl

/-- In `U_q(𝔰𝔩₂)`: `K E K⁻¹ = q² E`. -/
theorem K_mul_E_mul_Kinv_sl2 :
    (K (0 : Fin 1) : UqslnGeneric 2) * E (0 : Fin 1) * Kinv (0 : Fin 1) =
      (RatFunc.X : RatFunc ℚ) ^ (2 : ℤ) • E (0 : Fin 1) :=
  K_mul_E_mul_Kinv (n := 2) (0 : Fin 1) (0 : Fin 1)

/-- For `n ≤ 1`, outside the range `n ≥ 2` of the source, there is no node and the algebra is
the ground field `ℚ(q)`. -/
theorem algebraMap_bijective_of_le_one (h : n ≤ 1) :
    Function.Bijective (algebraMap (RatFunc ℚ) (UqslnGeneric n)) :=
  UqTypeA.algebraMap_bijective_of_eq_zero (by omega)

end UqslnGeneric

end QuantumGroup
