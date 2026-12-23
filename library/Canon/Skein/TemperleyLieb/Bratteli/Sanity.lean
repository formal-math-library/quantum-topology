import Canon.Skein.TemperleyLieb.Bratteli
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Module

noncomputable section

namespace TemperleyLieb.BratteliSanity

open TemperleyLieb BratteliVertex

/-- `2 ∈ (ZMod 5)ˣ`, a primitive fourth root of unity (`q = i`): `ℓ = 2`, `β = 0`. -/
def q5 : (ZMod 5)ˣ := ⟨2, 3, by decide, by decide⟩

/-- `2 ∈ (ZMod 17)ˣ`, a primitive eighth root of unity: `ℓ = 4`, `β = 2 + 9 = √2`. -/
def q17 : (ZMod 17)ˣ := ⟨2, 9, by decide, by decide⟩

/-- `2 ∈ ℚˣ`, not a root of unity. -/
def qQ : ℚˣ := ⟨2, 1 / 2, by norm_num, by norm_num⟩

/-- The vertex `(1, 0)`. -/
def v10 : BratteliVertex := ⟨1, 0, by norm_num, by norm_num⟩
/-- The vertex `(2, 0)`. -/
def v20 : BratteliVertex := ⟨2, 0, by norm_num, by norm_num⟩
/-- The vertex `(2, 1)`. -/
def v21 : BratteliVertex := ⟨2, 1, by norm_num, by norm_num⟩
/-- The vertex `(3, 0)`. -/
def v30 : BratteliVertex := ⟨3, 0, by norm_num, by norm_num⟩
/-- The vertex `(4, 0)`. -/
def v40 : BratteliVertex := ⟨4, 0, by norm_num, by norm_num⟩
/-- The vertex `(4, 1)`. -/
def v41 : BratteliVertex := ⟨4, 1, by norm_num, by norm_num⟩
/-- The vertex `(4, 2)`. -/
def v42 : BratteliVertex := ⟨4, 2, by norm_num, by norm_num⟩
/-- The vertex `(5, 0)`. -/
def v50 : BratteliVertex := ⟨5, 0, by norm_num, by norm_num⟩
/-- The vertex `(5, 2)`. -/
def v52 : BratteliVertex := ⟨5, 2, by norm_num, by norm_num⟩
/-- The vertex `(6, 0)`. -/
def v60 : BratteliVertex := ⟨6, 0, by norm_num, by norm_num⟩
/-- The vertex `(6, 3)`. -/
def v63 : BratteliVertex := ⟨6, 3, by norm_num, by norm_num⟩

/-- `q = −1`: `q² = 1`, so `ℓ = 1`.
Catalogue: qt-def-order-of-a-root-of-unity-temperley-lieb-parametrisation. -/
theorem rootOrder_neg_one : rootOrder (-1 : ℤˣ) = 1 := by
  simp [rootOrder]

/-- `q = i` (here `2 ∈ ZMod 5`): `q² = −1`, so `ℓ = 2`.
Catalogue: qt-def-order-of-a-root-of-unity-temperley-lieb-parametrisation. -/
theorem rootOrder_q5 : rootOrder q5 = 2 :=
  (orderOf_eq_iff (by norm_num)).2 ⟨by decide, by decide⟩

/-- No positive power of `2 ∈ ℚˣ` is `1`. -/
theorem qQ_pow_ne_one (m : ℕ) (hm : 0 < m) : qQ ^ m ≠ 1 := by
  intro h
  have h' := congrArg Units.val h
  rw [Units.val_pow_eq_pow_val, Units.val_one] at h'
  have h2 : ((qQ : ℚˣ) : ℚ) = 2 := rfl
  rw [h2] at h'
  exact absurd h' (one_lt_pow₀ (by norm_num : (1 : ℚ) < 2) hm.ne').ne'

/-- `q = 2 ∈ ℚ` is not a root of unity: `ℓ = 0`.
Catalogue: qt-def-order-of-a-root-of-unity-temperley-lieb-parametrisation. -/
theorem rootOrder_qQ : rootOrder qQ = 0 :=
  orderOf_eq_zero_iff'.2 fun m hm h => qQ_pow_ne_one (2 * m) (by omega) (by rw [pow_mul]; exact h)

/-- Row `2` sits below `(1, 0)`: `(2, 1)` in column `1`, left of `(2, 0)` in column `3`, both
joined to `(1, 0)`.
Catalogue: qt-con-bratteli-diagram. -/
theorem bratteli_row_two : column v21 = 1 ∧ column v20 = 3 ∧ bratteliDiagram.Adj v10 v20 ∧
    bratteliDiagram.Adj v10 v21 :=
  ⟨rfl, rfl, ⟨rfl, Or.inl rfl⟩, ⟨rfl, Or.inr rfl⟩⟩

/-- Edges go down one row and never lose links: no edge `(2, 1) → (3, 0)`, none `(2, 0) → (1, 0)`.
Catalogue: qt-con-bratteli-diagram. -/
theorem bratteli_not_adj : ¬bratteliDiagram.Adj v21 v30 ∧ ¬bratteliDiagram.Adj v20 v10 := by
  refine ⟨?_, ?_⟩
  · rintro ⟨-, h | h⟩ <;> exact absurd h (by decide)
  · rintro ⟨h, -⟩; exact absurd h (by decide)

/-- The diagram starts at `TL_1`: no vertex in row `0`.
Catalogue: qt-con-bratteli-diagram. -/
theorem bratteliVertex_n_ne_zero (v : BratteliVertex) : v.n ≠ 0 := by
  have := v.one_le; omega

/-- At `q = i`: `(1, 0)` (column `2`) and `(3, 0)` (column `4`) are critical.
Catalogue: qt-def-critical-pair-n-p. -/
theorem isCritical_q5 : v10.IsCritical q5 ∧ v30.IsCritical q5 := by
  unfold IsCritical; decide

/-- At `q = i`: `(2, 0)` (column `3`, `q⁶ = −1`) is not critical.
Catalogue: qt-def-critical-pair-n-p. -/
theorem not_isCritical_q5 : ¬v20.IsCritical q5 := by
  unfold IsCritical; decide

/-- At `q = −1` (`q² = 1`) every pair is critical.
Catalogue: qt-def-critical-pair-n-p. -/
theorem isCritical_neg_one (v : BratteliVertex) : v.IsCritical (-1 : ℤˣ) := by
  unfold IsCritical; rw [pow_mul]; simp

/-- `q⁴ = 1` at `q = i`. -/
theorem q5_pow_four : q5 ^ 4 = 1 := by decide

/-- At `β = 0` (`q = i`, `ℓ = 2`) the critical lines are the even columns.
Catalogue: qt-def-critical-line-and-critical-strip-in-the-bratteli-diagram. -/
theorem isCriticalLine_q5_iff (c : ℕ) : IsCriticalLine q5 c ↔ 0 < c ∧ 2 ∣ c := by
  constructor
  · rintro ⟨v, rfl, hv⟩
    refine ⟨by unfold column; have := v.two_mul_le; omega, ?_⟩
    unfold IsCritical at hv
    rw [pow_mul] at hv
    rw [← rootOrder_q5]
    exact orderOf_dvd_of_pow_eq_one hv
  · rintro ⟨hc, k, rfl⟩
    refine ⟨⟨2 * k - 1, 0, by omega, by omega⟩, show 2 * k - 1 + 1 - 2 * 0 = 2 * k by omega, ?_⟩
    unfold IsCritical column
    rw [show 2 * (2 * k - 1 + 1 - 2 * 0) = 4 * k by omega, pow_mul, q5_pow_four, one_pow]

/-- Column `0` carries no vertex, hence is never a critical line (although `q⁰ = 1`).
Catalogue: qt-def-critical-line-and-critical-strip-in-the-bratteli-diagram. -/
theorem not_isCriticalLine_zero {R : Type*} [CommRing R] (q : Rˣ) : ¬IsCriticalLine q 0 := by
  rintro ⟨v, hv, -⟩
  have := v.two_mul_le
  unfold column at hv
  omega

/-- At `q = i`, `(2, 0)` (column `3`) lies in the strip between the critical lines `2` and `4`.
Catalogue: qt-def-critical-line-and-critical-strip-in-the-bratteli-diagram. -/
theorem mem_criticalStrip_q5 : v20 ∈ criticalStrip q5 2 4 := by
  refine ⟨(isCriticalLine_q5_iff 2).2 (by decide), (isCriticalLine_q5_iff 4).2 (by decide),
    fun d h₁ h₂ h => ?_, by decide, by decide⟩
  have := ((isCriticalLine_q5_iff d).1 h).2
  omega

/-- At `q = i`, columns `2` and `6` are not consecutive critical lines (`4` lies between), so
they bound no strip.
Catalogue: qt-def-critical-line-and-critical-strip-in-the-bratteli-diagram. -/
theorem not_mem_criticalStrip_q5 : v20 ∉ criticalStrip q5 2 6 := by
  rintro ⟨-, -, h, -⟩
  exact h 4 (by norm_num) (by norm_num) ((isCriticalLine_q5_iff 4).2 (by decide))

/-- `ℓ = 2`, `n − 2p + 1 = 4` (`(3, 0)`): `k = 1`, `r = 2 = ℓ` (`4 = 1 · 2 + 2`).
Catalogue: qt-def-division-of-n-2p-1-by-k-n-p-and-r-n-p. -/
theorem columnDiv_columnMod_v30 : v30.columnDiv 2 = 1 ∧ v30.columnMod 2 = 2 := by decide

/-- For `ℓ > 0`: `n − 2p + 1 = k ℓ + r` with `1 ≤ r ≤ ℓ`.
Catalogue: qt-def-division-of-n-2p-1-by-k-n-p-and-r-n-p. -/
theorem column_eq_columnDiv_mul_add_columnMod (ℓ : ℕ) (hℓ : 0 < ℓ) (v : BratteliVertex) :
    v.column = v.columnDiv ℓ * ℓ + v.columnMod ℓ ∧ 1 ≤ v.columnMod ℓ ∧ v.columnMod ℓ ≤ ℓ := by
  have h₁ := Nat.div_add_mod' (v.n - 2 * v.p) ℓ
  have h₂ := Nat.mod_lt (v.n - 2 * v.p) hℓ
  have h₃ := v.two_mul_le
  unfold column columnDiv columnMod
  refine ⟨?_, by omega, by omega⟩
  rw [← add_assoc, h₁]
  omega

/-- `ℓ = 0` (`q` not a root of unity): `k = 0` and `r` is the whole column.
Catalogue: qt-def-division-of-n-2p-1-by-k-n-p-and-r-n-p. -/
theorem columnDiv_columnMod_zero (v : BratteliVertex) :
    v.columnDiv 0 = 0 ∧ v.columnMod 0 = v.column := by
  have := v.two_mul_le
  unfold columnDiv columnMod column
  simp only [Nat.div_zero, Nat.mod_zero, true_and]
  omega

/-- The critical line at column `2` for `q = i`. -/
theorem isCriticalLine_q5_two : IsCriticalLine q5 2 := (isCriticalLine_q5_iff 2).2 (by decide)

/-- The critical line at column `4` for `q = i`. -/
theorem isCriticalLine_q5_four : IsCriticalLine q5 4 := (isCriticalLine_q5_iff 4).2 (by decide)

/-- At `q = i`, `n = 4`: `(4, 2)` (column `1`) reflects across `2` to `(4, 1)` (column `3`), then
across `4` to `(4, 0)` (column `5`).
Catalogue: qt-def-orbit-of-p-under-reflection-across-critical-lines. -/
theorem mem_linkageOrbit_q5 : v40 ∈ linkageOrbit q5 v42 := by
  refine Or.inr ⟨by unfold IsCritical; decide, ?_⟩
  exact Relation.ReflTransGen.tail (b := v41)
    (Relation.ReflTransGen.single ⟨rfl, 2, isCriticalLine_q5_two, rfl⟩)
    ⟨rfl, 4, isCriticalLine_q5_four, rfl⟩

/-- A critical pair is alone in its orbit: at `q = i`, `(5, 0)` (column `6`) is critical, so
`(5, 2)` (column `2`, its mirror image across `4`) is not in its orbit.
Catalogue: qt-def-orbit-of-p-under-reflection-across-critical-lines. -/
theorem not_mem_linkageOrbit_of_isCritical : v52 ∉ linkageOrbit q5 v50 := by
  rintro (⟨-, h⟩ | ⟨h, -⟩)
  · exact absurd (congrArg BratteliVertex.p h) (by decide)
  · exact h (by unfold IsCritical; decide)

/-- For `q = 2 ∈ ℚ` there is no critical line. -/
theorem not_isCriticalLine_qQ (c : ℕ) : ¬IsCriticalLine qQ c := by
  rintro ⟨v, -, hv⟩
  have := v.two_mul_le
  exact qQ_pow_ne_one (2 * v.column) (by unfold column; omega) hv

/-- For `q` not a root of unity there are no critical lines and orbits are singletons: `(4, 0)`
is not in the orbit of `(4, 2)`.
Catalogue: qt-def-orbit-of-p-under-reflection-across-critical-lines. -/
theorem not_mem_linkageOrbit_qQ : v40 ∉ linkageOrbit qQ v42 := by
  rintro (⟨-, h⟩ | ⟨-, h⟩)
  · exact absurd (congrArg BratteliVertex.p h) (by decide)
  · rcases Relation.ReflTransGen.cases_tail h with h | ⟨b, -, -, c, hc, -⟩
    · exact absurd (congrArg BratteliVertex.p h) (by decide)
    · exact not_isCriticalLine_qQ c hc

/-- The orbit example (Equations (7.19)-(7.21)): members of one orbit share
`f_{n,p} = q^{n−2p+1} + q^{−(n−2p+1)}`. At `q = i` the orbit `(4, 2)`, `(4, 1)`, `(4, 0)` of
`mem_linkageOrbit_q5` (columns `1`, `3`, `5`) has `f = 0` throughout.
Catalogue: qt-def-orbit-of-p-under-reflection-across-critical-lines. -/
theorem linkageOrbit_q5_eigenvalue :
    ((q5 ^ v41.column : (ZMod 5)ˣ) : ZMod 5) + ((q5 ^ v41.column)⁻¹ : (ZMod 5)ˣ) =
        ((q5 ^ v42.column : (ZMod 5)ˣ) : ZMod 5) + ((q5 ^ v42.column)⁻¹ : (ZMod 5)ˣ) ∧
      ((q5 ^ v40.column : (ZMod 5)ˣ) : ZMod 5) + ((q5 ^ v40.column)⁻¹ : (ZMod 5)ˣ) =
        ((q5 ^ v42.column : (ZMod 5)ˣ) : ZMod 5) + ((q5 ^ v42.column)⁻¹ : (ZMod 5)ˣ) := by
  decide

/-- `ℓ = 4` for `q = 2 ∈ ZMod 17`. -/
theorem rootOrder_q17 : rootOrder q17 = 4 :=
  (orderOf_eq_iff (by norm_num)).2 ⟨by decide, by decide⟩

/-- At `ℓ = 4` (`β = √2`): `(4, 0)`, `(4, 1)` (columns `5`, `3`) are symmetric about the critical
line `4`.
Catalogue: qt-def-symmetric-pair-n-p-n-p-across-a-critical-line. -/
theorem isSymmetricPair_q17 : IsSymmetricPair q17 v40 v41 := by
  refine ⟨rfl, by decide, ?_, ?_, by unfold IsCritical; decide, by unfold IsCritical; decide, 4,
    ⟨v30, rfl, by unfold IsCritical; decide⟩, rfl⟩ <;> rw [rootOrder_q17] <;> decide

/-- At `ℓ = 4`: `(2, 0)`, `(2, 1)` (columns `3`, `1`) are symmetric about column `2`, which is not
critical, so they do not form a symmetric pair.
Catalogue: qt-def-symmetric-pair-n-p-n-p-across-a-critical-line. -/
theorem not_isSymmetricPair_q17 : ¬IsSymmetricPair q17 v20 v21 := by
  rintro ⟨-, -, -, -, -, -, c, ⟨v, hv, hcrit⟩, hsum⟩
  have h4 : column v20 + column v21 = 4 := rfl
  have hc : c = 2 := by omega
  subst hc
  unfold IsCritical at hcrit
  rw [hv] at hcrit
  exact absurd hcrit (by decide)

/-- At `ℓ = 2`: `(6, 0)`, `(6, 3)` (columns `7`, `1`) are symmetric about the critical line `4`
but `|p − p'| = 3 ≥ ℓ`, so they do not form a symmetric pair.
Catalogue: qt-def-symmetric-pair-n-p-n-p-across-a-critical-line. -/
theorem not_isSymmetricPair_q5_far : ¬IsSymmetricPair q5 v60 v63 := by
  rintro ⟨-, -, -, h, -⟩
  rw [rootOrder_q5] at h
  exact absurd h (by decide)

/-- Degenerate case `ℓ = 0` (`q = 2 ∈ ℚ`, not a root of unity): the bound `|p − p'| < ℓ` fails,
so there are no symmetric pairs.
Catalogue: qt-def-symmetric-pair-n-p-n-p-across-a-critical-line. -/
theorem not_isSymmetricPair_qQ (v w : BratteliVertex) : ¬IsSymmetricPair qQ v w := by
  rintro ⟨-, -, h₁, h₂, -⟩
  rw [rootOrder_qQ] at h₁ h₂
  omega

variable {R : Type*} [CommRing R]

/-- `u_i² = δ u_i`. -/
theorem e_mul_self (δ : R) (n : ℕ) (i : Fin (n - 1)) :
    e R δ n i * e R δ n i = δ • e R δ n i := by
  have := RingQuot.mkAlgHom_rel R (s := TemperleyLieb.Rel R δ n) (Or.inl ⟨i, rfl, rfl⟩)
  simpa only [map_mul, map_smul, TemperleyLieb.e] using this

/-- `u_i u_j u_i = u_i` for `|i − j| = 1`. -/
theorem e_mul_e_mul_e (δ : R) (n : ℕ) (i j : Fin (n - 1))
    (hij : (i : ℕ) + 1 = j ∨ (j : ℕ) + 1 = i) :
    e R δ n i * e R δ n j * e R δ n i = e R δ n i := by
  have := RingQuot.mkAlgHom_rel R (s := TemperleyLieb.Rel R δ n)
    (Or.inr (Or.inl ⟨i, j, hij, rfl, rfl⟩))
  simpa only [map_mul, TemperleyLieb.e] using this

/-- The one-dimensional representation `u_i ↦ 0` of `TL_n(δ)` (the standard module
`V_{n,0}`). -/
def trivialRep (δ : R) (n : ℕ) : TemperleyLieb R δ n →ₐ[R] R :=
  RingQuot.liftAlgHom R ⟨FreeAlgebra.lift R fun _ => 0, by
    rintro x y (⟨i, rfl, rfl⟩ | ⟨i, j, -, rfl, rfl⟩ | ⟨i, j, -, rfl, rfl⟩) <;> simp⟩

/-- `u_i ↦ 0`. -/
theorem trivialRep_e (δ : R) (n : ℕ) (i : Fin (n - 1)) : trivialRep δ n (e R δ n i) = 0 := by
  simp [trivialRep, TemperleyLieb.e, RingQuot.liftAlgHom_mkAlgHom_apply]

/-- `H_1 = 1`. -/
theorem windingElement_of_val_eq_zero (q : Rˣ) {n : ℕ} (j : Fin n) (hj : (j : ℕ) = 0) :
    windingElement q j = 1 := by
  obtain ⟨j, hjn⟩ := j
  dsimp only at hj
  subst hj
  show (List.ofFn (n := 0) _).reverse.prod * (List.ofFn (n := 0) _).prod = _
  simp

/-- `H_2 = h_0²`. -/
theorem windingElement_of_val_eq_one (q : Rˣ) {n : ℕ} (j : Fin n) (hj : (j : ℕ) = 1) :
    windingElement q j =
      crossingElement q n ⟨0, by omega⟩ * crossingElement q n ⟨0, by omega⟩ := by
  obtain ⟨j, hjn⟩ := j
  dsimp only at hj
  subst hj
  show (List.ofFn (n := 1) _).reverse.prod * (List.ofFn (n := 1) _).prod = _
  simp [List.ofFn_succ]

/-- `H_3 = h_1 h_0 h_0 h_1` in `TL_3`. -/
theorem windingElement_two (q : Rˣ) :
    windingElement q (2 : Fin 3) =
      crossingElement q 3 ⟨1, by norm_num⟩ * crossingElement q 3 ⟨0, by norm_num⟩ *
        (crossingElement q 3 ⟨0, by norm_num⟩ * crossingElement q 3 ⟨1, by norm_num⟩) := by
  show (List.ofFn (n := 2) _).reverse.prod * (List.ofFn (n := 2) _).prod = _
  simp [List.ofFn_succ]

/-- `F_1 = (q² + q⁻²) · 1` in `TL_1` (Equation (A.3a)).
Catalogue: qt-con-central-element-fn-of-the-temperley-lieb-algebra. -/
theorem centralElementF_one (q : Rˣ) :
    centralElementF q 1 = algebraMap R _ ((q : R) ^ 2 + ((q⁻¹ : Rˣ) : R) ^ 2) := by
  have h : (q : R) * ((q⁻¹ : Rˣ) : R) = 1 := Units.mul_inv q
  rw [centralElementF, Fin.sum_univ_one, windingElement_of_val_eq_zero q _ rfl,
    Algebra.algebraMap_eq_smul_one, Algebra.algebraMap_eq_smul_one]
  calc _ = (((q⁻¹ : Rˣ) : R) ^ 1 * (loopWeight q + ((q : R) ^ 3 - q))) •
        (1 : TemperleyLieb R (loopWeight q) 1) := by module
    _ = _ := by
      congr 1
      unfold loopWeight
      linear_combination ((q : R) ^ 2) * h

/-- `F_2 = (q³ + q⁻³) · 1 + (2 − q² − q⁻²) u_1` in `TL_2`: `F_2` acts on `V_{2,0}` (`u_1 = 0`) by
`q³ + q⁻³` and on `V_{2,1}` (`u_1 = β`) by `q + q⁻¹`, the eigenvalues `q^{n−2p+1} + q^{−(n−2p+1)}`.
Catalogue: qt-con-central-element-fn-of-the-temperley-lieb-algebra. -/
theorem centralElementF_two (q : Rˣ) :
    centralElementF q 2 = algebraMap R _ ((q : R) ^ 3 + ((q⁻¹ : Rˣ) : R) ^ 3) +
      (2 - (q : R) ^ 2 - ((q⁻¹ : Rˣ) : R) ^ 2) • e R (loopWeight q) 2 ⟨0, by norm_num⟩ := by
  have h : (q : R) * ((q⁻¹ : Rˣ) : R) = 1 := Units.mul_inv q
  have hEE := e_mul_self (loopWeight q) 2 ⟨0, by norm_num⟩
  have hc : crossingElement q 2 ⟨0, by norm_num⟩ =
      (q : R) • (1 : TemperleyLieb R (loopWeight q) 2) - e R (loopWeight q) 2 ⟨0, by norm_num⟩ := by
    rw [crossingElement, Algebra.algebraMap_eq_smul_one]
  have hsq : crossingElement q 2 ⟨0, by norm_num⟩ * crossingElement q 2 ⟨0, by norm_num⟩ =
      ((q : R) ^ 2) • (1 : TemperleyLieb R (loopWeight q) 2) +
        (loopWeight q - 2 * q) • e R (loopWeight q) 2 ⟨0, by norm_num⟩ := by
    rw [hc]
    simp only [sub_mul, mul_sub, smul_mul_assoc, mul_smul_comm, one_mul, mul_one, hEE]
    module
  rw [centralElementF, Fin.sum_univ_two, windingElement_of_val_eq_zero q _ rfl,
    windingElement_of_val_eq_one q _ rfl, hsq, Algebra.algebraMap_eq_smul_one,
    Algebra.algebraMap_eq_smul_one]
  calc _ = (((q⁻¹ : Rˣ) : R) ^ 2 * (loopWeight q + ((q : R) ^ 3 - q) * (1 + (q : R) ^ 2))) •
        (1 : TemperleyLieb R (loopWeight q) 2) +
        (((q⁻¹ : Rˣ) : R) ^ 2 * (((q : R) ^ 3 - q) * (loopWeight q - 2 * q))) •
          e R (loopWeight q) 2 ⟨0, by norm_num⟩ := by module
    _ = _ := by
      congr 2
      · unfold loopWeight
        linear_combination ((q : R) ^ 3 * ((q : R) * ((q⁻¹ : Rˣ) : R) + 1)) * h
      · unfold loopWeight
        linear_combination (((q : R) * ((q⁻¹ : Rˣ) : R)) ^ 2 + 2 * ((q : R) * ((q⁻¹ : Rˣ) : R)) +
          2 - (q : R) ^ 2 * (1 + (q : R) * ((q⁻¹ : Rˣ) : R)) - ((q⁻¹ : Rˣ) : R) ^ 2) * h

/-- `F_3 = (q⁴ + q⁻⁴) · 1 − (q − q⁻¹)(q² − q⁻²)(u_1 + u_2) + (q − q⁻¹)² (u_1 u_2 + u_2 u_1)` in
`TL_3` (Equation (A.3c)). This sees the order of the factors in `H_3 = h_1 h_0 h_0 h_1`: the
reversed product `h_0 h_1 h_1 h_0` gives `u_1`, `u_2` unequal coefficients.
Catalogue: qt-con-central-element-fn-of-the-temperley-lieb-algebra. -/
theorem centralElementF_three (q : Rˣ) :
    centralElementF q 3 =
      algebraMap R _ ((q : R) ^ 4 + ((q⁻¹ : Rˣ) : R) ^ 4) -
        (((q : R) - ((q⁻¹ : Rˣ) : R)) * ((q : R) ^ 2 - ((q⁻¹ : Rˣ) : R) ^ 2)) •
          (e R (loopWeight q) 3 ⟨0, by norm_num⟩ + e R (loopWeight q) 3 ⟨1, by norm_num⟩) +
        ((q : R) - ((q⁻¹ : Rˣ) : R)) ^ 2 •
          (e R (loopWeight q) 3 ⟨0, by norm_num⟩ * e R (loopWeight q) 3 ⟨1, by norm_num⟩ +
            e R (loopWeight q) 3 ⟨1, by norm_num⟩ * e R (loopWeight q) 3 ⟨0, by norm_num⟩) := by
  have h : (q : R) * ((q⁻¹ : Rˣ) : R) = 1 := Units.mul_inv q
  have hc0 : crossingElement q 3 ⟨0, by norm_num⟩ =
      (q : R) • (1 : TemperleyLieb R (loopWeight q) 3) - e R (loopWeight q) 3 ⟨0, by norm_num⟩ := by
    rw [crossingElement, Algebra.algebraMap_eq_smul_one]
  have hc1 : crossingElement q 3 ⟨1, by norm_num⟩ =
      (q : R) • (1 : TemperleyLieb R (loopWeight q) 3) - e R (loopWeight q) 3 ⟨1, by norm_num⟩ := by
    rw [crossingElement, Algebra.algebraMap_eq_smul_one]
  rw [centralElementF, Fin.sum_univ_three, windingElement_of_val_eq_zero q _ rfl,
    windingElement_of_val_eq_one q _ rfl, windingElement_two, hc0, hc1]
  set a := e R (loopWeight q) 3 ⟨0, by norm_num⟩
  set b := e R (loopWeight q) 3 ⟨1, by norm_num⟩
  have haa : a * a = loopWeight q • a := e_mul_self _ _ _
  have hbb : b * b = loopWeight q • b := e_mul_self _ _ _
  have hbab : b * (a * b) = b := by rw [← mul_assoc]; exact e_mul_e_mul_e _ _ _ _ (Or.inr rfl)
  have haa' (x) : a * (a * x) = loopWeight q • (a * x) := by
    rw [← mul_assoc, haa, smul_mul_assoc]
  rw [Algebra.algebraMap_eq_smul_one, Algebra.algebraMap_eq_smul_one]
  simp only [sub_mul, mul_sub, smul_mul_assoc, mul_smul_comm, one_mul, mul_one, mul_assoc, haa',
    haa, hbb, hbab, smul_sub, smul_add, smul_smul]
  match_scalars
  all_goals
    unfold loopWeight
    generalize ((q⁻¹ : Rˣ) : R) = Q at h ⊢
    generalize (q : R) = x at h ⊢
  · linear_combination (x ^ 4 + x ^ 5 * Q + x ^ 6 * Q ^ 2) * h
  all_goals first
    | linear_combination (-Q ^ 3 + x * Q ^ 2 + x ^ 2 * Q - x ^ 3 + x ^ 3 * Q ^ 2 - x ^ 4 * Q +
        x ^ 4 * Q ^ 3 - x ^ 5 * Q ^ 2) * h
    | linear_combination (Q ^ 2 - 2 * x * Q + x * Q ^ 3 + x ^ 2 - 2 * x ^ 2 * Q ^ 2 + x ^ 3 * Q -
        x ^ 3 * Q ^ 3 + x ^ 4 * Q ^ 2) * h

/-- On `V_{n,0}` (every `u_i` acting by `0`) `F_n` acts by `q^{n+1} + q^{−(n+1)}`, the eigenvalue
`q^{n−2p+1} + q^{−(n−2p+1)}` at `p = 0`; for every `n`, including `F_0 = β`.
Catalogue: qt-con-central-element-fn-of-the-temperley-lieb-algebra. -/
theorem trivialRep_centralElementF (q : Rˣ) (n : ℕ) :
    trivialRep (loopWeight q) n (centralElementF q n) =
      (q : R) ^ (n + 1) + ((q⁻¹ : Rˣ) : R) ^ (n + 1) := by
  have h : (q : R) * ((q⁻¹ : Rˣ) : R) = 1 := Units.mul_inv q
  have hn : (q : R) ^ n * ((q⁻¹ : Rˣ) : R) ^ n = 1 := by rw [← mul_pow, h, one_pow]
  have hw : ∀ j : Fin n,
      trivialRep (loopWeight q) n (windingElement q j) = ((q : R) ^ 2) ^ (j : ℕ) := by
    intro j
    simp only [windingElement, crossingElement, map_mul, map_list_prod, List.map_reverse,
      List.prod_reverse, List.map_ofFn, Function.comp_def, map_sub, AlgHom.commutes, trivialRep_e,
      Algebra.algebraMap_self, RingHom.id_apply, sub_zero, List.prod_ofFn, Finset.prod_const,
      Finset.card_univ, Fintype.card_fin]
    ring
  have hsum :
      (∑ j : Fin n, ((q : R) ^ 2) ^ (j : ℕ)) * ((q : R) ^ 2 - 1) = ((q : R) ^ 2) ^ n - 1 := by
    rw [Fin.sum_univ_eq_sum_range (fun j => ((q : R) ^ 2) ^ j) n, geom_sum_mul]
  simp only [centralElementF, map_smul, map_add, map_sum, hw, AlgHom.commutes,
    Algebra.algebraMap_self, RingHom.id_apply, smul_eq_mul]
  unfold loopWeight
  linear_combination (((q⁻¹ : Rˣ) : R) ^ n * q) * hsum + ((q : R) ^ (n + 1)) * hn

/-- `F_2 = (q³ + q⁻³) · 1 − (q − q⁻¹)² u_1` in `TL_2`: Equation (A.3b) as printed.
Catalogue: qt-con-central-element-fn-of-the-temperley-lieb-algebra. -/
theorem centralElementF_two_printed (q : Rˣ) :
    centralElementF q 2 = algebraMap R _ ((q : R) ^ 3 + ((q⁻¹ : Rˣ) : R) ^ 3) -
      ((q : R) - ((q⁻¹ : Rˣ) : R)) ^ 2 • e R (loopWeight q) 2 ⟨0, by norm_num⟩ := by
  have h : (q : R) * ((q⁻¹ : Rˣ) : R) = 1 := Units.mul_inv q
  have hc : 2 - (q : R) ^ 2 - ((q⁻¹ : Rˣ) : R) ^ 2 = -((q : R) - ((q⁻¹ : Rˣ) : R)) ^ 2 := by
    linear_combination (-2 : R) * h
  rw [centralElementF_two, hc]
  module

/-- Dictionary with Equation (A.1): where `q` has a square root `s` (`s² = q`), the rescaled
crossing is `h_i = s (s · 1 − s⁻¹ u_{i+1})`: `s` times the crossing whose identity smoothing
carries `q^{1/2} = s` and whose cup-cap smoothing `u_{i+1}` carries `−q^{−1/2} = −s⁻¹`.
Catalogue: qt-con-central-element-fn-of-the-temperley-lieb-algebra. -/
theorem crossingElement_eq_smul_sqrt (q s : Rˣ) (hs : s ^ 2 = q) (n : ℕ) (i : Fin (n - 1)) :
    crossingElement q n i =
      (s : R) • ((s : R) • (1 : TemperleyLieb R (loopWeight q) n) -
        ((s⁻¹ : Rˣ) : R) • e R (loopWeight q) n i) := by
  have h1 : (s : R) * (s : R) = q := by rw [← sq, ← Units.val_pow_eq_pow_val, hs]
  have h2 : (s : R) * ((s⁻¹ : Rˣ) : R) = 1 := Units.mul_inv s
  rw [crossingElement, Algebra.algebraMap_eq_smul_one, smul_sub, smul_smul, smul_smul, h1, h2,
    one_smul]

/-- Dictionary with the source's `t_{i+1} = 1 − q u_{i+1}` (p. 44, the factors of `C_n`):
`h_i t_{i+1} = t_{i+1} h_i = q`, that is `h_i = q t_{i+1}⁻¹`.
Catalogue: qt-con-central-element-fn-of-the-temperley-lieb-algebra. -/
theorem crossingElement_mul_t (q : Rˣ) (n : ℕ) (i : Fin (n - 1)) :
    crossingElement q n i * (1 - (q : R) • e R (loopWeight q) n i) = algebraMap R _ (q : R) ∧
      (1 - (q : R) • e R (loopWeight q) n i) * crossingElement q n i =
        algebraMap R _ (q : R) := by
  have h : (q : R) * ((q⁻¹ : Rˣ) : R) = 1 := Units.mul_inv q
  have hEE := e_mul_self (loopWeight q) n i
  rw [crossingElement, Algebra.algebraMap_eq_smul_one]
  constructor
  all_goals
    simp only [sub_mul, mul_sub, smul_mul_assoc, mul_smul_comm, one_mul, mul_one, hEE, smul_smul]
    match_scalars
    all_goals first
      | ring1
      | unfold loopWeight; linear_combination h

/-- At `q = 4 ∈ ℚ` (`q^{1/2} = 2`), `n = 2`: `h_0 = 2 (2 · 1 − ½ u_1)`, the identity smoothing
weighted `q^{1/2}` and the cup-cap `−q^{−1/2}`; and `h_0 ≠ 2 (2 u_1 − ½ · 1)`, the other weighting
(on `V_{2,0}`, where `u_1` acts by `0`, the two act by `4` and by `−1`).
Catalogue: qt-con-central-element-fn-of-the-temperley-lieb-algebra. -/
theorem crossingElement_four_two : ∀ q : ℚˣ, (q : ℚ) = 4 →
    crossingElement q 2 ⟨0, by norm_num⟩ =
        (2 : ℚ) • ((2 : ℚ) • (1 : TemperleyLieb ℚ (loopWeight q) 2) -
          (1 / 2 : ℚ) • e ℚ (loopWeight q) 2 ⟨0, by norm_num⟩) ∧
      crossingElement q 2 ⟨0, by norm_num⟩ ≠
        (2 : ℚ) • ((2 : ℚ) • e ℚ (loopWeight q) 2 ⟨0, by norm_num⟩ -
          (1 / 2 : ℚ) • (1 : TemperleyLieb ℚ (loopWeight q) 2)) := by
  intro q hq
  refine ⟨?_, fun heq => ?_⟩
  · have hs : (⟨2, 1 / 2, by norm_num, by norm_num⟩ : ℚˣ) ^ 2 = q := Units.ext (by
      rw [Units.val_pow_eq_pow_val, hq]; norm_num)
    exact crossingElement_eq_smul_sqrt q _ hs 2 ⟨0, by norm_num⟩
  · have h := congrArg (trivialRep (loopWeight q) 2) heq
    simp only [crossingElement, map_sub, map_smul, map_one, AlgHom.commutes, trivialRep_e,
      Algebra.algebraMap_self, RingHom.id_apply, smul_eq_mul, hq] at h
    norm_num at h

end TemperleyLieb.BratteliSanity
