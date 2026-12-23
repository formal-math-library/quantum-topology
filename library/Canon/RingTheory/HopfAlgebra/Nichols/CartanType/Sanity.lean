import Canon.Lemmas.ComplementaryLemmas.RootPairingTypeB2
import Canon.Lemmas.ComplementaryLemmas.RootVectorTypeB2
import Canon.Lemmas.QuantumGroup.CartanProduct
import Canon.Lemmas.QuantumGroup.TypeATwoRootVector
import Canon.Lemmas.QuantumGroup.VermaTypeATwo
import Canon.Published3.QuantumGroup.IteratedQCommutator.Sanity
import Canon.RingTheory.HopfAlgebra.Nichols.ArithmeticRootSystem
import Canon.RingTheory.HopfAlgebra.Nichols.CartanType
import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Algebra.Lie.OfAssociative
import Mathlib.Algebra.Order.Field.Rat
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import Mathlib.RingTheory.RootsOfUnity.AlgebraicallyClosed
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination

namespace NicholsCartanTypeSanity

open Matrix QuantumGroup

instance : Fact (Nat.Prime 5) := ⟨Nat.prime_five⟩

/-- `2 ∈ ℚˣ`. -/
def two : ℚˣ := Units.mk0 2 two_ne_zero

/-- `2 ∈ 𝔽₅ˣ`, a primitive fourth root of unity (inverse `3`). -/
def v5 : (ZMod 5)ˣ := ⟨2, 3, by decide, by decide⟩

/-- The Cartan matrix of `A₂`. -/
def A2 : Matrix (Fin 2) (Fin 2) ℤ := !![2, -1; -1, 2]

/-- The Cartan matrix of `B₂`, symmetrized by `d = (1, 2)`. -/
def B2 : Matrix (Fin 2) (Fin 2) ℤ := !![2, -2; -1, 2]

/-- The Cartan matrix of `G₂`, symmetrized by `d = (1, 3)`. -/
def G2 : Matrix (Fin 2) (Fin 2) ℤ := !![2, -3; -1, 2]

/-- The Cartan matrix of `A₁ × A₁`. -/
def A1A1 : Matrix (Fin 2) (Fin 2) ℤ := !![2, 0; 0, 2]

/-- The Cartan matrix `(2)` of `sl₂`, as a diagonal matrix. -/
def sl2 : Matrix (Fin 1) (Fin 1) ℤ := diagonal fun _ => 2

/-- `2` is not a root of unity in `ℚ`. -/
theorem two_not_isOfFinOrder : ¬IsOfFinOrder two := by
  rw [isOfFinOrder_iff_pow_eq_one]
  rintro ⟨n, hn, h⟩
  have h' := congrArg Units.val h
  simp only [Units.val_pow_eq_pow_val, Units.val_one, two, Units.val_mk0] at h'
  have := one_lt_pow₀ (by norm_num : (1 : ℚ) < 2) hn.ne'
  linarith

/-- No positive power of `2 ∈ ℚˣ` is `1`. -/
theorem two_pow_ne_one (n : ℕ) (hn : n ≠ 0) : two ^ n ≠ 1 := fun h =>
  two_not_isOfFinOrder (isOfFinOrder_iff_pow_eq_one.2 ⟨n, Nat.pos_of_ne_zero hn, h⟩)

/-- The sign data `g = (t, 1)`, `χ = (sgn, 1)` realize `B₂`: `χ₁(g₂)χ₂(g₁) = 1 = χ₂(g₂)^{a₂₁}` and
`= χ₁(g₁)^{a₁₂} = (-1)^{-2}`; it would fail with the exponent base `χⱼ(gⱼ)` (`(-1)^{-1} = -1`). -/
theorem realization_B2_sign : ∃ D : CartanRealization B2 (Multiplicative ℤ) ℚ,
    D.g = ![Multiplicative.ofAdd 1, 1] ∧ D.χ = ![zpowersHom ℚˣ (-1), 1] :=
  ⟨⟨![Multiplicative.ofAdd 1, 1], ![zpowersHom ℚˣ (-1), 1], by
    intro i j; fin_cases i <;> fin_cases j <;> ext <;> norm_num [B2]⟩, rfl, rfl⟩

/-- `g = (t, t)`, `χ = (sgn, sgn)` do not realize `A₂`: `χ₁(g₂)χ₂(g₁) = 1 ≠ -1 = χ₁(g₁)^{-1}`. -/
theorem not_realization_A2_sign : ¬∃ D : CartanRealization A2 (Multiplicative ℤ) ℚ,
    D.g = ![Multiplicative.ofAdd 1, Multiplicative.ofAdd 1] ∧
      D.χ = ![zpowersHom ℚˣ (-1), zpowersHom ℚˣ (-1)] := by
  rintro ⟨D, hg, hχ⟩
  have h := congrArg Units.val (D.realization 0 1)
  rw [hg, hχ] at h
  norm_num [A2] at h

/-- `g = (t, t)`, `χ = (2⁻¹, 2)` realize `A₁ × A₁`, and the braiding matrix is `qᵢⱼ = χⱼ(gᵢ)`:
`q₁₂ = 2`, `q₂₁ = 1/2` (from `c(xᵢ ⊗ xⱼ) = gᵢ·xⱼ ⊗ xᵢ`). -/
theorem braidingMatrix_A1A1 : ∃ D : CartanRealization A1A1 (Multiplicative ℤ) ℚ,
    D.χ = ![zpowersHom ℚˣ two⁻¹, zpowersHom ℚˣ two] ∧
      D.braidingMatrix 0 1 = 2 ∧ D.braidingMatrix 1 0 = 1 / 2 :=
  ⟨⟨![Multiplicative.ofAdd 1, Multiplicative.ofAdd 1], ![zpowersHom ℚˣ two⁻¹, zpowersHom ℚˣ two],
    by intro i j; fin_cases i <;> fin_cases j <;> ext <;> norm_num [A1A1, two]⟩, rfl,
    by norm_num [CartanRealization.braidingMatrix, two],
    by norm_num [CartanRealization.braidingMatrix, two]⟩

/-- The character `m ↦ 2^(m₁a₁ⱼ + m₂a₂ⱼ)` of `Γ = ℤ²` for `A₂`, so that `χⱼ(gᵢ) = 2^(aᵢⱼ)`. -/
def chiA2 (j : Fin 2) : Multiplicative ℤ × Multiplicative ℤ →* ℚˣ :=
  (zpowersHom ℚˣ (two ^ A2 0 j)).coprod (zpowersHom ℚˣ (two ^ A2 1 j))

/-- Genuine data: the realization of `A₂` over `Γ = ℤ²`, `gᵢ` the standard basis and
`χⱼ(gᵢ) = 2^(aᵢⱼ)` (AS (5.1), p. 37); its braiding is the DJ braiding of `U_q(sl₃)` at `q = 2`. -/
def cartanRealizationA2 : CartanRealization A2 (Multiplicative ℤ × Multiplicative ℤ) ℚ where
  g := ![(Multiplicative.ofAdd 1, 1), (1, Multiplicative.ofAdd 1)]
  χ := chiA2
  realization := by
    intro i j; fin_cases i <;> fin_cases j <;> ext <;>
      norm_num [chiA2, A2, two, MonoidHom.coprod_apply]

/-- The braiding matrix of `cartanRealizationA2` is `(4, 1/2; 1/2, 4) = (2^(aᵢⱼ))`. -/
theorem braidingMatrix_cartanRealizationA2 :
    cartanRealizationA2.braidingMatrix = !![4, 1/2; 1/2, 4] := by
  ext i j; fin_cases i <;> fin_cases j <;>
    norm_num [CartanRealization.braidingMatrix, cartanRealizationA2, chiA2, A2, two,
      MonoidHom.coprod_apply]

/-- The power form `qᵢⱼ = v^(dᵢaᵢⱼ)` with `aᵢᵢ = 2` and `dᵢaᵢⱼ = dⱼaⱼᵢ` gives `qᵢⱼqⱼᵢ = qᵢᵢ^aᵢⱼ`. -/
theorem mul_eq_zpow_of_eq_zpow {ι k : Type*} [Field k] {q : Matrix ι ι k} {a : Matrix ι ι ℤ}
    {d : ι → ℕ} {v : kˣ} (hdiag : ∀ i, a i i = 2) (hs : ∀ i j, d i * a i j = d j * a j i)
    (hq : ∀ i j, q i j = ↑(v ^ (d i * a i j))) (i j : ι) : q i j * q j i = q i i ^ a i j := by
  rw [hq i j, hq j i, hq i i, hdiag, ← Units.val_mul, ← _root_.zpow_add, ← hs i j,
    ← Units.val_zpow_eq_zpow_val, ← _root_.zpow_mul]
  congr 2
  ring

/-- A rational number `> 1` has infinite order. -/
theorem orderOf_eq_zero_of_one_lt {x : ℚ} (hx : 1 < x) : orderOf x = 0 :=
  orderOf_eq_zero_iff'.2 fun _ hn h => (one_lt_pow₀ hx hn.ne').ne' h

/-- The braiding `qᵢⱼ = 2^(dᵢaᵢⱼ)` of `U_q(so₅)` at `q = 2` (`B₂`, `d = (1, 2)`),
`(4, 1/4; 1/4, 16)`, is of DJ type. -/
theorem isDrinfeldJimboType_B2 :
    (!![4, 1/4; 1/4, 16] : Matrix (Fin 2) (Fin 2) ℚ).IsDrinfeldJimboType B2 := by
  have hdiag : ∀ i, B2 i i = 2 := by decide
  have hs : ∀ i j, ((![1, 2] : Fin 2 → ℕ) i : ℤ) * B2 i j = (![1, 2] j : ℕ) * B2 j i := by decide
  have hq : ∀ i j, (!![4, 1/4; 1/4, 16] : Matrix (Fin 2) (Fin 2) ℚ) i j =
      ↑(two ^ (((![1, 2] : Fin 2 → ℕ) i : ℤ) * B2 i j)) := by
    intro i j; fin_cases i <;> fin_cases j <;> norm_num [B2, two]
  refine ⟨⟨?_, hdiag, ?_, ?_, mul_eq_zpow_of_eq_zpow hdiag hs hq⟩, ![1, 2], two, by decide, hs,
    two_not_isOfFinOrder, hq⟩
  · intro i; fin_cases i <;> norm_num
  · intro i j h; fin_cases i <;> fin_cases j <;> first | exact absurd rfl h | decide
  · intro i j _; exact Or.inl (orderOf_eq_zero_of_one_lt (by fin_cases i <;> norm_num))

/-- The braiding `2^(aᵢⱼ)` of `U_q(sl₃)` at `q = 2`, `(4, 1/2; 1/2, 4)`, is of DJ type. -/
theorem isDrinfeldJimboType_A2 :
    (!![4, 1/2; 1/2, 4] : Matrix (Fin 2) (Fin 2) ℚ).IsDrinfeldJimboType A2 := by
  have hdiag : ∀ i, A2 i i = 2 := by decide
  have hs : ∀ i j, (((fun _ => 1) : Fin 2 → ℕ) i : ℤ) * A2 i j =
      (((fun _ => 1) : Fin 2 → ℕ) j : ℤ) * A2 j i := by decide
  have hq : ∀ i j, (!![4, 1/2; 1/2, 4] : Matrix (Fin 2) (Fin 2) ℚ) i j =
      ↑(two ^ ((((fun _ => 1) : Fin 2 → ℕ) i : ℤ) * A2 i j)) := by
    intro i j; fin_cases i <;> fin_cases j <;> norm_num [A2, two]
  refine ⟨⟨?_, hdiag, ?_, ?_, mul_eq_zpow_of_eq_zpow hdiag hs hq⟩, fun _ => 1, two,
    fun _ => one_pos, hs, two_not_isOfFinOrder, hq⟩
  · intro i; fin_cases i <;> norm_num
  · intro i j h; fin_cases i <;> fin_cases j <;> first | exact absurd rfl h | decide
  · intro i j _; exact Or.inl (orderOf_eq_zero_of_one_lt (by fin_cases i <;> norm_num))

/-- The braiding `(4) = (2^2)` of `U_q(sl₂)` at `q = 2` is of DJ type. -/
theorem isDrinfeldJimboType_sl2 :
    (!![4] : Matrix (Fin 1) (Fin 1) ℚ).IsDrinfeldJimboType !![2] := by
  have hdiag : ∀ i, (!![2] : Matrix (Fin 1) (Fin 1) ℤ) i i = 2 := by decide
  have hs : ∀ i j, (((fun _ => 1) : Fin 1 → ℕ) i : ℤ) * (!![2] : Matrix (Fin 1) (Fin 1) ℤ) i j =
      (((fun _ => 1) : Fin 1 → ℕ) j : ℤ) * (!![2] : Matrix (Fin 1) (Fin 1) ℤ) j i := by decide
  have hq : ∀ i j, (!![4] : Matrix (Fin 1) (Fin 1) ℚ) i j =
      ↑(two ^ ((((fun _ => 1) : Fin 1 → ℕ) i : ℤ) * (!![2] : Matrix (Fin 1) (Fin 1) ℤ) i j)) := by
    intro i j; fin_cases i; fin_cases j; norm_num [two]
  refine ⟨⟨?_, hdiag, fun i j h => absurd (Subsingleton.elim i j) h,
    fun i j h => absurd (Subsingleton.elim i j) h, mul_eq_zpow_of_eq_zpow hdiag hs hq⟩,
    fun _ => 1, two, fun _ => one_pos, hs, two_not_isOfFinOrder, hq⟩
  intro i; fin_cases i; norm_num

/-- `q₁₁ = 1` is not of DJ type: Cartan type requires `q₁₁ ≠ 1`. -/
theorem not_isDrinfeldJimboType_one :
    ¬(!![1] : Matrix (Fin 1) (Fin 1) ℚ).IsDrinfeldJimboType !![2] := by
  rintro ⟨h, -⟩
  exact h.diag_ne_one 0 (by simp)

/-- `(32) = (2^5)` with `a = (5)` has the power form (`d = 1`, `v = 2` of infinite order) but is
not of DJ type: `a` is not a Cartan matrix of `q` (`a₁₁ ≠ 2`). -/
theorem not_isDrinfeldJimboType_five :
    ¬(!![32] : Matrix (Fin 1) (Fin 1) ℚ).IsDrinfeldJimboType !![5] := by
  rintro ⟨h, -⟩
  have := h.diag 0
  simp at this

/-- `(4, 1/2; 1/4, 16) = 2^(dᵢaᵢⱼ)` for `A₂` with the non-symmetrizing `d = (1, 2)` is not of DJ
type: `dᵢaᵢⱼ = dⱼaⱼᵢ` forces `d₁ = d₂`, hence `q₁₁ = q₂₂`. -/
theorem not_isDrinfeldJimboType_A2_unsymmetrized :
    ¬(!![4, 1/2; 1/4, 16] : Matrix (Fin 2) (Fin 2) ℚ).IsDrinfeldJimboType A2 := by
  rintro ⟨-, d, v, -, hs, -, hq⟩
  have hd : d 0 = d 1 := by simpa [A2] using hs 0 1
  have h0 : (4 : ℚ) = ((v ^ ((d 0 : ℤ) * 2) : ℚˣ) : ℚ) := by simpa [A2] using hq 0 0
  have h1 : (16 : ℚ) = ((v ^ ((d 1 : ℤ) * 2) : ℚˣ) : ℚ) := by simpa [A2] using hq 1 1
  rw [← hd, ← h0] at h1
  norm_num at h1

/-- A braiding of DJ type is of Cartan type: `qᵢⱼqⱼᵢ = qᵢᵢ^aᵢⱼ`. -/
theorem IsDrinfeldJimboType.mul_eq_zpow {ι k : Type*} [Field k] {q : Matrix ι ι k}
    {a : Matrix ι ι ℤ} (h : q.IsDrinfeldJimboType a) (i j : ι) :
    q i j * q j i = q i i ^ a i j :=
  h.1.mul_eq_zpow i j

/-- `orderOf 4 = 2` in `𝔽₅`. -/
theorem orderOf_four : orderOf (4 : ZMod 5) = 2 := orderOf_eq_prime (by decide) (by decide)

/-- `(4, 3; 3, 4) = 2^(aᵢⱼ)` over `𝔽₅` for `A₂`, at the fourth root of unity `2`, is of FL type
(`q₁₁ = -1` of order `2 > 1 = -a₁₂`). -/
theorem isFrobeniusLusztigType_A2 :
    (!![4, 3; 3, 4] : Matrix (Fin 2) (Fin 2) (ZMod 5)).IsFrobeniusLusztigType A2 := by
  have hdiag : ∀ i, A2 i i = 2 := by decide
  have hs : ∀ i j, (((fun _ => 1) : Fin 2 → ℕ) i : ℤ) * A2 i j =
      (((fun _ => 1) : Fin 2 → ℕ) j : ℤ) * A2 j i := by decide
  have hq : ∀ i j, (!![4, 3; 3, 4] : Matrix (Fin 2) (Fin 2) (ZMod 5)) i j =
      ↑(v5 ^ ((((fun _ => 1) : Fin 2 → ℕ) i : ℤ) * A2 i j)) := by
    intro i j; fin_cases i <;> fin_cases j <;> decide
  refine ⟨⟨by decide, hdiag, ?_, ?_, mul_eq_zpow_of_eq_zpow hdiag hs hq⟩, fun _ => 1, v5,
    fun _ => one_pos, hs, isOfFinOrder_of_finite _, hq⟩
  · intro i j h; fin_cases i <;> fin_cases j <;> first | exact absurd rfl h | decide
  · intro i j h
    fin_cases i <;> fin_cases j <;> first | exact absurd rfl h | simp [A2, orderOf_four]

/-- `(4)` over `ℚ` (`sl₂` at `q = 2`) is not of FL type: no root of unity `v ∈ ℚ` has
`v^(2d) = 4`. -/
theorem not_isFrobeniusLusztigType_four :
    ¬(!![4] : Matrix (Fin 1) (Fin 1) ℚ).IsFrobeniusLusztigType !![2] := by
  rintro ⟨-, d, v, -, -, hv, hq⟩
  obtain ⟨n, hn, hvn⟩ := isOfFinOrder_iff_pow_eq_one.1 hv
  have h : (4 : ℚ) = ((v ^ ((d 0 : ℤ) * 2) : ℚˣ) : ℚ) := by simpa using hq 0 0
  have h4 : (4 : ℚ) ^ n = 1 := by
    rw [h, ← Units.val_pow_eq_pow_val, ← zpow_natCast, ← _root_.zpow_mul,
      mul_comm ((d 0 : ℤ) * 2), _root_.zpow_mul, zpow_natCast, hvn, _root_.one_zpow, Units.val_one]
  have := one_lt_pow₀ (by norm_num : (1 : ℚ) < 4) hn.ne'
  linarith

/-- `(1) = (-1)^(2·1)` is not of FL type: Cartan type requires `q₁₁ ≠ 1`. -/
theorem not_isFrobeniusLusztigType_one :
    ¬(!![1] : Matrix (Fin 1) (Fin 1) ℚ).IsFrobeniusLusztigType !![2] := by
  rintro ⟨h, -⟩
  exact h.diag_ne_one 0 (by simp)

/-- `(4, 2; 2, 4) = 2^(dᵢaᵢⱼ)` over `𝔽₅` for `G₂`, `d = (1, 3)`, meets every clause of FL type but
`-a₁₂ = 3 < ord(q₁₁) = 2`, so it is not of FL type. -/
theorem not_isFrobeniusLusztigType_G2 :
    ¬(!![4, 2; 2, 4] : Matrix (Fin 2) (Fin 2) (ZMod 5)).IsFrobeniusLusztigType G2 := by
  rintro ⟨h, -⟩
  have := h.neg_lt_orderOf 0 1 (by decide)
  simp [G2, orderOf_four] at this

/-- The `A₂` matrix `(4, 3; 3, 4)` over `𝔽₅` is locally of FL type. -/
theorem isLocallyFrobeniusLusztigType_A2 :
    (!![4, 3; 3, 4] : Matrix (Fin 2) (Fin 2) (ZMod 5)).IsLocallyFrobeniusLusztigType A2 := by
  refine ⟨isFrobeniusLusztigType_A2.1, fun i j hij => ?_⟩
  fin_cases i <;> fin_cases j
  all_goals first
    | exact absurd rfl hij
    | (convert isFrobeniusLusztigType_A2 using 1 <;> decide)

/-- `(1)` with `a = (2)` is not locally of FL type: with one index there are no `2 × 2`
submatrices, but Cartan type still requires `q₁₁ ≠ 1`. -/
theorem not_isLocallyFrobeniusLusztigType_one :
    ¬(!![1] : Matrix (Fin 1) (Fin 1) ℚ).IsLocallyFrobeniusLusztigType !![2] := by
  rintro ⟨h, -⟩
  exact h.diag_ne_one 0 (by simp)

section Bracket

variable {k A : Type*} [Field k] [Ring A] [Algebra k A]

/-- `[x₁, x₂]_c = x₁x₂ − q₁₂ x₂x₁` for every matrix `(qᵢⱼ)` (AS (1.20) with
`c(x₁ ⊗ x₂) = q₁₂ x₂ ⊗ x₁`). -/
theorem braidedBracket_of_mul_of (q : Matrix (Fin 2) (Fin 2) k) (x : Fin 2 → A) :
    (FreeMagma.of 0 * FreeMagma.of 1 : FreeMagma (Fin 2)).braidedBracket q x =
      x 0 * x 1 - q 0 1 • (x 1 * x 0) := by
  simp (config := { decide := true }) [FreeMagma.braidedBracket,
    FreeMagma.degree, diagonalChar, Pi.single_apply]

/-- `[[x₁, x₂]_c, x₂]_c = [x₁, x₂]_c x₂ − q₁₂q₂₂ x₂ [x₁, x₂]_c`: the bicharacter is evaluated on
the degree `α₁ + α₂` of the inner bracket. -/
theorem braidedBracket_nested (q : Matrix (Fin 2) (Fin 2) k) (x : Fin 2 → A) :
    (FreeMagma.of 0 * FreeMagma.of 1 * FreeMagma.of 1 : FreeMagma (Fin 2)).braidedBracket q x =
      (x 0 * x 1 - q 0 1 • (x 1 * x 0)) * x 1 -
        (q 0 1 * q 1 1) • (x 1 * (x 0 * x 1 - q 0 1 • (x 1 * x 0))) := by
  simp (config := { decide := true }) [FreeMagma.braidedBracket,
    FreeMagma.degree, diagonalChar, Fin.prod_univ_two, Pi.single_apply]

/-- For the flip (`qᵢⱼ = 1`), `[xᵢ, xⱼ]_c` is Mathlib's ring commutator `⁅xᵢ, xⱼ⁆`. -/
theorem braidedBracket_one {ι : Type*} [Fintype ι] [DecidableEq ι] (x : ι → A) (i j : ι) :
    (FreeMagma.of i * FreeMagma.of j).braidedBracket (of fun _ _ => (1 : k)) x = ⁅x i, x j⁆ := by
  simp [FreeMagma.braidedBracket, diagonalChar, Ring.lie_def]

/-- Algebra maps commute with iterated braided commutators. -/
theorem map_braidedBracket {ι B : Type*} [Fintype ι] [DecidableEq ι] [Ring B] [Algebra k B]
    (φ : A →ₐ[k] B) (q : Matrix ι ι k) (x : ι → A) (w : FreeMagma ι) :
    φ (w.braidedBracket q x) = w.braidedBracket q (φ ∘ x) := by
  induction w with
  | ih1 i => rfl
  | ih2 u w hu hw => simp [FreeMagma.braidedBracket, hu, hw]

/-- Iterated braided commutators of zeros vanish. -/
theorem braidedBracket_eq_zero {ι : Type*} [Fintype ι] [DecidableEq ι] (q : Matrix ι ι k)
    (x : ι → A) (hx : ∀ i, x i = 0) (w : FreeMagma ι) : w.braidedBracket q x = 0 := by
  induction w with
  | ih1 i => exact hx i
  | ih2 u w hu hw => simp [FreeMagma.braidedBracket, hu, hw]

end Bracket

/-- Reuse check: `diagonalChar` is the bicharacter `Matrix.bicharacter` of the arithmetic root
systems module, `χ(β, γ) = ∏ⱼ ∏ₗ qⱼₗ^(βⱼγₗ)`, on `ℕ^ι ⊆ ℤ^ι`. -/
theorem diagonalChar_eq_bicharacter {ι k : Type*} [Fintype ι] [Field k] (u : Matrix ι ι kˣ)
    (β γ : ι → ℕ) :
    (u.map Units.val).diagonalChar β γ =
      ((u.bicharacter (fun i => β i) fun i => γ i : kˣ) : k) := by
  simp only [diagonalChar, bicharacter, Units.coe_prod, map_apply]
  refine Finset.prod_congr rfl fun i _ => Finset.prod_congr rfl fun j _ => ?_
  rw [← Nat.cast_mul, zpow_natCast, Units.val_pow_eq_pow_val]

/-- The roots of `A₂` in simple-root coordinates: `α₁, α₂, α₁ + α₂` and their negatives. -/
def rootZ : Fin 6 → Fin 2 → ℤ := ![![1, 0], ![0, 1], ![1, 1], ![-1, 0], ![0, -1], ![-1, -1]]

/-- The coroots of `A₂`, `α^∨ = (aᵢⱼ)α`, as coefficient vectors of linear forms. -/
def corootZ : Fin 6 → Fin 2 → ℤ := ![![2, -1], ![-1, 2], ![1, 1], ![-2, 1], ![1, -2], ![-1, -1]]

/-- The reflection `s_α` of `A₂` as a permutation of `Fin 6`. -/
def reflA2 : Fin 6 → Fin 6 → Fin 6 :=
  ![![3, 2, 1, 0, 5, 4], ![2, 4, 0, 5, 1, 3], ![4, 3, 5, 1, 0, 2],
    ![3, 2, 1, 0, 5, 4], ![2, 4, 0, 5, 1, 3], ![4, 3, 5, 1, 0, 2]]

/-- The pairing `⟨αⱼ, αᵢ^∨⟩` of `A₂`. -/
def pairZ (j i : Fin 6) : ℤ := corootZ i 0 * rootZ j 0 + corootZ i 1 * rootZ j 1

theorem rootZ_injective : ∀ i j, (∀ l, rootZ i l = rootZ j l) → i = j := by decide
theorem corootZ_injective : ∀ i j, (∀ l, corootZ i l = corootZ j l) → i = j := by decide
theorem pairZ_self : ∀ i, pairZ i i = 2 := by decide
theorem reflA2_root : ∀ i j l, rootZ j l - pairZ j i * rootZ i l = rootZ (reflA2 i j) l := by
  decide
theorem reflA2_coroot :
    ∀ i j l, corootZ j l - pairZ i j * corootZ i l = corootZ (reflA2 i j) l := by
  decide
theorem reflA2_involutive : ∀ i j, reflA2 i (reflA2 i j) = j := by decide

/-- The linear form `x ↦ c₁x₁ + c₂x₂`. -/
def form (c : Fin 2 → ℤ) : Module.Dual ℚ (Fin 2 → ℚ) where
  toFun x := c 0 * x 0 + c 1 * x 1
  map_add' x y := by simp only [Pi.add_apply]; ring
  map_smul' r x := by simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]; ring

@[simp] theorem form_apply (c : Fin 2 → ℤ) (x : Fin 2 → ℚ) :
    form c x = c 0 * x 0 + c 1 * x 1 := rfl

/-- The roots of `A₂` in `ℚ²`. -/
def rootA2 (j : Fin 6) : Fin 2 → ℚ := fun l => rootZ j l

theorem form_rootA2 (i j : Fin 6) : form (corootZ i) (rootA2 j) = pairZ j i := by
  simp [rootA2, pairZ]

/-- The root system of type `A₂` in `ℚ²` (simple-root coordinates), with coroots in its dual. -/
def rootPairingA2 : RootPairing (Fin 6) ℚ (Fin 2 → ℚ) (Module.Dual ℚ (Fin 2 → ℚ)) where
  toLinearMap := Module.Dual.eval ℚ (Fin 2 → ℚ)
  root := ⟨rootA2, fun i j h => rootZ_injective i j fun l => by
    have h' := congrFun h l
    unfold rootA2 at h'
    exact_mod_cast h'⟩
  coroot := ⟨fun j => form (corootZ j), fun i j h => corootZ_injective i j fun l => by
    have h0 := LinearMap.congr_fun h (Pi.single l 1)
    fin_cases l <;> simpa using h0⟩
  root_coroot_two i := by
    change form (corootZ i) (rootA2 i) = 2
    rw [form_rootA2, pairZ_self]; norm_num
  reflectionPerm i := ⟨reflA2 i, reflA2 i, reflA2_involutive i, reflA2_involutive i⟩
  reflectionPerm_root i j := by
    ext l
    change (rootZ j l : ℚ) - form (corootZ i) (rootA2 j) * rootZ i l = rootZ (reflA2 i j) l
    rw [form_rootA2]
    exact_mod_cast reflA2_root i j l
  reflectionPerm_coroot i j := by
    refine LinearMap.ext fun x => ?_
    change form (corootZ j) x - form (corootZ j) (rootA2 i) * form (corootZ i) x =
      form (corootZ (reflA2 i j)) x
    rw [form_rootA2]
    simp only [form_apply]
    rw [← reflA2_coroot i j 0, ← reflA2_coroot i j 1]
    push_cast
    ring

@[simp] theorem rootPairingA2_root (j : Fin 6) : rootPairingA2.root j = rootA2 j := rfl

@[simp] theorem rootPairingA2_coroot (j : Fin 6) : rootPairingA2.coroot j = form (corootZ j) := rfl

@[simp] theorem rootA2_apply (j : Fin 6) (l : Fin 2) : rootA2 j l = rootZ j l := rfl

theorem rootPairingA2_pairing (i j : Fin 6) : rootPairingA2.pairing i j = pairZ i j :=
  form_rootA2 j i

/-- Two vectors of `ℚ²` with non-zero determinant are linearly independent. -/
theorem linearIndependent_of_det {u v : Fin 2 → ℚ} (h : u 0 * v 1 - u 1 * v 0 ≠ 0) :
    LinearIndependent ℚ ![u, v] := by
  rw [LinearIndependent.pair_iff]
  intro s t hst
  have h0 := congrFun hst 0
  have h1 := congrFun hst 1
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at h0 h1
  have hs : s * (u 0 * v 1 - u 1 * v 0) = 0 := by linear_combination v 1 * h0 - v 0 * h1
  have ht : t * (u 0 * v 1 - u 1 * v 0) = 0 := by linear_combination u 0 * h1 - u 1 * h0
  exact ⟨(mul_eq_zero.1 hs).resolve_right h, (mul_eq_zero.1 ht).resolve_right h⟩

theorem rootZ_reduced : ∀ i j, rootZ i 0 * rootZ j 1 - rootZ i 1 * rootZ j 0 ≠ 0 ∨
    (∀ l, rootZ i l = rootZ j l) ∨ ∀ l, rootZ i l = -rootZ j l := by decide

instance : rootPairingA2.IsRootSystem where
  span_root_eq_top := by
    refine Submodule.eq_top_iff'.2 fun x => ?_
    have hx : x = x 0 • rootPairingA2.root 0 + x 1 • rootPairingA2.root 1 := by
      ext l; fin_cases l <;> simp [rootZ]
    rw [hx]
    exact add_mem (Submodule.smul_mem _ _ (Submodule.subset_span ⟨0, rfl⟩))
      (Submodule.smul_mem _ _ (Submodule.subset_span ⟨1, rfl⟩))
  span_coroot_eq_top := by
    refine Submodule.eq_top_iff'.2 fun f => ?_
    have hf : f = (f (Pi.single 0 1) / 3) • (rootPairingA2.coroot 0 + rootPairingA2.coroot 2) +
        (f (Pi.single 1 1) / 3) • (rootPairingA2.coroot 1 + rootPairingA2.coroot 2) := by
      refine LinearMap.ext fun x => ?_
      have hx : x = x 0 • Pi.single 0 1 + x 1 • Pi.single 1 1 := by
        ext l; fin_cases l <;> simp
      conv_lhs => rw [hx]
      simp [corootZ]
      ring
    rw [hf]
    have hm : ∀ j, rootPairingA2.coroot j ∈ Submodule.span ℚ (Set.range rootPairingA2.coroot) :=
      fun j => Submodule.subset_span ⟨j, rfl⟩
    exact add_mem (Submodule.smul_mem _ _ (add_mem (hm 0) (hm 2)))
      (Submodule.smul_mem _ _ (add_mem (hm 1) (hm 2)))

instance : rootPairingA2.IsCrystallographic :=
  ⟨fun i j => ⟨pairZ i j, by rw [rootPairingA2_pairing]; simp⟩⟩

instance : rootPairingA2.IsReduced := by
  refine ⟨fun i j h => ?_⟩
  rcases rootZ_reduced i j with hd | he | hn
  · refine absurd (linearIndependent_of_det ?_) h
    simp only [rootPairingA2_root, rootA2_apply]
    exact_mod_cast hd
  · exact Or.inl (funext fun l => by simp [he l])
  · exact Or.inr (funext fun l => by simp [hn l])

theorem rootPairingA2_pairingIn (i j : Fin 6) : rootPairingA2.pairingIn ℤ i j = pairZ i j := by
  have h := rootPairingA2.algebraMap_pairingIn ℤ i j
  rw [rootPairingA2_pairing, algebraMap_int_eq, eq_intCast] at h
  exact_mod_cast h

theorem root_two_A2 : rootPairingA2.root 2 = rootPairingA2.root 0 + rootPairingA2.root 1 := by
  ext l; fin_cases l <;> simp [rootZ]

theorem root_three_A2 : rootPairingA2.root 3 = rootPairingA2.root 1 - rootPairingA2.root 2 := by
  ext l; fin_cases l <;> simp [rootZ]

theorem root_four_A2 : rootPairingA2.root 4 = rootPairingA2.root 0 - rootPairingA2.root 2 := by
  ext l; fin_cases l <;> simp [rootZ]

theorem root_five_A2 : rootPairingA2.root 5 = rootPairingA2.root 3 - rootPairingA2.root 1 := by
  ext l; fin_cases l <;> simp [rootZ]

theorem coroot_two_A2 :
    rootPairingA2.coroot 2 = rootPairingA2.coroot 0 + rootPairingA2.coroot 1 := by
  refine LinearMap.ext fun x => ?_; simp [corootZ]; ring

theorem coroot_three_A2 : -rootPairingA2.coroot 3 = rootPairingA2.coroot 0 :=
  LinearMap.ext fun x => by simp [corootZ]; ring

theorem coroot_four_A2 : -rootPairingA2.coroot 4 = rootPairingA2.coroot 1 :=
  LinearMap.ext fun x => by simp [corootZ]; ring

theorem coroot_five_A2 : -rootPairingA2.coroot 5 = rootPairingA2.coroot 2 :=
  LinearMap.ext fun x => by simp [corootZ]; ring

/-- The base `{α₁, α₂}` of `rootPairingA2`. -/
def baseA2 : rootPairingA2.Base where
  support := {0, 1}
  linearIndepOn_root := by
    rw [Finset.coe_insert, Finset.coe_singleton, LinearIndepOn.pair_iff _ (by decide)]
    intro s t h
    have h0 := congrFun h 0
    have h1 := congrFun h 1
    simp [rootZ] at h0 h1
    exact ⟨h0, h1⟩
  linearIndepOn_coroot := by
    rw [Finset.coe_insert, Finset.coe_singleton, LinearIndepOn.pair_iff _ (by decide)]
    intro s t h
    have h0 := LinearMap.congr_fun h (Pi.single 0 1)
    have h1 := LinearMap.congr_fun h (Pi.single 1 1)
    simp [corootZ] at h0 h1
    constructor <;> linarith
  root_mem_or_neg_mem i := by
    have hm : ∀ j ∈ ({0, 1} : Finset (Fin 6)), rootPairingA2.root j ∈
        AddSubmonoid.closure (rootPairingA2.root '' ↑({0, 1} : Finset (Fin 6))) :=
      fun j hj => AddSubmonoid.subset_closure ⟨j, hj, rfl⟩
    fin_cases i
    · exact Or.inl (hm 0 (by decide))
    · exact Or.inl (hm 1 (by decide))
    · exact Or.inl (root_two_A2 ▸ add_mem (hm 0 (by decide)) (hm 1 (by decide)))
    · refine Or.inr ?_
      change -rootPairingA2.root 3 ∈ _
      rw [show -rootPairingA2.root 3 = rootPairingA2.root 0 by ext l; fin_cases l <;> simp [rootZ]]
      exact hm 0 (by decide)
    · refine Or.inr ?_
      change -rootPairingA2.root 4 ∈ _
      rw [show -rootPairingA2.root 4 = rootPairingA2.root 1 by ext l; fin_cases l <;> simp [rootZ]]
      exact hm 1 (by decide)
    · refine Or.inr ?_
      change -rootPairingA2.root 5 ∈ _
      rw [show -rootPairingA2.root 5 = rootPairingA2.root 2 by ext l; fin_cases l <;> simp [rootZ],
        root_two_A2]
      exact add_mem (hm 0 (by decide)) (hm 1 (by decide))
  coroot_mem_or_neg_mem i := by
    have hm : ∀ j ∈ ({0, 1} : Finset (Fin 6)), rootPairingA2.coroot j ∈
        AddSubmonoid.closure (rootPairingA2.coroot '' ↑({0, 1} : Finset (Fin 6))) :=
      fun j hj => AddSubmonoid.subset_closure ⟨j, hj, rfl⟩
    fin_cases i
    · exact Or.inl (hm 0 (by decide))
    · exact Or.inl (hm 1 (by decide))
    · exact Or.inl (coroot_two_A2 ▸ add_mem (hm 0 (by decide)) (hm 1 (by decide)))
    · exact Or.inr (coroot_three_A2 ▸ hm 0 (by decide))
    · exact Or.inr (coroot_four_A2 ▸ hm 1 (by decide))
    · refine Or.inr ?_
      change -rootPairingA2.coroot 5 ∈ _
      rw [coroot_five_A2, coroot_two_A2]
      exact add_mem (hm 0 (by decide)) (hm 1 (by decide))

/-- The positive roots of `baseA2` are `α₁`, `α₂`, `α₁ + α₂`. -/
theorem isPos_baseA2_iff (j : Fin 6) : baseA2.IsPos j ↔ j ∈ ({0, 1, 2} : Finset (Fin 6)) := by
  have h0 : baseA2.height 0 = 1 := RootPairing.Base.height_one_of_mem_support (by decide)
  have h1 : baseA2.height 1 = 1 := RootPairing.Base.height_one_of_mem_support (by decide)
  have h2 : baseA2.height 2 = 2 := by rw [baseA2.height_add root_two_A2, h0, h1]; rfl
  have h3 : baseA2.height 3 = -1 := by rw [baseA2.height_sub root_three_A2, h1, h2]; rfl
  have h4 : baseA2.height 4 = -1 := by rw [baseA2.height_sub root_four_A2, h0, h2]; rfl
  have h5 : baseA2.height 5 = -2 := by rw [baseA2.height_sub root_five_A2, h3, h1]; rfl
  rw [RootPairing.Base.IsPos]
  fin_cases j <;> simp [h0, h1, h2, h3, h4, h5]

/-- `A₂` has three positive roots. -/
theorem card_isPos_baseA2 : Nat.card {j // baseA2.IsPos j} = 3 := by
  rw [Nat.card_congr (Equiv.subtypeEquivRight isPos_baseA2_iff), Nat.card_eq_finsetCard]
  rfl

/-- The identification of the base `{α₁, α₂}` of `rootPairingA2` with `Fin 2`. -/
def eA2 : baseA2.support ≃ Fin 2 where
  toFun x := if x.1 = 0 then 0 else 1
  invFun i := ⟨![0, 1] i, by fin_cases i <;> decide⟩
  left_inv := by
    rintro ⟨x, hx⟩
    have : x = 0 ∨ x = 1 := by simpa [baseA2] using hx
    rcases this with rfl | rfl <;> rfl
  right_inv i := by fin_cases i <;> rfl

/-- The Cartan matrix of `baseA2` is `A₂` (`aᵢⱼ = ⟨αⱼ, αᵢ^∨⟩`). -/
theorem cartanMatrix_baseA2 (i j : Fin 2) :
    baseA2.cartanMatrix (eA2.symm j) (eA2.symm i) = A2 i j := by
  change rootPairingA2.pairingIn ℤ (eA2.symm j : Fin 6) (eA2.symm i) = A2 i j
  rw [rootPairingA2_pairingIn]
  fin_cases i <;> fin_cases j <;> decide

/-- The coordinates of the roots of `A₂` (`0` on the negative roots). -/
def coordA2 : Fin 6 → Fin 2 → ℕ :=
  ![Pi.single 0 1, Pi.single 1 1, Pi.single 0 1 + Pi.single 1 1, 0, 0, 0]

/-- The words `x₁`, `x₂`, `[x₁, x₂]_c` (`x₁` on the negative roots). -/
def wordA2 : Fin 6 → FreeMagma (Fin 2) := ![.of 0, .of 1, .of 0 * .of 1, .of 0, .of 0, .of 0]

theorem eA2_symm_zero : ((eA2.symm 0 : baseA2.support) : Fin 6) = 0 := rfl

theorem eA2_symm_one : ((eA2.symm 1 : baseA2.support) : Fin 6) = 1 := rfl

/-- A positive root of `baseA2` is `0`, `1` or `2`. -/
theorem eq_of_isPos_baseA2 {j : Fin 6} (hj : baseA2.IsPos j) : j = 0 ∨ j = 1 ∨ j = 2 := by
  simpa using (isPos_baseA2_iff j).1 hj

/-- The representation `x₁ ↦ E₁₂`, `x₂ ↦ E₂₃` of `T(ℚ²)` on `ℚ³`. -/
noncomputable def reprA2 : TensorAlgebra ℚ (Fin 2 → ℚ) →ₐ[ℚ] Matrix (Fin 3) (Fin 3) ℚ :=
  TensorAlgebra.lift ℚ ((Pi.basisFun ℚ (Fin 2)).constr ℚ ![single 0 1 1, single 1 2 1])

/-- `reprA2` on the generators: `x₁ ↦ E₁₂`, `x₂ ↦ E₂₃`. -/
theorem reprA2_comp_ι : (⇑reprA2 ∘ fun i => TensorAlgebra.ι ℚ (Pi.basisFun ℚ (Fin 2) i)) =
    ![single 0 1 1, single 1 2 1] :=
  funext fun _ => by simp only [Function.comp_apply, reprA2, TensorAlgebra.lift_ι_apply,
    Module.Basis.constr_basis]

/-- `x₁ ↦ E₁₂`, `x₂ ↦ E₂₃` factors through `B̂(V)` of `A₂` for every `q`: both quantum Serre
elements `[x₁, [x₁, x₂]_c]_c` and `[x₂, [x₂, x₁]_c]_c` go to `0`. -/
noncomputable def reprSerreA2 (q : Matrix (Fin 2) (Fin 2) ℚ) :
    QuantumSerreAlgebra q A2 (Pi.basisFun ℚ (Fin 2)) →ₐ[ℚ] Matrix (Fin 3) (Fin 3) ℚ :=
  RingQuot.liftAlgHom ℚ ⟨reprA2, by
    rintro u v ⟨rfl, i, j, hij, rfl⟩
    rw [map_zero, map_braidedBracket, reprA2_comp_ι]
    fin_cases i <;> fin_cases j
    all_goals first
      | exact absurd rfl hij
      | simp [A2, ← FreeMagma.mul_eq, FreeMagma.braidedBracket]⟩

/-- In `B̂(V)` of `A₂`, for every `q`, the words `x₁`, `x₂`, `[x₁, x₂]_c` of `wordA2` are non-zero:
under `x₁ ↦ E₁₂`, `x₂ ↦ E₂₃` they go to `E₁₂`, `E₂₃`, `E₁₃`. -/
theorem wordA2_ne_zero (q : Matrix (Fin 2) (Fin 2) ℚ) (j : Fin 6) :
    RingQuot.mkAlgHom ℚ _ ((wordA2 j).braidedBracket q fun i =>
      TensorAlgebra.ι ℚ (Pi.basisFun ℚ (Fin 2) i)) ≠
        (0 : QuantumSerreAlgebra q A2 (Pi.basisFun ℚ (Fin 2))) := by
  intro h
  have key := congrArg (reprSerreA2 q) h
  rw [reprSerreA2, RingQuot.liftAlgHom_mkAlgHom_apply, map_zero, map_braidedBracket,
    reprA2_comp_ι] at key
  fin_cases j <;> first
    | simpa [wordA2, FreeMagma.braidedBracket] using congrFun (congrFun key 0) 1
    | simpa [wordA2, FreeMagma.braidedBracket] using congrFun (congrFun key 1) 2
    | simpa [wordA2, ← FreeMagma.mul_eq, FreeMagma.braidedBracket, Matrix.mul_apply,
        Fin.sum_univ_three, Matrix.single_apply] using congrFun (congrFun key 0) 2

/-- Genuine data: Lusztig's root vectors for `U_q(sl₃)` at `q = 2` (DJ braiding `2^(aᵢⱼ)`,
AS p. 35), for `ω₀ = s₁s₂s₁`: `Φ⁺ = {α₁, α₂, α₁ + α₂}` with words `x₁`, `x₂`, `[x₁, x₂]_c` and
scalars `1`. -/
def lusztigRootVectorsSl3 :
    LusztigRootVectors (!![4, 1/2; 1/2, 4] : Matrix (Fin 2) (Fin 2) ℚ) A2 baseA2 eA2 where
  cartanMatrix_eq := cartanMatrix_baseA2
  datum := .typeA 2
  datum_cartan := by decide
  parameter := two
  not_isOfFinOrder_parameter := two_not_isOfFinOrder
  braiding_eq i j := by
    have h : (CartanDatum.typeA 2).pairing i j = A2 i j := by
      fin_cases i <;> fin_cases j <;> decide
    rw [h]
    fin_cases i <;> fin_cases j <;> norm_num [A2, two]
  root α := coordA2 α.1
  root_eq_sum := by
    rintro ⟨j, hj⟩
    ext l
    simp only [Finset.sum_apply, Fin.sum_univ_two, eA2_symm_zero, eA2_symm_one,
      rootPairingA2_root, rootA2_apply, nsmul_eq_mul]
    rcases eq_of_isPos_baseA2 hj with rfl | rfl | rfl <;> fin_cases l <;> simp [coordA2, rootZ]
  longestWord := [0, 1, 0]
  isLongestWord := CartanDatum.isLongestWord_typeA_two
  word α := wordA2 α.1
  scalar _ := 1
  degree_word := by
    rintro ⟨j, hj⟩
    rcases eq_of_isPos_baseA2 hj with rfl | rfl | rfl <;>
      simp [wordA2, coordA2, ← FreeMagma.mul_eq, FreeMagma.degree]
  smul_braidedBracket_word := by
    obtain ⟨h0, h1, h2⟩ := CartanDatum.typeA2_wordRoot
    rintro ⟨j, hj⟩
    rcases eq_of_isPos_baseA2 hj with rfl | rfl | rfl
    · refine ⟨(0 : Fin 3), fun i => ?_, ?_⟩
      · rw [h0]; fin_cases i <;> simp [coordA2]
      · rw [VermaModuleB.typeATwo_posRootVector_zero]
        simp [wordA2, FreeMagma.braidedBracket]
    · refine ⟨(2 : Fin 3), fun i => ?_, ?_⟩
      · rw [h2]; fin_cases i <;> simp [coordA2]
      · rw [VermaModuleB.typeATwo_posRootVector_two two_pow_ne_one]
        simp [wordA2, FreeMagma.braidedBracket]
    · refine ⟨(1 : Fin 3), fun i => ?_, ?_⟩
      · rw [h1]; fin_cases i <;> simp [coordA2]
      · rw [Uq.posRootVector_typeA_two]
        change ((1 : ℚˣ) : ℚ) •
          (FreeMagma.of 0 * FreeMagma.of 1 : FreeMagma (Fin 2)).braidedBracket _ _ = _
        rw [braidedBracket_of_mul_of, Units.val_one, one_smul]
        simp [two]

/-- The index of any family of Lusztig root vectors for `A₂` is pinned: the coordinates of
`α ∈ Φ⁺` are those of `α₁`, `α₂`, `α₁ + α₂`. -/
theorem root_eq_coordA2 {k : Type*} [Field k] {q : Matrix (Fin 2) (Fin 2) k}
    (L : LusztigRootVectors q A2 baseA2 eA2) (α : {j // baseA2.IsPos j}) :
    L.root α = coordA2 α.1 := by
  obtain ⟨j, hj⟩ := α
  ext l
  have hl := congrFun (L.root_eq_sum ⟨j, hj⟩) l
  simp only [Finset.sum_apply, Fin.sum_univ_two, eA2_symm_zero, eA2_symm_one,
    rootPairingA2_root, rootA2_apply, nsmul_eq_mul] at hl
  rcases eq_of_isPos_baseA2 hj with rfl | rfl | rfl <;> fin_cases l <;>
    simp [coordA2, rootZ] at hl ⊢ <;> exact_mod_cast hl.symm

/-- `A₂` has three positive roots, `α₁ + α₂` among them. -/
theorem lusztigRootVectors_A2_index {k : Type*} [Field k] {q : Matrix (Fin 2) (Fin 2) k}
    (L : LusztigRootVectors q A2 baseA2 eA2) :
    Nat.card {j // baseA2.IsPos j} = 3 ∧ ∃ α, L.root α = Pi.single 0 1 + Pi.single 1 1 :=
  ⟨card_isPos_baseA2, ⟨⟨2, (isPos_baseA2_iff 2).2 (by decide)⟩, root_eq_coordA2 L _⟩⟩

/-- `2α₁` is not a positive root of `A₂`: no Lusztig root vector has degree `2α₁`. -/
theorem root_ne_two_A2 {k : Type*} [Field k] {q : Matrix (Fin 2) (Fin 2) k}
    (L : LusztigRootVectors q A2 baseA2 eA2) (α : {j // baseA2.IsPos j}) :
    L.root α ≠ Pi.single 0 2 := by
  rw [root_eq_coordA2]
  obtain ⟨j, hj⟩ := α
  intro h
  have h0 := congrFun h 0
  rcases eq_of_isPos_baseA2 hj with rfl | rfl | rfl <;> simp [coordA2] at h0

/-- Lusztig's root vectors for `sl₃` at `q = 2`: `Φ⁺ = {α₁, α₂, α₁ + α₂}` with words `x₁`, `x₂`,
`[x₁, x₂]_c`. -/
theorem lusztigRootVectors_sl3 : ∃ L : LusztigRootVectors
    (!![4, 1/2; 1/2, 4] : Matrix (Fin 2) (Fin 2) ℚ) A2 baseA2 eA2,
    (∀ α, L.word α = wordA2 α.1) ∧ ∀ α, L.root α = coordA2 α.1 :=
  ⟨lusztigRootVectorsSl3, fun _ => rfl, fun _ => rfl⟩

section RootVectors

variable {J F M N : Type*} [Finite J] [Field F] [CharZero F] [AddCommGroup M] [Module F M]
  [AddCommGroup N] [Module F N] {P : RootPairing J F M N} [P.IsRootSystem] [P.IsCrystallographic]
  [P.IsReduced]

/-- The root vector `x_α ∈ T(V)` of a Lusztig word `x₁x₂` is `x₁x₂ − q'₁₂ x₂x₁` for the general
braiding `q'`. -/
theorem tensorRootVector_of_word {k V : Type*} [Field k] [AddCommGroup V] [Module k V]
    {q₀ : Matrix (Fin 2) (Fin 2) k} {a : Matrix (Fin 2) (Fin 2) ℤ} {b : P.Base}
    {e : b.support ≃ Fin 2} (L : LusztigRootVectors q₀ a b e) (q : Matrix (Fin 2) (Fin 2) k)
    (x : Module.Basis (Fin 2) k V) (α : {j // b.IsPos j})
    (h : L.word α = FreeMagma.of 0 * FreeMagma.of 1) :
    L.tensorRootVector q x α = TensorAlgebra.ι k (x 0) * TensorAlgebra.ι k (x 1) -
      q 0 1 • (TensorAlgebra.ι k (x 1) * TensorAlgebra.ι k (x 0)) := by
  rw [LusztigRootVectors.tensorRootVector, h, braidedBracket_of_mul_of]

/-- The letter `x₁` cannot present the root `α₁ + α₂`: words have the degree of their root. -/
theorem word_ne_of_root {k : Type*} [Field k] {q : Matrix (Fin 2) (Fin 2) k}
    {a : Matrix (Fin 2) (Fin 2) ℤ} {b : P.Base} {e : b.support ≃ Fin 2}
    (L : LusztigRootVectors q a b e) (α : {j // b.IsPos j})
    (h : L.root α = Pi.single 0 1 + Pi.single 1 1) : L.word α ≠ FreeMagma.of 0 := by
  intro hw
  have := congrFun (L.degree_word α) 1
  rw [hw, h] at this
  simp (config := { decide := true }) at this

/-- There are no Lusztig root vectors over `q₁₁ = 1`, which is not of DJ type. -/
theorem isEmpty_lusztigRootVectors_one (b : P.Base) (e : b.support ≃ Fin 1) :
    IsEmpty (LusztigRootVectors (!![1] : Matrix (Fin 1) (Fin 1) ℚ) !![2] b e) :=
  ⟨fun L => not_isDrinfeldJimboType_one L.isDrinfeldJimboType⟩

/-- A root vector presented by the letter `xᵢ` is the non-zero multiple `scalar α · Xᵢ` of `Xᵢ`. -/
theorem vector_of_word_of {k A : Type*} [Field k] [Ring A] [Algebra k A]
    {q : Matrix (Fin 2) (Fin 2) k} {a : Matrix (Fin 2) (Fin 2) ℤ} {b : P.Base}
    {e : b.support ≃ Fin 2} (L : LusztigRootVectors q a b e) (X : Fin 2 → A)
    (α : {j // b.IsPos j}) (i : Fin 2) (h : L.word α = .of i) :
    L.vector X α = (L.scalar α : k) • X i := by
  simp [LusztigRootVectors.vector, h, FreeMagma.braidedBracket]

end RootVectors

/-- In `B̂(V)` for `A₁ × A₁` with the flip (`B̂(V) = ℚ[x₁, x₂]`), `x₂ ≠ 0`: the Serre exponent is
`1 − a₁₂ = 1`, so the relation is `x₁x₂ = x₂x₁` and not `x₂ = 0`. -/
theorem quantumSerreAlgebra_ι_ne_zero :
    RingQuot.mkAlgHom ℚ _ (TensorAlgebra.ι ℚ (Pi.basisFun ℚ (Fin 2) 1)) ≠
      (0 : QuantumSerreAlgebra (of fun _ _ => (1 : ℚ)) A1A1 (Pi.basisFun ℚ (Fin 2))) := by
  let φ : TensorAlgebra ℚ (Fin 2 → ℚ) →ₐ[ℚ] ℚ :=
    TensorAlgebra.lift ℚ ((Pi.basisFun ℚ (Fin 2)).constr ℚ fun _ => (1 : ℚ))
  have hφ : ∀ i, φ (TensorAlgebra.ι ℚ (Pi.basisFun ℚ (Fin 2) i)) = 1 := fun i => by
    simp only [φ, TensorAlgebra.lift_ι_apply, Module.Basis.constr_basis]
  have hφ' : ∀ i : Fin 2, φ (TensorAlgebra.ι ℚ (Pi.single i 1)) = 1 := fun i => by
    rw [← Pi.basisFun_apply]; exact hφ i
  intro h
  have key := congrArg (RingQuot.liftAlgHom ℚ ⟨φ, ?_⟩) h
  · rw [RingQuot.liftAlgHom_mkAlgHom_apply, map_zero, hφ] at key
    exact one_ne_zero key
  rintro u v ⟨rfl, i, j, hij, rfl⟩
  rw [map_zero, map_braidedBracket]
  fin_cases i <;> fin_cases j
  all_goals first
    | exact absurd rfl hij
    | simp [A1A1, ← FreeMagma.mul_eq, FreeMagma.braidedBracket, diagonalChar, hφ']

/-- `K(V) = k` when every `χ(α, α)` has infinite order (the DJ case): all `N_α = 0`. -/
theorem rootPowerSubalgebra_eq_bot {ι k V J F M N : Type*} [Fintype ι] [DecidableEq ι] [Field k]
    [AddCommGroup V] [Module k V] [Finite J] [Field F] [CharZero F] [AddCommGroup M] [Module F M]
    [AddCommGroup N] [Module F N] {P : RootPairing J F M N} [P.IsRootSystem]
    [P.IsCrystallographic] [P.IsReduced] {b : P.Base} {e : b.support ≃ ι} {q₀ : Matrix ι ι k}
    {a : Matrix ι ι ℤ} (L : LusztigRootVectors q₀ a b e) (q : Matrix ι ι k)
    (x : Module.Basis ι k V) (h : ∀ α, orderOf (q.diagonalChar (L.root α) (L.root α)) = 0) :
    QuantumSerreAlgebra.rootPowerSubalgebra L q x = ⊥ := by
  refine eq_bot_iff.2 (Algebra.adjoin_le ?_)
  rintro _ ⟨α, rfl⟩
  simp only [h α, pow_zero]
  exact one_mem (⊥ : Subalgebra k _)

/-- For `sl₃` with `q₁₁ = -1`: `N_{α₁} = ord(-1) = 2` and `x₁² ∈ K(V)`. -/
theorem sq_mem_rootPowerSubalgebra_A2 :
    RingQuot.mkAlgHom ℚ _ (TensorAlgebra.ι ℚ (Pi.basisFun ℚ (Fin 2) 0)) ^ 2 ∈
      QuantumSerreAlgebra.rootPowerSubalgebra lusztigRootVectorsSl3 !![-1, 1; 1, 1]
        (Pi.basisFun ℚ (Fin 2)) := by
  have h2 : orderOf (-1 : ℚ) = 2 := orderOf_eq_prime (by norm_num) (by norm_num)
  have hN : (!![-1, 1; 1, 1] : Matrix (Fin 2) (Fin 2) ℚ).diagonalChar (coordA2 0) (coordA2 0) =
      -1 := by
    simp [diagonalChar, coordA2, Fin.prod_univ_two]
  refine Algebra.subset_adjoin ⟨⟨0, (isPos_baseA2_iff 0).2 (by decide)⟩, ?_⟩
  show RingQuot.mkAlgHom ℚ _ (TensorAlgebra.ι ℚ (Pi.basisFun ℚ (Fin 2) 0)) ^ orderOf
    ((!![-1, 1; 1, 1] : Matrix (Fin 2) (Fin 2) ℚ).diagonalChar (coordA2 0) (coordA2 0)) = _
  rw [hN, h2]

theorem sl2_det_pos (s : Finset (Fin 1)) : 0 < (sl2.submatrix ((↑) : s → Fin 1) (↑)).det := by
  rw [sl2, submatrix_diagonal _ _ Subtype.val_injective, det_diagonal]
  exact Finset.prod_pos fun _ _ => by norm_num

/-- `Γ = ℤ`, `g = t`, `χ(t) = 2`, `λ = 0` is a positive datum for `sl₂` (`χ(g) = 2`,
`1 ≠ 2 > 0`). -/
theorem positiveDatum_sl2 : ∃ D : PositiveDatum sl2 (Multiplicative ℤ) ℚ,
    D.g = ![Multiplicative.ofAdd 1] ∧ D.χ = ![zpowersHom ℚˣ two] :=
  ⟨{ g := ![Multiplicative.ofAdd 1]
     χ := ![zpowersHom ℚˣ two]
     realization := by intro i j; fin_cases i; fin_cases j; ext; norm_num [sl2, two]
     free := Module.Free.of_equiv (AddEquiv.additiveMultiplicative ℤ).toIntLinearEquiv.symm
     finite := Module.Finite.equiv (AddEquiv.additiveMultiplicative ℤ).toIntLinearEquiv.symm
     cartan := ⟨fun _ => by simp [sl2], fun i j h => absurd (Subsingleton.elim i j) h,
       fun i j => by fin_cases i; fin_cases j; exact Iff.rfl⟩
     cartan_det_pos := sl2_det_pos
     ne_one := fun i => by
       fin_cases i; intro h; have := congrArg Units.val h; norm_num [two] at this
     pos := fun i => by fin_cases i; norm_num [two]
     linking := fun _ _ => 0
     linking_eq_zero := fun _ _ _ => rfl }, rfl, rfl⟩

/-- `χ(g) = -1` (the FL regime `q = -1`) is not a positive datum: `χ(g) > 0` fails. -/
theorem not_positiveDatum_neg_one : ¬∃ D : PositiveDatum sl2 (Multiplicative ℤ) ℚ,
    D.g 0 = Multiplicative.ofAdd 1 ∧ D.χ 0 = zpowersHom ℚˣ (-1) := by
  rintro ⟨D, hg, hχ⟩
  have := D.pos 0
  rw [hg, hχ] at this
  norm_num at this

/-- `χ = 1` is not a positive datum: `χ(g) ≠ 1` fails. -/
theorem not_positiveDatum_trivial :
    ¬∃ D : PositiveDatum sl2 (Multiplicative ℤ) ℚ, D.χ 0 = 1 := by
  rintro ⟨D, hχ⟩
  exact D.ne_one 0 (by rw [hχ]; rfl)

/-- `4 ∈ ℚˣ`. -/
def four : ℚˣ := Units.mk0 4 (by norm_num)

/-- The character `m ↦ 4^(m₁ + m₂)` of `ℤ²`. -/
def chiA1A1 : Multiplicative ℤ × Multiplicative ℤ →* ℚˣ :=
  (zpowersHom ℚˣ four).coprod (zpowersHom ℚˣ four)

theorem A1A1_eq_diagonal : A1A1 = diagonal fun _ => 2 := by
  ext i j; fin_cases i <;> fin_cases j <;> rfl

theorem A1A1_det_pos (s : Finset (Fin 2)) :
    0 < (A1A1.submatrix ((↑) : s → Fin 2) (↑)).det := by
  rw [A1A1_eq_diagonal, submatrix_diagonal _ _ Subtype.val_injective, det_diagonal]
  exact Finset.prod_pos fun _ _ => by norm_num

/-- The two nodes of `A₁ × A₁` are not linked in its Dynkin diagram. -/
theorem not_reachable_A1A1 :
    ¬(SimpleGraph.fromRel fun i j : Fin 2 => A1A1 i j ≠ 0).Reachable 0 1 := by
  have h : (SimpleGraph.fromRel fun i j : Fin 2 => A1A1 i j ≠ 0) = ⊥ := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [A1A1]
  rw [h, SimpleGraph.reachable_bot]; decide

/-- Genuine data: the positive datum of type `A₁ × A₁` over `Γ = ℤ²` with `gᵢ` the basis,
`χ₁ = 4^(m₁ + m₂)`, `χ₂ = χ₁⁻¹` (so `χ₁(g₁) = 4`, `χ₂(g₂) = 1/4`) and the non-zero linking
`λ₁₂ = 1`, allowed as `1 ≁ 2`, `g₁g₂ ≠ 1`, `χ₁χ₂ = ε` (AS Definition 5.15). -/
def positiveDatumA1A1 : PositiveDatum A1A1 (Multiplicative ℤ × Multiplicative ℤ) ℚ where
  g := ![(Multiplicative.ofAdd 1, 1), (1, Multiplicative.ofAdd 1)]
  χ := ![chiA1A1, chiA1A1⁻¹]
  realization := by
    intro i j; fin_cases i <;> fin_cases j <;> ext <;>
      norm_num [chiA1A1, A1A1, four, MonoidHom.coprod_apply]
  free := Module.Free.of_equiv ((AddEquiv.additiveMultiplicative ℤ).prodCongr
    (AddEquiv.additiveMultiplicative ℤ)).toIntLinearEquiv.symm
  finite := Module.Finite.equiv ((AddEquiv.additiveMultiplicative ℤ).prodCongr
    (AddEquiv.additiveMultiplicative ℤ)).toIntLinearEquiv.symm
  cartan := ⟨fun i => by fin_cases i <;> rfl,
    fun i j h => by fin_cases i <;> fin_cases j <;> simp_all [A1A1],
    fun i j => by fin_cases i <;> fin_cases j <;> simp [A1A1]⟩
  cartan_det_pos := A1A1_det_pos
  ne_one := fun i => by
    fin_cases i <;> intro h <;> have := congrArg Units.val h <;>
      norm_num [chiA1A1, four, MonoidHom.coprod_apply] at this
  pos := fun i => by fin_cases i <;> norm_num [chiA1A1, four, MonoidHom.coprod_apply]
  linking := fun i j => if i < j then 1 else 0
  linking_eq_zero := fun i j h => by
    fin_cases i <;> fin_cases j
    all_goals first
      | rfl
      | exact absurd ⟨by decide, not_reachable_A1A1, by decide, mul_inv_cancel chiA1A1⟩ h

/-- The linking datum of `positiveDatumA1A1` is non-zero: `λ₁₂ = 1`. -/
theorem positiveDatumA1A1_linking : positiveDatumA1A1.linking 0 1 = 1 := rfl

/-- The linking datum vanishes on the diagonal (it lives on `i < j`). -/
theorem linking_self {θ : ℕ} {a : Matrix (Fin θ) (Fin θ) ℤ} {Γ k : Type*} [CommGroup Γ] [Field k]
    [PartialOrder k] [IsStrictOrderedRing k] (D : PositiveDatum a Γ k) (i : Fin θ) :
    D.linking i i = 0 :=
  D.linking_eq_zero i i fun h => lt_irrefl i h.1

/-- `χᵢ(gᵢ)` is not a root of unity: if `x > 0`, `x ≠ 1` and `xⁿ = 1` with `n > 0`, then
`0 = xⁿ - 1 = (x - 1)(1 + x + ⋯ + xⁿ⁻¹)` with the second factor `> 0`. -/
theorem not_isOfFinOrder_χ_g {θ : ℕ} {a : Matrix (Fin θ) (Fin θ) ℤ} {Γ k : Type*} [CommGroup Γ]
    [Field k] [PartialOrder k] [IsStrictOrderedRing k] (D : PositiveDatum a Γ k) (i : Fin θ) :
    ¬IsOfFinOrder (D.χ i (D.g i)) := by
  intro h
  obtain ⟨n, hn, hx⟩ := isOfFinOrder_iff_pow_eq_one.1 h
  have hx' : (D.χ i (D.g i) : k) ^ n = 1 := by
    rw [← Units.val_pow_eq_pow_val, hx, Units.val_one]
  have hne : (D.χ i (D.g i) : k) ≠ 1 := fun h1 => D.ne_one i (Units.val_eq_one.1 h1)
  have hsum : (∑ m ∈ Finset.range n, (D.χ i (D.g i) : k) ^ m) * ((D.χ i (D.g i) : k) - 1) = 0 := by
    rw [geom_sum_mul, hx', sub_self]
  have hpos : 0 < ∑ m ∈ Finset.range n, (D.χ i (D.g i) : k) ^ m :=
    Finset.sum_pos (fun m _ => pow_pos (D.pos i) m) (Finset.nonempty_range_iff.2 hn.ne')
  exact hne (sub_eq_zero.1 ((mul_eq_zero.1 hsum).resolve_left hpos.ne'))

section Enveloping

variable {θ : ℕ} {a : Matrix (Fin θ) (Fin θ) ℤ} {Γ k : Type*} [CommGroup Γ] [Field k]
  [PartialOrder k] [IsStrictOrderedRing k]

/-- `U(D) ≠ 0`: the counit `aᵢ ↦ 0`, `h ↦ 1` respects every relation, in particular
`aᵢaⱼ − χⱼ(gᵢ)aⱼaᵢ = λᵢⱼ(1 − gᵢgⱼ)`. -/
theorem enveloping_one_ne_zero (D : PositiveDatum a Γ k) : (1 : D.Enveloping) ≠ 0 := by
  let φ : FreeAlgebra k (Fin θ ⊕ Γ) →ₐ[k] k := FreeAlgebra.lift k (Sum.elim 0 1)
  have key : ∀ ⦃u v⦄, D.Rel u v → φ u = φ v := by
    intro u v h
    simp only [PositiveDatum.Rel] at h
    rcases h with ⟨rfl, rfl⟩ | ⟨g, g', rfl, rfl⟩ | ⟨g, i, rfl, rfl⟩ | ⟨i, j, -, -, rfl, rfl⟩ |
      ⟨i, j, -, -, rfl, rfl⟩
    · simp [φ]
    · simp [φ]
    · simp [φ]
    · rw [map_zero, map_braidedBracket]
      exact braidedBracket_eq_zero _ _ (fun _ => by simp [φ]) _
    · simp [φ]
  intro h
  have := congrArg (RingQuot.liftAlgHom k ⟨φ, key⟩) h
  simp at this

/-- The group-likes `h ∈ Γ` are units of `U(D)` with inverse `h⁻¹` (the relations
`h_l^+ h_l^- = 1`). -/
theorem isUnit_groupLike (D : PositiveDatum a Γ k) (g : Γ) :
    IsUnit (RingQuot.mkAlgHom k D.Rel (FreeAlgebra.ι k (Sum.inr g))) := by
  have hmul : ∀ g g' : Γ, RingQuot.mkAlgHom k D.Rel (FreeAlgebra.ι k (Sum.inr g)) *
      RingQuot.mkAlgHom k D.Rel (FreeAlgebra.ι k (Sum.inr g')) =
        RingQuot.mkAlgHom k D.Rel (FreeAlgebra.ι k (Sum.inr (g * g'))) := fun g g' => by
    rw [← map_mul]; exact RingQuot.mkAlgHom_rel k (Or.inr (Or.inl ⟨g, g', rfl, rfl⟩))
  have hone : RingQuot.mkAlgHom k D.Rel (FreeAlgebra.ι k (Sum.inr (1 : Γ))) = 1 := by
    rw [← map_one (RingQuot.mkAlgHom k D.Rel)]; exact RingQuot.mkAlgHom_rel k (Or.inl ⟨rfl, rfl⟩)
  exact ⟨⟨_, RingQuot.mkAlgHom k D.Rel (FreeAlgebra.ι k (Sum.inr g⁻¹)),
    by rw [hmul, mul_inv_cancel, hone], by rw [hmul, inv_mul_cancel, hone]⟩, rfl⟩

end Enveloping

end NicholsCartanTypeSanity

/-! ### Lusztig's root vectors -/

namespace ComplementaryLemmas

open Matrix QuantumGroup CartanDatum NicholsCartanTypeSanity RationalRootPairing
open LusztigFree (vParameter)
open Published3.QuantumGroup.IteratedQCommutatorSanity

section General

variable {ι k J F M N : Type*} [Fintype ι] [DecidableEq ι] [Field k] [Finite J] [Field F]
  [CharZero F] [AddCommGroup M] [Module F M] [AddCommGroup N] [Module F N]
  {P : RootPairing J F M N} [P.IsRootSystem] [P.IsCrystallographic] [P.IsReduced] {b : P.Base}

/-- The parameter `v` has no power equal to `1`. -/
theorem parameter_pow_ne_one {e : b.support ≃ ι} {q : Matrix ι ι k} {a : Matrix ι ι ℤ}
    (L : LusztigRootVectors q a b e) (n : ℕ) (hn : n ≠ 0) : L.parameter ^ n ≠ 1 := fun h =>
  L.not_isOfFinOrder_parameter (isOfFinOrder_iff_pow_eq_one.2 ⟨n, Nat.pos_of_ne_zero hn, h⟩)

/-- The value `[word α]_c` in `B̂(V)` is non-zero: `B̂(V)` maps to `U_v(𝔤)` with `xᵢ ↦ Eᵢ`, and
`[word α]_c` to a non-zero multiple of Lusztig's root vector. -/
theorem _root_.LusztigRootVectors.word_ne_zero {e : b.support ≃ ι} {q : Matrix ι ι k}
    {a : Matrix ι ι ℤ} (L : LusztigRootVectors q a b e) (α : {j // b.IsPos j}) :
    RingQuot.mkAlgHom k _ ((L.word α).braidedBracket q fun i =>
        TensorAlgebra.ι k (Pi.basisFun k ι i)) ≠
      (0 : QuantumSerreAlgebra q a (Pi.basisFun k ι)) := by
  intro h0
  obtain ⟨r, -, h⟩ := L.smul_braidedBracket_word α
  have hC := IsLongestWord.isFiniteType _ L.isLongestWord
  have hq := parameter_pow_ne_one L
  let E := Uq.E k L.parameter (RootDatum.rootLattice L.datum)
  let φ := TensorAlgebra.lift k ((Pi.basisFun k ι).constr k E)
  have hφ : (⇑φ ∘ fun i => TensorAlgebra.ι k (Pi.basisFun k ι i)) = E := funext fun i => by
    simp only [φ, Function.comp_apply, TensorAlgebra.lift_ι_apply, Module.Basis.constr_basis]
  have hb (i j : ι) : q i j = (((L.parameter ^ L.datum.d i) ^ L.datum.cartan i j : kˣ) : k) := by
    rw [L.braiding_eq, CartanDatum.pairing, _root_.zpow_mul, zpow_natCast]
  have key := congrArg (RingQuot.liftAlgHom k ⟨φ, ?_⟩) h0
  · rw [RingQuot.liftAlgHom_mkAlgHom_apply, map_zero, map_braidedBracket, hφ] at key
    rw [key, smul_zero, Uq.posRootVector, Uq.rootVectorE_eq_braidWord hC hq, eq_comm,
      map_eq_zero_iff _ (AlgEquiv.injective _)] at h
    exact Uq.pow_E_ne_zero _ _ 1 ((pow_one _).trans h)
  rintro u v ⟨rfl, i, j, hij, rfl⟩
  rw [map_zero, map_braidedBracket, hφ, braidedBracket_eq_iteratedQCommutator, hb, hb,
    L.datum.cartan_diag]
  refine (iteratedQCommutator_E_eq_zero_iff hC hq hij.symm _).2 ?_
  rw [L.datum_cartan]
  omega

/-- In type `B₂`, `α₁` the short simple root, `[[x₁, x₁]_c, x₂]_c` has the degree of the root
`2α₁ + α₂` but does not present its root vector: in the spin representation `E₁² = 0`, and the root
vector is not `0`. -/
theorem word_ne_typeB2 {e : b.support ≃ Fin 2} {q : Matrix (Fin 2) (Fin 2) k}
    (L : LusztigRootVectors q typeB2.cartan b e) (α : {j // b.IsPos j}) :
    L.word α ≠ .of 0 * .of 0 * .of 1 := by
  intro hw
  obtain ⟨r, hr, h⟩ := L.smul_braidedBracket_word α
  have hroot : L.datum.wordRoot L.longestWord r = Finsupp.single 0 2 + Finsupp.single 1 1 := by
    ext i
    rw [hr, ← L.degree_word, hw]
    fin_cases i <;> simp [FreeMagma.degree]
  have hE (i : Fin 2) := spinRepTypeB2_E L.datum L.datum_cartan (parameter_pow_ne_one L) i
  refine spinRepTypeB2_posRootVector_ne_zero L.datum L.datum_cartan (parameter_pow_ne_one L)
    (IsLongestWord.isFiniteType _ L.isLongestWord) _ r hroot ?_
  rw [← h, hw, map_smul, map_braidedBracket]
  simp [← FreeMagma.mul_eq, FreeMagma.braidedBracket, hE, B2Spin.E_mul_E_self]

end General

section Field

variable {K : Type*} [Field K] {q : Kˣ}

/-- The braiding matrix `q^(dᵢaᵢⱼ)` of `U_q(so₅)`. -/
def braidingB2 (q : Kˣ) : Matrix (Fin 2) (Fin 2) K :=
  of fun i j => ((q ^ typeB2.pairing i j : Kˣ) : K)

/-- The first row of `braidingB2`. -/
theorem braidingB2_zero (j : Fin 2) : braidingB2 q 0 j =
    (((q ^ typeB2.d 0) ^ typeB2.cartan 0 j : Kˣ) : K) := by
  rw [braidingB2, of_apply, CartanDatum.pairing, _root_.zpow_mul, zpow_natCast]

/-- The bracketings `x₂`, `x₁`, `[x₁, x₂]_c`, `[x₁, [x₁, x₂]_c]_c` of the positive roots of `b2Base`
(`x₁` on the negative roots). -/
def wordB2 : Fin 8 → FreeMagma (Fin 2) :=
  ![.of 1, .of 0, .of 0 * .of 1, .of 0 * (.of 0 * .of 1), .of 0, .of 0, .of 0, .of 0]

variable (σ : RatFunc ℚ →+* K) (hσ : Units.map (σ : RatFunc ℚ →* K) vParameter = q)

include hσ in
/-- The image of `v` in a field has no power equal to `1`. -/
theorem map_vParameter_pow_ne_one (n : ℕ) (hn : n ≠ 0) : q ^ n ≠ 1 := fun h => by
  rw [← hσ, ← map_pow, ← map_one (Units.map (σ : RatFunc ℚ →* K))] at h
  exact LusztigAlgebraB.inv_mk0_X_pow_ne_one n hn (Units.map_injective σ.injective h)

/-- Genuine data: Lusztig's root vectors for `U_q(so₅)` over a field that contains `ℚ(v)`, with `q`
the image of `v`, for `ω₀ = s₁s₂s₁s₂` and `α₁` the short simple root. The roots `α₁`, `2α₁ + α₂`,
`α₁ + α₂`, `α₂` have the words `x₁`, `[x₁, [x₁, x₂]_c]_c`, `[x₁, x₂]_c`, `x₂`, and the scalars `1`,
`1 / (q + q⁻¹)`, `1`, `1`. -/
noncomputable def lusztigRootVectorsB2 :
    LusztigRootVectors (braidingB2 q) typeB2.cartan b2Base equivB2 where
  cartanMatrix_eq := cartanMatrix_b2Base
  datum := typeB2
  datum_cartan := rfl
  parameter := q
  not_isOfFinOrder_parameter h := by
    obtain ⟨n, hn, h⟩ := isOfFinOrder_iff_pow_eq_one.1 h
    exact map_vParameter_pow_ne_one σ hσ n hn.ne' h
  braiding_eq _ _ := rfl
  root α := coordB2 α.1
  root_eq_sum α := b2_root_eq_sum α.2
  longestWord := [0, 1, 0, 1]
  isLongestWord := isLongestWord_typeB2
  word α := wordB2 α.1
  scalar α := if α.1 = 3 then
      (Units.mk0 _ (KBinomial.qFactorial_ne_zero (map_vParameter_pow_ne_one σ hσ) 2))⁻¹
    else 1
  degree_word := by
    rintro ⟨j, hj⟩
    rcases eq_of_isPos_b2Base hj with rfl | rfl | rfl | rfl <;>
    · ext i
      fin_cases i <;> simp [wordB2, coordB2, ← FreeMagma.mul_eq, FreeMagma.degree]
  smul_braidedBracket_word := by
    obtain ⟨h0, h1, h2, h3⟩ := typeB2_wordRoot
    have hC := IsLongestWord.isFiniteType _ isLongestWord_typeB2
    have hq := map_vParameter_pow_ne_one σ hσ
    rintro ⟨j, hj⟩
    rcases eq_of_isPos_b2Base hj with rfl | rfl | rfl | rfl
    · refine ⟨(3 : Fin 4), fun i => by rw [h3]; fin_cases i <;> simp [coordB2], ?_⟩
      rw [Uq.posRootVector_eq_E_of_ringHom σ hσ hC isLongestWord_typeB2.1 _ h3]
      exact one_smul _ _
    · refine ⟨(0 : Fin 4), fun i => by rw [h0]; fin_cases i <;> simp [coordB2], ?_⟩
      rw [Uq.posRootVector_eq_E_of_ringHom σ hσ hC isLongestWord_typeB2.1 _ h0]
      exact one_smul _ _
    · refine ⟨(2 : Fin 4), fun i => by rw [h2]; fin_cases i <;> simp [coordB2], ?_⟩
      rw [posRootVector_typeB2_two σ hσ hq]
      refine (one_smul _ _).trans ?_
      change (FreeMagma.of 0 * FreeMagma.of 1 : FreeMagma (Fin 2)).braidedBracket _ _ = _
      rw [braidedBracket_of_mul_of]
      rfl
    · refine ⟨(1 : Fin 4), fun i => by rw [h1]; fin_cases i <;> simp [coordB2], ?_⟩
      rw [Uq.posRootVector, Uq.rootVectorE_eq_braidWord hC hq]
      change (qFactorial q 2)⁻¹ •
        ((FreeMagma.of 0 * ·)^[2] (FreeMagma.of 1 : FreeMagma (Fin 2))).braidedBracket _ _ =
          Uq.braid _ _ hC hq 0 (Uq.E _ _ _ 1)
      have h10 : (1 : Fin 2) ≠ 0 := by decide
      have h01 : (-typeB2.cartan 0 1).toNat = 2 := by decide
      have hd : q ^ typeB2.d 0 = q := pow_one _
      rw [braidedBracket_eq_iteratedQCommutator, Uq.braid_E, Uq.braidE, if_neg h10, h01,
        Uq.stringE, braidingB2_zero, braidingB2_zero, typeB2.cartan_diag]
      simp only [hd]
      rfl

/-- The words of `lusztigRootVectorsB2`. -/
theorem lusztigRootVectorsB2_word (α : {j // b2Base.IsPos j}) :
    (lusztigRootVectorsB2 σ hσ).word α = wordB2 α.1 := rfl

end Field

/-! ### The subalgebra `K(V)` of type `B₂` at a cube root of unity

`K(V)` is built from the words that present Lusztig's root vectors.  In a three-dimensional
representation of `B̂(V)` its elements are scalars for every choice of such words, and the cube of the
bracket `[[x₁, x₁]_c, x₂]_c`, which is not a root vector, is no scalar. -/

namespace CubeRoot

theorem one_le_degree (w : FreeMagma (Fin 2)) : 1 ≤ w.degree 0 + w.degree 1 := by
  induction w with
  | ih1 i => fin_cases i <;> simp [FreeMagma.degree]
  | ih2 u v hu hv => simp only [FreeMagma.degree, Pi.add_apply]; omega

theorem eq_of_of_degree {w : FreeMagma (Fin 2)} (h : w.degree 0 + w.degree 1 = 1) :
    ∃ i, w = .of i := by
  induction w with
  | ih1 i => exact ⟨i, rfl⟩
  | ih2 u v =>
    have hu := one_le_degree u
    have hv := one_le_degree v
    simp only [FreeMagma.degree, Pi.add_apply] at h
    omega

theorem eq_mul_of_degree {w : FreeMagma (Fin 2)} (h : w.degree 0 + w.degree 1 = 2) :
    ∃ i j, w = .of i * .of j := by
  induction w with
  | ih1 i => fin_cases i <;> simp [FreeMagma.degree] at h
  | ih2 u v =>
    have hu := one_le_degree u
    have hv := one_le_degree v
    simp only [FreeMagma.degree, Pi.add_apply] at h
    obtain ⟨i, rfl⟩ := eq_of_of_degree (w := u) (by omega)
    obtain ⟨j, rfl⟩ := eq_of_of_degree (w := v) (by omega)
    exact ⟨i, j, rfl⟩

/-- A bracketing of degree `2α₁ + α₂` is one of six. -/
theorem eq_of_degree_two_one {w : FreeMagma (Fin 2)} (h0 : w.degree 0 = 2) (h1 : w.degree 1 = 1) :
    w = .of 0 * .of 0 * .of 1 ∨ w = .of 1 * (.of 0 * .of 0) ∨ w = .of 0 * .of 1 * .of 0 ∨
      w = .of 1 * .of 0 * .of 0 ∨ w = .of 0 * (.of 0 * .of 1) ∨ w = .of 0 * (.of 1 * .of 0) := by
  induction w with
  | ih1 i => fin_cases i <;> simp [FreeMagma.degree] at h0 h1
  | ih2 u v =>
    have hu := one_le_degree u
    have hv := one_le_degree v
    have h : u.degree 0 + u.degree 1 = 1 ∨ u.degree 0 + u.degree 1 = 2 := by
      simp only [FreeMagma.degree, Pi.add_apply] at h0 h1
      omega
    rcases h with h | h
    · obtain ⟨i, rfl⟩ := eq_of_of_degree h
      obtain ⟨j, l, rfl⟩ := eq_mul_of_degree (w := v) (by
        simp only [FreeMagma.degree, Pi.add_apply] at h0 h1 h
        omega)
      fin_cases i <;> fin_cases j <;> fin_cases l <;> simp [FreeMagma.degree] at h0 h1 ⊢
    · obtain ⟨i, j, rfl⟩ := eq_mul_of_degree h
      obtain ⟨l, rfl⟩ := eq_of_of_degree (w := v) (by
        simp only [FreeMagma.degree, Pi.add_apply] at h0 h1 h
        omega)
      fin_cases i <;> fin_cases j <;> fin_cases l <;> simp [FreeMagma.degree] at h0 h1 ⊢

section Field

variable {k : Type*} [Field k] {z : k}

/-- The braiding matrix `z^(dᵢaᵢⱼ)` of type `B₂` for a cube root of unity `z`. -/
def braidingCube (z : k) : Matrix (Fin 2) (Fin 2) k := !![z ^ 2, z; z, z]

theorem diagonalChar_braidingCube (β γ : Fin 2 → ℕ) : (braidingCube z).diagonalChar β γ =
    z ^ (2 * (β 0 * γ 0) + β 0 * γ 1 + (β 1 * γ 0 + β 1 * γ 1)) := by
  simp [diagonalChar, braidingCube, Fin.prod_univ_two, pow_add, pow_mul]

/-- Two matrices that satisfy the quantum Serre relations of `braidingCube z`. -/
def matrixCube (z : k) : Fin 2 → Matrix (Fin 3) (Fin 3) k :=
  ![!![0, 1, 0; 1, 0, 1; 0, -1, 0], !![1, 0, 0; 0, z, 0; 0, 0, z ^ 2]]

theorem braidedBracket_zero_one (hz : z ^ 2 + z + 1 = 0) :
    (FreeMagma.of 0 * .of 1 : FreeMagma (Fin 2)).braidedBracket (braidingCube z) (matrixCube z) =
      !![0, 0, 0; 2 + z, 0, 0; 0, 1 - z, 0] := by
  rw [braidedBracket_of_mul_of]
  ext a b
  fin_cases a <;> fin_cases b <;> simp [matrixCube, braidingCube] <;> grind

theorem braidedBracket_one_zero (hz : z ^ 2 + z + 1 = 0) :
    (FreeMagma.of 1 * .of 0 : FreeMagma (Fin 2)).braidedBracket (braidingCube z) (matrixCube z) =
      !![0, 2 + z, 0; 0, 0, z - 1; 0, 0, 0] := by
  rw [← FreeMagma.mul_eq, FreeMagma.braidedBracket, diagonalChar_braidingCube]
  ext a b
  fin_cases a <;> fin_cases b <;>
    simp [FreeMagma.braidedBracket, matrixCube, FreeMagma.degree] <;> grind

theorem commutator_zero_one (hz : z ^ 2 + z + 1 = 0) :
    (!![0, 0, 0; 2 + z, 0, 0; 0, 1 - z, 0] * matrixCube z 0 -
      matrixCube z 0 * !![0, 0, 0; 2 + z, 0, 0; 0, 1 - z, 0]) ^ 3 = (-3 - 6 * z) • 1 := by
  have h : !![0, 0, 0; 2 + z, 0, 0; 0, 1 - z, 0] * matrixCube z 0 -
      matrixCube z 0 * !![0, 0, 0; 2 + z, 0, 0; 0, 1 - z, 0] =
        !![-2 - z, 0, 0; 0, 1 + 2 * z, 0; 3, 0, 1 - z] := by
    ext a b
    fin_cases a <;> fin_cases b <;> simp [matrixCube] <;> ring
  rw [h]
  ext a b
  fin_cases a <;> fin_cases b <;> simp [pow_succ] <;> grind

theorem commutator_one_zero (hz : z ^ 2 + z + 1 = 0) :
    (!![0, 2 + z, 0; 0, 0, z - 1; 0, 0, 0] * matrixCube z 0 -
      matrixCube z 0 * !![0, 2 + z, 0; 0, 0, z - 1; 0, 0, 0]) ^ 3 = (3 + 6 * z) • 1 := by
  have h : !![0, 2 + z, 0; 0, 0, z - 1; 0, 0, 0] * matrixCube z 0 -
      matrixCube z 0 * !![0, 2 + z, 0; 0, 0, z - 1; 0, 0, 0] =
        !![2 + z, 0, 3; 0, -1 - 2 * z, 0; 0, 0, z - 1] := by
    ext a b
    fin_cases a <;> fin_cases b <;> simp [matrixCube] <;> ring
  rw [h]
  ext a b
  fin_cases a <;> fin_cases b <;> simp [pow_succ] <;> grind

theorem serre_matrixCube (hz : z ^ 2 + z + 1 = 0) {i j : Fin 2} (hij : i ≠ j) :
    ((FreeMagma.of i * ·)^[(1 - typeB2.cartan i j).toNat] (FreeMagma.of j)).braidedBracket
      (braidingCube z) (matrixCube z) = 0 := by
  have h01 : (1 - typeB2.cartan 0 1).toNat = 3 := by decide
  have h10 : (1 - typeB2.cartan 1 0).toNat = 2 := by decide
  have hz3 : z ^ 3 = 1 := by linear_combination (z - 1) * hz
  fin_cases i <;> fin_cases j
  · exact absurd rfl hij
  · change ((FreeMagma.of 0 * ·)^[(1 - typeB2.cartan 0 1).toNat]
      (FreeMagma.of 1)).braidedBracket (braidingCube z) (matrixCube z) = 0
    rw [h01]
    change (FreeMagma.of 0 * (.of 0 * (.of 0 * .of 1)) : FreeMagma (Fin 2)).braidedBracket
      (braidingCube z) (matrixCube z) = 0
    have h : (FreeMagma.of 0 * (.of 0 * .of 1) : FreeMagma (Fin 2)).braidedBracket
        (braidingCube z) (matrixCube z) = !![2 + z, 0, 0; 0, -1 - 2 * z, 0; -3, 0, z - 1] := by
      rw [← FreeMagma.mul_eq, FreeMagma.braidedBracket, braidedBracket_zero_one hz,
        diagonalChar_braidingCube]
      ext a b
      fin_cases a <;> fin_cases b <;>
        simp [FreeMagma.braidedBracket, matrixCube, FreeMagma.degree, hz3] <;> ring
    rw [← FreeMagma.mul_eq, FreeMagma.braidedBracket, h, diagonalChar_braidingCube]
    ext a b
    fin_cases a <;> fin_cases b <;>
      simp [FreeMagma.braidedBracket, matrixCube, FreeMagma.degree] <;> grind
  · change ((FreeMagma.of 1 * ·)^[(1 - typeB2.cartan 1 0).toNat]
      (FreeMagma.of 0)).braidedBracket (braidingCube z) (matrixCube z) = 0
    rw [h10]
    change (FreeMagma.of 1 * (.of 1 * .of 0) : FreeMagma (Fin 2)).braidedBracket
      (braidingCube z) (matrixCube z) = 0
    rw [← FreeMagma.mul_eq, FreeMagma.braidedBracket, braidedBracket_one_zero hz,
      diagonalChar_braidingCube]
    ext a b
    fin_cases a <;> fin_cases b <;>
      simp [FreeMagma.braidedBracket, matrixCube, FreeMagma.degree] <;> grind
  · exact absurd rfl hij

/-- The representation of `B̂(V)` by these matrices. -/
noncomputable def repCube (hz : z ^ 2 + z + 1 = 0) :
    QuantumSerreAlgebra (braidingCube z) typeB2.cartan (Pi.basisFun k (Fin 2)) →ₐ[k]
      Matrix (Fin 3) (Fin 3) k :=
  RingQuot.liftAlgHom k ⟨TensorAlgebra.lift k ((Pi.basisFun k (Fin 2)).constr k (matrixCube z)), by
    rintro u v ⟨rfl, i, j, hij, rfl⟩
    have h : (⇑(TensorAlgebra.lift k ((Pi.basisFun k (Fin 2)).constr k (matrixCube z))) ∘ fun i =>
        TensorAlgebra.ι k (Pi.basisFun k (Fin 2) i)) = matrixCube z := funext fun i => by
      simp only [Function.comp_apply, TensorAlgebra.lift_ι_apply, Module.Basis.constr_basis]
    rw [map_zero, map_braidedBracket, h, serre_matrixCube hz hij]⟩

theorem repCube_braidedBracket (hz : z ^ 2 + z + 1 = 0) (w : FreeMagma (Fin 2)) :
    repCube hz (RingQuot.mkAlgHom k _ (w.braidedBracket (braidingCube z) fun i =>
      TensorAlgebra.ι k (Pi.basisFun k (Fin 2) i))) =
        w.braidedBracket (braidingCube z) (matrixCube z) := by
  have h : (⇑(TensorAlgebra.lift k ((Pi.basisFun k (Fin 2)).constr k (matrixCube z))) ∘ fun i =>
      TensorAlgebra.ι k (Pi.basisFun k (Fin 2) i)) = matrixCube z := funext fun i => by
    simp only [Function.comp_apply, TensorAlgebra.lift_ι_apply, Module.Basis.constr_basis]
  rw [repCube, RingQuot.liftAlgHom_mkAlgHom_apply, map_braidedBracket, h]

variable {q₀ : Matrix (Fin 2) (Fin 2) k} (L : LusztigRootVectors q₀ typeB2.cartan b2Base equivB2)

/-- The coordinates of the roots of type `B₂`. -/
theorem root_eq_coordB2 (α : {j // b2Base.IsPos j}) : L.root α = coordB2 α.1 := by
  have h := (L.root_eq_sum α).symm.trans (b2_root_eq_sum α.2)
  have h0 : ((equivB2.symm 0 : b2Base.support) : Fin 8) = 1 := rfl
  have h1 : ((equivB2.symm 1 : b2Base.support) : Fin 8) = 0 := rfl
  rw [Fin.sum_univ_two, Fin.sum_univ_two, h0, h1] at h
  have e0 := congrFun h 0
  have e1 := congrFun h 1
  simp [AffineWeylRankTwo.b2_root] at e0 e1
  ext i
  fin_cases i
  · exact_mod_cast e1
  · exact_mod_cast e0

include L in
/-- A bracketing that begins with `[x₁, x₁]_c` or ends with it presents no root vector. -/
theorem word_mem_typeB2 (α : {j // b2Base.IsPos j}) (hα : α.1 = 3) :
    L.word α = .of 0 * .of 1 * .of 0 ∨ L.word α = .of 1 * .of 0 * .of 0 ∨
      L.word α = .of 0 * (.of 0 * .of 1) ∨ L.word α = .of 0 * (.of 1 * .of 0) := by
  have hd := (L.degree_word α).trans (root_eq_coordB2 L α)
  rw [hα] at hd
  rcases eq_of_degree_two_one (congrFun hd 0) (congrFun hd 1) with h | h | h
  · exact absurd h (word_ne_typeB2 L α)
  · exfalso
    obtain ⟨r, hr, h'⟩ := L.smul_braidedBracket_word α
    have hroot : L.datum.wordRoot L.longestWord r = Finsupp.single 0 2 + Finsupp.single 1 1 := by
      ext i
      rw [hr, root_eq_coordB2 L α, hα]
      fin_cases i <;> simp [coordB2]
    have hE (i : Fin 2) := spinRepTypeB2_E L.datum L.datum_cartan (parameter_pow_ne_one L) i
    refine spinRepTypeB2_posRootVector_ne_zero L.datum L.datum_cartan (parameter_pow_ne_one L)
      (IsLongestWord.isFiniteType _ L.isLongestWord) _ r hroot ?_
    rw [← h', h, map_smul, map_braidedBracket]
    simp [← FreeMagma.mul_eq, FreeMagma.braidedBracket, hE, B2Spin.E_mul_E_self]
  · exact h

/-- The powers of the root vectors in `K(V)` are cubes. -/
theorem orderOf_diagonalChar_braidingCube (hz : IsPrimitiveRoot z 3) (α : {j // b2Base.IsPos j}) :
    orderOf ((braidingCube z).diagonalChar (L.root α) (L.root α)) = 3 := by
  obtain ⟨j, hj⟩ := α
  rw [root_eq_coordB2, diagonalChar_braidingCube]
  have h (n : ℕ) (hn : ¬ 3 ∣ n) : orderOf (z ^ n) = 3 :=
    orderOf_eq_prime (by rw [← pow_mul, mul_comm, pow_mul, hz.pow_eq_one, one_pow])
      fun h => hn (hz.dvd_of_pow_eq_one n h)
  rcases eq_of_isPos_b2Base hj with rfl | rfl | rfl | rfl <;>
    exact h _ (by simp [coordB2])

theorem add_one_of_isPrimitiveRoot (hz : IsPrimitiveRoot z 3) : z ^ 2 + z + 1 = 0 := by
  have h := hz.geom_sum_eq_zero (by norm_num)
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, pow_zero, pow_one] at h
  linear_combination h

theorem mem_bot_of_eq_smul {M : Matrix (Fin 3) (Fin 3) k} {c : k} (h : M = c • 1) :
    M ∈ (⊥ : Subalgebra k (Matrix (Fin 3) (Fin 3) k)) := by
  rw [h]
  exact Subalgebra.smul_mem _ (one_mem _) c

/-- The letters and the brackets of two letters have scalar cubes. -/
theorem pow_three_mem_of_ne_three (hz : z ^ 2 + z + 1 = 0) {α : {j // b2Base.IsPos j}}
    (hα : α.1 ≠ 3) : (L.word α).braidedBracket (braidingCube z) (matrixCube z) ^ 3 ∈
      (⊥ : Subalgebra k (Matrix (Fin 3) (Fin 3) k)) := by
  have hd := (L.degree_word α).trans (root_eq_coordB2 L α)
  rcases eq_of_isPos_b2Base α.2 with h | h | h | h
  · rw [h] at hd
    obtain ⟨i, hi⟩ := eq_of_of_degree (w := L.word α) (by rw [hd]; rfl)
    rw [hi] at hd ⊢
    have hi1 : i = 1 := by
      have h1 := congrFun hd 1
      fin_cases i
      · simp [FreeMagma.degree, coordB2] at h1
      · rfl
    rw [hi1]
    refine mem_bot_of_eq_smul (c := 1) ?_
    ext a b
    fin_cases a <;> fin_cases b <;>
      simp [FreeMagma.braidedBracket, matrixCube, pow_succ] <;> grind
  · rw [h] at hd
    obtain ⟨i, hi⟩ := eq_of_of_degree (w := L.word α) (by rw [hd]; rfl)
    rw [hi] at hd ⊢
    have hi0 : i = 0 := by
      have h1 := congrFun hd 0
      fin_cases i
      · rfl
      · simp [FreeMagma.degree, coordB2] at h1
    rw [hi0]
    refine mem_bot_of_eq_smul (c := 0) ?_
    ext a b
    fin_cases a <;> fin_cases b <;> simp [FreeMagma.braidedBracket, matrixCube, pow_succ]
  · rw [h] at hd
    obtain ⟨i, j, hij⟩ := eq_mul_of_degree (w := L.word α) (by rw [hd]; rfl)
    have h0 := congrFun hd 0
    rw [hij] at h0 ⊢
    refine mem_bot_of_eq_smul (c := 0) ?_
    fin_cases i <;> fin_cases j
    · simp [FreeMagma.degree, coordB2] at h0
    · refine (congrArg (· ^ 3) (braidedBracket_zero_one hz)).trans ?_
      ext a b
      fin_cases a <;> fin_cases b <;> simp [pow_succ]
    · refine (congrArg (· ^ 3) (braidedBracket_one_zero hz)).trans ?_
      ext a b
      fin_cases a <;> fin_cases b <;> simp [pow_succ]
    · simp [FreeMagma.degree, coordB2] at h0
  · exact absurd h hα

theorem braidedBracket_mul_of_zero (hz : z ^ 2 + z + 1 = 0) {u : FreeMagma (Fin 2)}
    (h0 : u.degree 0 = 1) (h1 : u.degree 1 = 1) :
    (u * .of 0).braidedBracket (braidingCube z) (matrixCube z) =
        u.braidedBracket (braidingCube z) (matrixCube z) * matrixCube z 0 -
          matrixCube z 0 * u.braidedBracket (braidingCube z) (matrixCube z) ∧
      (.of 0 * u : FreeMagma (Fin 2)).braidedBracket (braidingCube z) (matrixCube z) =
        -(u.braidedBracket (braidingCube z) (matrixCube z) * matrixCube z 0 -
          matrixCube z 0 * u.braidedBracket (braidingCube z) (matrixCube z)) := by
  have hz3 : z ^ 3 = 1 := by linear_combination (z - 1) * hz
  constructor <;>
  · rw [← FreeMagma.mul_eq, FreeMagma.braidedBracket, diagonalChar_braidingCube, h0, h1]
    simp [FreeMagma.braidedBracket, FreeMagma.degree, hz3]

/-- The bracketings that present root vectors have scalar cubes. -/
theorem word_pow_three_mem (hz : z ^ 2 + z + 1 = 0) (α : {j // b2Base.IsPos j}) :
    (L.word α).braidedBracket (braidingCube z) (matrixCube z) ^ 3 ∈
      (⊥ : Subalgebra k (Matrix (Fin 3) (Fin 3) k)) := by
  by_cases hα : α.1 = 3
  · have h01 := braidedBracket_mul_of_zero hz (u := .of 0 * .of 1) (by simp [FreeMagma.degree])
      (by simp [FreeMagma.degree])
    have h10 := braidedBracket_mul_of_zero hz (u := .of 1 * .of 0) (by simp [FreeMagma.degree])
      (by simp [FreeMagma.degree])
    rw [braidedBracket_zero_one hz] at h01
    rw [braidedBracket_one_zero hz] at h10
    have c01 := mem_bot_of_eq_smul (commutator_zero_one hz)
    have c10 := mem_bot_of_eq_smul (commutator_one_zero hz)
    have hodd : Odd 3 := by decide
    rcases word_mem_typeB2 L α hα with h | h | h | h <;> rw [h]
    · rwa [h01.1]
    · rwa [h10.1]
    · rw [h01.2, hodd.neg_pow]
      exact neg_mem c01
    · rw [h10.2, hodd.neg_pow]
      exact neg_mem c10
  · exact pow_three_mem_of_ne_three L hz hα

/-- At a primitive cube root of unity the elements of `K(V)` of type `B₂` act on a
three-dimensional representation of `B̂(V)` by scalars, whatever words present the root vectors. -/
theorem rootPowerSubalgebra_le_comap (hz : IsPrimitiveRoot z 3) :
    QuantumSerreAlgebra.rootPowerSubalgebra L (braidingCube z) (Pi.basisFun k (Fin 2)) ≤
      (⊥ : Subalgebra k (Matrix (Fin 3) (Fin 3) k)).comap
        (repCube (add_one_of_isPrimitiveRoot hz)) := by
  refine Algebra.adjoin_le ?_
  rintro _ ⟨α, rfl⟩
  beta_reduce
  rw [SetLike.mem_coe, Subalgebra.mem_comap, orderOf_diagonalChar_braidingCube L hz, map_pow,
    LusztigRootVectors.tensorRootVector, repCube_braidedBracket]
  exact word_pow_three_mem L (add_one_of_isPrimitiveRoot hz) α

/-- At a primitive cube root of unity `K(V)` of type `B₂` does not contain the cube of
`[[x₁, x₁]_c, x₂]_c`, which is not a root vector, whatever words present the root vectors. -/
theorem pow_three_notMem_rootPowerSubalgebra (hz : IsPrimitiveRoot z 3) :
    RingQuot.mkAlgHom k _ ((.of 0 * .of 0 * .of 1 : FreeMagma (Fin 2)).braidedBracket
      (braidingCube z) fun i => TensorAlgebra.ι k (Pi.basisFun k (Fin 2) i)) ^ 3 ∉
        QuantumSerreAlgebra.rootPowerSubalgebra L (braidingCube z) (Pi.basisFun k (Fin 2)) := by
  intro h
  have h0 := add_one_of_isPrimitiveRoot hz
  have h1 := rootPowerSubalgebra_le_comap L hz h
  rw [Subalgebra.mem_comap, map_pow, repCube_braidedBracket, Algebra.mem_bot] at h1
  obtain ⟨c, hc⟩ := h1
  have hv : (.of 0 * .of 0 * .of 1 : FreeMagma (Fin 2)).braidedBracket (braidingCube z)
      (matrixCube z) = !![3 + 3 * z, 0, 0; 0, 0, 0; -3, 0, 3 * z] := by
    have h2 : (.of 0 * .of 0 : FreeMagma (Fin 2)).braidedBracket (braidingCube z) (matrixCube z) =
        (1 - z ^ 2) • (matrixCube z 0 * matrixCube z 0) := by
      rw [← FreeMagma.mul_eq, FreeMagma.braidedBracket, diagonalChar_braidingCube, sub_smul,
        one_smul]
      simp [FreeMagma.braidedBracket, FreeMagma.degree]
    rw [← FreeMagma.mul_eq, FreeMagma.braidedBracket, h2, diagonalChar_braidingCube]
    ext a b
    fin_cases a <;> fin_cases b <;>
      simp [FreeMagma.braidedBracket, FreeMagma.degree, matrixCube] <;> grind
  rw [hv] at hc
  have e0 := congrFun (congrFun hc 0) 0
  have e1 := congrFun (congrFun hc 1) 1
  have h3 : (3 : k) ≠ 0 := by exact_mod_cast hz.neZero'.out
  simp only [Matrix.algebraMap_matrix_apply, pow_succ] at e0 e1
  simp at e0 e1
  rw [e1] at e0
  have h4 : 3 * (1 + z) = 0 := by
    have := pow_eq_zero_iff (n := 3) (a := 3 * (1 + z)) (by norm_num)
    refine this.1 ?_
    linear_combination -e0
  have h5 : 1 + z = 0 := (mul_eq_zero.1 h4).resolve_left h3
  have h6 : z ^ 2 = 0 := by linear_combination h0 - h5
  exact hz.ne_zero (by norm_num) (pow_eq_zero_iff (by norm_num) |>.1 h6)

end Field

/-- The algebraic closure of `ℚ(v)` has Lusztig's root vectors of `U_v(so₅)` and a primitive cube root
of unity. -/
theorem exists_lusztigRootVectors_isPrimitiveRoot : ∃ q : (AlgebraicClosure (RatFunc ℚ))ˣ,
    Nonempty (LusztigRootVectors (braidingB2 q) typeB2.cartan b2Base equivB2) ∧
      ∃ z : AlgebraicClosure (RatFunc ℚ), IsPrimitiveRoot z 3 := by
  have : NeZero ((3 : ℕ) : AlgebraicClosure (RatFunc ℚ)) := ⟨by norm_num⟩
  exact ⟨_, ⟨lusztigRootVectorsB2 (algebraMap _ _) rfl⟩,
    HasEnoughRootsOfUnity.exists_primitiveRoot _ 3⟩

end CubeRoot

end ComplementaryLemmas
