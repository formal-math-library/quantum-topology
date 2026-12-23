import Canon.RingTheory.HopfAlgebra.QuantumSLTwo
import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots

universe u

namespace QuantumSLTwoBasis

open QuantumSLTwo

variable (k : Type u) [CommRing k]

/-- Indices of the normal monomials: `inl (i, j, l)` stands for `a^i b^j c^l`, and
`inr (j, l, m)` for `b^j c^l d^(m+1)`. -/
abbrev NormalWord : Type := (ℕ × ℕ × ℕ) ⊕ (ℕ × ℕ × ℕ)

/-- The normal monomial of `O_q[SL₂]` with a given index. -/
def monomial (q : kˣ) : NormalWord → QuantumSLTwo k q
  | .inl (i, j, l) => gen 0 0 ^ i * gen 0 1 ^ j * gen 1 0 ^ l
  | .inr (j, l, m) => gen 0 1 ^ j * gen 1 0 ^ l * gen 1 1 ^ (m + 1)

/-- The normal monomials of `O_q[SL₂]` are linearly independent over `k`. -/
def LinearIndependentStatement (q : kˣ) : Prop :=
  LinearIndependent k (monomial k q)

/-- The normal monomials of `O_q[SL₂]` span it over `k`. -/
def SpanStatement (q : kˣ) : Prop :=
  Submodule.span k (Set.range (monomial k q)) = ⊤

/-- The normal monomials form a `k`-basis of `O_q[SL₂]`, for every unit `q`. -/
def BasisStatement : Prop :=
  ∀ q : kˣ, LinearIndependentStatement k q ∧ SpanStatement k q

/-- Where `x ↦ x^N` sends the index of a normal monomial: `a^i b^j c^l` to `a^(Ni) b^(Nj) c^(Nl)`
and `b^j c^l d^(m+1)` to `b^(Nj) c^(Nl) d^(N(m+1))`, the last exponent written `(Nm + N - 1) + 1`
(right for `0 < N`). -/
def frobIndex (N : ℕ) : NormalWord → NormalWord
  | .inl (i, j, l) => .inl (N * i, N * j, N * l)
  | .inr (j, l, m) => .inr (N * j, N * l, N * m + N - 1)

/-- For `0 < N`, a Frobenius morphism sends each normal monomial of `O_1[SL₂]` to the normal
monomial of `O_q[SL₂]` at the image index. -/
def FrobeniusMonomialStatement (q : kˣ) (N : ℕ) : Prop :=
  0 < N → ∀ (F : Frobenius k q N) (w : NormalWord),
    F.toAlgHom (monomial k 1 w) = monomial k q (frobIndex N w)

/-- For `0 < N`, distinct indices have distinct images under `frobIndex N`. -/
def FrobIndexInjectiveStatement : Prop :=
  ∀ N : ℕ, 0 < N → Function.Injective (frobIndex N)

/-- Every Frobenius morphism `O_1[SL₂] → O_q[SL₂]` with `0 < N` is injective: ⸤embedding⸥. -/
def FrobeniusInjectiveStatement (q : kˣ) (N : ℕ) : Prop :=
  0 < N → ∀ F : Frobenius k q N, Function.Injective F.toAlgHom

/-- In the source's regime (`q` a primitive `N`-th root of unity, `N` odd) the image of every
Frobenius morphism is central: ⸤central⸥. -/
def FrobeniusCentralStatement (q : kˣ) (N : ℕ) : Prop :=
  IsPrimitiveRoot q N → Odd N → ∀ (F : Frobenius k q N) (x : QuantumSLTwo k 1)
    (y : QuantumSLTwo k q), Commute (F.toAlgHom x) y

/-- The build as one bundle of propositions: the basis, the behaviour of `x ↦ x^N` on it, and
the central embedding in the source's regime. Existence of a Frobenius morphism in the regime is
not stated here; the tree has it only at `N = 3` with `1 + q + q² = 0`, and at `q = 1`, `N = 1`.
-/
structure Build : Prop where
  /-- The normal monomials form a basis of every `O_q[SL₂]`. -/
  basis : BasisStatement k
  /-- Index injectivity of the Frobenius map on normal words. -/
  frobIndex_injective : FrobIndexInjectiveStatement
  /-- Frobenius sends normal monomials to normal monomials. -/
  frob_monomial : ∀ (q : kˣ) (N : ℕ), FrobeniusMonomialStatement k q N
  /-- Frobenius is injective for `0 < N`. -/
  frob_injective : ∀ (q : kˣ) (N : ℕ), FrobeniusInjectiveStatement k q N
  /-- Frobenius is central in the source's regime. -/
  frob_central : ∀ (q : kˣ) (N : ℕ), FrobeniusCentralStatement k q N

end QuantumSLTwoBasis

namespace QuantumSLTwoBasis

open QuantumSLTwo

section General

variable {k A : Type*} [CommRing k] [Ring A] [Algebra k A]

/-- If `y x = r x y`, then `y^n x = r^n x y^n`. -/
theorem pow_mul_of_comm {x y : A} {r : k} (h : y * x = r • (x * y)) (n : ℕ) :
    y ^ n * x = r ^ n • (x * y ^ n) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ, mul_assoc, h, mul_smul_comm, ← mul_assoc, ih, smul_mul_assoc, smul_smul,
      mul_assoc, ← pow_succ']

/-- If `y x = r x y`, then `y x^n = r^n x^n y`. -/
theorem mul_pow_of_comm {x y : A} {r : k} (h : y * x = r • (x * y)) (n : ℕ) :
    y * x ^ n = r ^ n • (x ^ n * y) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ, ← mul_assoc, ih, smul_mul_assoc, mul_assoc, h, mul_smul_comm, smul_smul,
      ← mul_assoc, ← pow_succ, pow_succ]

end General

variable {k : Type u} [CommRing k] {q : kˣ}

/-- `ba = q ab`. -/
theorem rel_ba : (gen 0 1 * gen 0 0 : QuantumSLTwo k q) = (q : k) • (gen 0 0 * gen 0 1) := by
  simpa only [map_mul, map_smul] using RingQuot.mkAlgHom_rel k (Rel.ba (k := k) (q := q))

/-- `ca = q ac`. -/
theorem rel_ca : (gen 1 0 * gen 0 0 : QuantumSLTwo k q) = (q : k) • (gen 0 0 * gen 1 0) := by
  simpa only [map_mul, map_smul] using RingQuot.mkAlgHom_rel k (Rel.ca (k := k) (q := q))

/-- `db = q bd`. -/
theorem rel_db : (gen 1 1 * gen 0 1 : QuantumSLTwo k q) = (q : k) • (gen 0 1 * gen 1 1) := by
  simpa only [map_mul, map_smul] using RingQuot.mkAlgHom_rel k (Rel.db (k := k) (q := q))

/-- `dc = q cd`. -/
theorem rel_dc : (gen 1 1 * gen 1 0 : QuantumSLTwo k q) = (q : k) • (gen 1 0 * gen 1 1) := by
  simpa only [map_mul, map_smul] using RingQuot.mkAlgHom_rel k (Rel.dc (k := k) (q := q))

/-- `cb = bc`. -/
theorem rel_cb : (gen 1 0 * gen 0 1 : QuantumSLTwo k q) = gen 0 1 * gen 1 0 := by
  simpa only [map_mul] using RingQuot.mkAlgHom_rel k (Rel.cb (k := k) (q := q))

/-- `ad = 1 + q⁻¹ bc`. -/
theorem rel_ad : (gen 0 0 * gen 1 1 : QuantumSLTwo k q) =
    1 + ((q⁻¹ : kˣ) : k) • (gen 0 1 * gen 1 0) := by
  simpa only [map_mul, map_smul, map_add, map_one] using
    RingQuot.mkAlgHom_rel k (Rel.ad (k := k) (q := q))

/-- `da = 1 + q bc`. -/
theorem rel_da : (gen 1 1 * gen 0 0 : QuantumSLTwo k q) = 1 + (q : k) • (gen 0 1 * gen 1 0) := by
  simpa only [map_mul, map_smul, map_add, map_one] using
    RingQuot.mkAlgHom_rel k (Rel.da (k := k) (q := q))

/-- Moving `x` to the other side of `y x = q x y` costs `q⁻¹`. -/
theorem swap_inv {x y : QuantumSLTwo k q} (h : y * x = (q : k) • (x * y)) :
    x * y = ((q⁻¹ : kˣ) : k) • (y * x) := by
  rw [h, smul_smul, ← Units.val_mul, inv_mul_cancel, Units.val_one, one_smul]

/-- `bd = q⁻¹ db`. -/
theorem rel_bd : (gen 0 1 * gen 1 1 : QuantumSLTwo k q) =
    ((q⁻¹ : kˣ) : k) • (gen 1 1 * gen 0 1) := swap_inv rel_db

/-- `cd = q⁻¹ dc`. -/
theorem rel_cd : (gen 1 0 * gen 1 1 : QuantumSLTwo k q) =
    ((q⁻¹ : kˣ) : k) • (gen 1 1 * gen 1 0) := swap_inv rel_dc

/-- `b^j a = q^j a b^j`. -/
theorem bpow_a (j : ℕ) :
    (gen 0 1 ^ j * gen 0 0 : QuantumSLTwo k q) = (q : k) ^ j • (gen 0 0 * gen 0 1 ^ j) :=
  pow_mul_of_comm rel_ba j

/-- `c^l a = q^l a c^l`. -/
theorem cpow_a (l : ℕ) :
    (gen 1 0 ^ l * gen 0 0 : QuantumSLTwo k q) = (q : k) ^ l • (gen 0 0 * gen 1 0 ^ l) :=
  pow_mul_of_comm rel_ca l

/-- `d^n b = q^n b d^n`. -/
theorem dpow_b (n : ℕ) :
    (gen 1 1 ^ n * gen 0 1 : QuantumSLTwo k q) = (q : k) ^ n • (gen 0 1 * gen 1 1 ^ n) :=
  pow_mul_of_comm rel_db n

/-- `d^n c = q^n c d^n`. -/
theorem dpow_c (n : ℕ) :
    (gen 1 1 ^ n * gen 1 0 : QuantumSLTwo k q) = (q : k) ^ n • (gen 1 0 * gen 1 1 ^ n) :=
  pow_mul_of_comm rel_dc n

/-- `c^l b = b c^l`. -/
theorem cpow_b (l : ℕ) : (gen 1 0 ^ l * gen 0 1 : QuantumSLTwo k q) = gen 0 1 * gen 1 0 ^ l :=
  (Commute.pow_left (a := (gen 1 0 : QuantumSLTwo k q)) (b := gen 0 1) rel_cb l).eq

/-- `c^l d = q^-l d c^l`. -/
theorem cpow_d (l : ℕ) :
    (gen 1 0 ^ l * gen 1 1 : QuantumSLTwo k q) =
      ((q⁻¹ : kˣ) : k) ^ l • (gen 1 1 * gen 1 0 ^ l) :=
  pow_mul_of_comm rel_cd l

/-- `b^j d = q^-j d b^j`. -/
theorem bpow_d (j : ℕ) :
    (gen 0 1 ^ j * gen 1 1 : QuantumSLTwo k q) =
      ((q⁻¹ : kˣ) : k) ^ j • (gen 1 1 * gen 0 1 ^ j) :=
  pow_mul_of_comm rel_bd j

/-- `(bc) a = q² a (bc)`. -/
theorem bc_a : (gen 0 1 * gen 1 0 * gen 0 0 : QuantumSLTwo k q) =
    (q : k) ^ 2 • (gen 0 0 * (gen 0 1 * gen 1 0)) := by
  rw [mul_assoc, rel_ca, mul_smul_comm, ← mul_assoc, rel_ba, smul_mul_assoc, smul_smul,
    mul_assoc, sq]

/-- `d (bc) = q² (bc) d`. -/
theorem d_bc : (gen 1 1 * (gen 0 1 * gen 1 0) : QuantumSLTwo k q) =
    (q : k) ^ 2 • (gen 0 1 * gen 1 0 * gen 1 1) := by
  rw [← mul_assoc, rel_db, smul_mul_assoc, mul_assoc, rel_dc, mul_smul_comm, smul_smul,
    ← mul_assoc, sq]

/-- `d^(n+1) a = d^n + q^(2n+1) bc d^n`. -/
theorem dpow_succ_a (n : ℕ) :
    (gen 1 1 ^ (n + 1) * gen 0 0 : QuantumSLTwo k q) =
      gen 1 1 ^ n + ((q : k) ^ (2 * n + 1)) • (gen 0 1 * gen 1 0 * gen 1 1 ^ n) := by
  rw [pow_succ, mul_assoc, rel_da, mul_add, mul_one, mul_smul_comm, ← mul_assoc (gen 1 1 ^ n),
    dpow_b, smul_mul_assoc, mul_assoc (gen 0 1), dpow_c, mul_smul_comm, smul_smul, smul_smul,
    ← mul_assoc]
  congr 2
  ring

/-- `a^(i+1) d = a^i + q⁻¹ a^i bc`. -/
theorem apow_succ_d (i : ℕ) :
    (gen 0 0 ^ (i + 1) * gen 1 1 : QuantumSLTwo k q) =
      gen 0 0 ^ i + ((q⁻¹ : kˣ) : k) • (gen 0 0 ^ i * (gen 0 1 * gen 1 0)) := by
  rw [pow_succ, mul_assoc, rel_ad, mul_add, mul_one, mul_smul_comm]

end QuantumSLTwoBasis
