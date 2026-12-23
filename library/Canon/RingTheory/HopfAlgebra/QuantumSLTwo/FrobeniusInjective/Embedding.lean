import Canon.RingTheory.HopfAlgebra.QuantumSLTwo.FrobeniusInjective.Span
import Mathlib.Tactic.Module
import Mathlib.LinearAlgebra.Finsupp.VectorSpace

universe u

namespace QuantumSLTwoBasis

noncomputable section

variable {k : Type u} [CommRing k] (q : kˣ)

/-- The free module over the normal words. -/
abbrev M (k : Type u) [CommRing k] := NormalWord →₀ k

/-- The normal word of `b^j c^l d^m`. -/
def w (j l : ℕ) : ℕ → NormalWord
  | 0 => .inl (0, j, l)
  | m + 1 => .inr (j, l, m)

/-- The scalar `q^n` for an integer `n`. -/
def qp (n : ℤ) : k := ((q ^ n : kˣ) : k)

/-- The basis vector of a normal word. -/
abbrev e (x : NormalWord) : M k := Finsupp.single x 1

/-- Right multiplication by `a` on a normal word. -/
def ra : NormalWord → M k
  | .inl (i, j, l) => qp q (j + l) • e (.inl (i + 1, j, l))
  | .inr (j, l, m) => e (w j l m) + qp q (2 * m + 1) • e (w (j + 1) (l + 1) m)

/-- Right multiplication by `b` on a normal word. -/
def rb : NormalWord → M k
  | .inl (i, j, l) => e (.inl (i, j + 1, l))
  | .inr (j, l, m) => qp q (m + 1) • e (.inr (j + 1, l, m))

/-- Right multiplication by `c` on a normal word. -/
def rc : NormalWord → M k
  | .inl (i, j, l) => e (.inl (i, j, l + 1))
  | .inr (j, l, m) => qp q (m + 1) • e (.inr (j, l + 1, m))

/-- Right multiplication by `d` on a normal word. -/
def rd : NormalWord → M k
  | .inl (0, j, l) => e (.inr (j, l, 0))
  | .inl (i + 1, j, l) => qp q (-(j + l)) • e (.inl (i, j, l)) +
      qp q (-(j + l) - 1) • e (.inl (i, j + 1, l + 1))
  | .inr (j, l, m) => e (.inr (j, l, m + 1))

/-- The linear extension of a map on normal words. -/
def op (f : NormalWord → M k) : Module.End k (M k) :=
  Finsupp.lift (M k) k NormalWord f

/-- The operator of right multiplication by `a`. -/
abbrev opA : Module.End k (M k) := op (ra q)

/-- The operator of right multiplication by `b`. -/
abbrev opB : Module.End k (M k) := op (rb q)

/-- The operator of right multiplication by `c`. -/
abbrev opC : Module.End k (M k) := op (rc q)

/-- The operator of right multiplication by `d`. -/
abbrev opD : Module.End k (M k) := op (rd q)

/-- The linear extension takes a scaled basis vector to the scaled value. -/
theorem op_single (f : NormalWord → M k) (x : NormalWord) (c : k) :
    op f (Finsupp.single x c) = c • f x := by
  simp [op]

/-- Powers of `q` add their exponents. -/
theorem qp_mul_qp (m n : ℤ) : qp q m * qp q n = qp q (m + n) := by
  simp [qp, zpow_add]

/-- `q^0 = 1`. -/
theorem qp_zero : qp q 0 = (1 : k) := by simp [qp]

/-- `q` is `q^1`. -/
theorem coe_q : (q : k) = qp q 1 := by simp [qp]

/-- `q⁻¹` is `q^-1`. -/
theorem coe_q_inv : ((q⁻¹ : kˣ) : k) = qp q (-1) := by simp [qp]

/-- Equal exponents give equal powers. -/
theorem qp_congr {m n : ℤ} (h : m = n) : qp q m = qp q n := by rw [h]

/-- A power of `q` with zero exponent is `1`. -/
theorem qp_eq_one {m : ℤ} (h : m = 0) : qp q m = (1 : k) := by rw [h, qp_zero]

/-- `1` is a power of `q` with zero exponent. -/
theorem one_eq_qp {m : ℤ} (h : m = 0) : (1 : k) = qp q m := by rw [h, qp_zero]

/-- Closes the scalar goals left by `match_scalars` on the operator relations. -/
local macro "qp_close" : tactic => `(tactic| (
  try simp only [coe_q_inv]
  try simp only [coe_q, qp_mul_qp, mul_one, one_mul]
  first
  | done
  | rfl
  | (apply qp_congr; push_cast; ring)
  | (apply qp_eq_one; push_cast; ring)
  | (apply one_eq_qp; push_cast; ring)))

/-- Unfolds the operators on basis vectors. -/
local macro "ops_simp" : tactic => `(tactic| (
  simp only [Module.End.mul_apply, LinearMap.smul_apply, LinearMap.add_apply,
    Module.End.one_apply, LinearMap.comp_apply, Finsupp.lsingle_apply, op_single, one_smul,
    ra, rb, rc, rd, w, map_add, map_smul, smul_add, smul_smul, e]))

namespace Operators

/-- The relation `da = 1 + q bc` on right operators. -/
theorem rel_da : opA q * opD q = 1 + (q : k) • (opC q * opB q) := by
  apply Finsupp.lhom_ext'
  rintro (⟨_ | i, j, l⟩ | ⟨j, l, _ | m⟩) <;> apply LinearMap.ext_ring <;> ops_simp <;>
    match_scalars <;> qp_close

/-- The relation `ad = 1 + q⁻¹ bc` on right operators. -/
theorem rel_ad : opD q * opA q = 1 + ((q⁻¹ : kˣ) : k) • (opC q * opB q) := by
  apply Finsupp.lhom_ext'
  rintro (⟨_ | i, j, l⟩ | ⟨j, l, _ | m⟩) <;> apply LinearMap.ext_ring <;> ops_simp <;>
    match_scalars <;> qp_close

/-- The relation `cb = bc` on right operators. -/
theorem rel_cb : opB q * opC q = opC q * opB q := by
  apply Finsupp.lhom_ext'
  rintro (⟨_ | i, j, l⟩ | ⟨j, l, _ | m⟩) <;> apply LinearMap.ext_ring <;> ops_simp

/-- The relation `dc = q cd` on right operators. -/
theorem rel_dc : opC q * opD q = (q : k) • (opD q * opC q) := by
  apply Finsupp.lhom_ext'
  rintro (⟨_ | i, j, l⟩ | ⟨j, l, _ | m⟩) <;> apply LinearMap.ext_ring <;> ops_simp <;>
    match_scalars <;> qp_close

/-- The relation `db = q bd` on right operators. -/
theorem rel_db : opB q * opD q = (q : k) • (opD q * opB q) := by
  apply Finsupp.lhom_ext'
  rintro (⟨_ | i, j, l⟩ | ⟨j, l, _ | m⟩) <;> apply LinearMap.ext_ring <;> ops_simp <;>
    match_scalars <;> qp_close

/-- The relation `ca = q ac` on right operators. -/
theorem rel_ca : opA q * opC q = (q : k) • (opC q * opA q) := by
  apply Finsupp.lhom_ext'
  rintro (⟨_ | i, j, l⟩ | ⟨j, l, _ | m⟩) <;> apply LinearMap.ext_ring <;> ops_simp <;>
    match_scalars <;> qp_close

/-- The relation `ba = q ab` on right operators. -/
theorem rel_ba : opA q * opB q = (q : k) • (opB q * opA q) := by
  apply Finsupp.lhom_ext'
  rintro (⟨_ | i, j, l⟩ | ⟨j, l, _ | m⟩) <;> apply LinearMap.ext_ring <;> ops_simp <;>
    match_scalars <;> qp_close

end Operators

end

end QuantumSLTwoBasis

namespace QuantumSLTwoBasis

open QuantumSLTwo

noncomputable section

variable {k : Type u} [CommRing k] (q : kˣ)

/-- The operators of right multiplication by the generators, as elements of `(End M)ᵐᵒᵖ`. -/
def genOp (ij : Fin 2 × Fin 2) : (Module.End k (M k))ᵐᵒᵖ :=
  MulOpposite.op (![![opA q, opB q], ![opC q, opD q]] ij.1 ij.2)

/-- The right regular representation `O_q[SL₂] → (End M)ᵐᵒᵖ`, from the operators of right
multiplication and their relations. -/
def rep : QuantumSLTwo k q →ₐ[k] (Module.End k (M k))ᵐᵒᵖ :=
  RingQuot.liftAlgHom k ⟨FreeAlgebra.lift k (genOp q), by
    rintro _ _ ⟨⟩ <;> apply MulOpposite.unop_injective <;>
      simp only [genOp, map_mul, map_add, map_one, map_smul, FreeAlgebra.lift_ι_apply,
        Matrix.cons_val', Matrix.cons_val_fin_one, Matrix.cons_val_zero, Matrix.cons_val_one,
        Fin.isValue, MulOpposite.unop_mul, MulOpposite.unop_op, MulOpposite.unop_smul,
        MulOpposite.unop_add, MulOpposite.unop_one, Operators.rel_ba, Operators.rel_ca,
        Operators.rel_db, Operators.rel_dc, Operators.rel_cb, Operators.rel_ad,
        Operators.rel_da]⟩

/-- The representation on the generator `a`. -/
theorem rep_a : rep q (gen 0 0) = MulOpposite.op (opA q) := by
  simp [rep, genOp]

/-- The representation on the generator `b`. -/
theorem rep_b : rep q (gen 0 1) = MulOpposite.op (opB q) := by
  simp [rep, genOp]

/-- The representation on the generator `c`. -/
theorem rep_c : rep q (gen 1 0) = MulOpposite.op (opC q) := by
  simp [rep, genOp]

/-- The representation on the generator `d`. -/
theorem rep_d : rep q (gen 1 1) = MulOpposite.op (opD q) := by
  simp [rep, genOp]

/-- Powers of `a` on `a^i`. -/
theorem opA_pow (n i : ℕ) :
    (opA q ^ n) (e (.inl (i, 0, 0))) = (e (.inl (i + n, 0, 0)) : M k) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ', Module.End.mul_apply, ih]
    simp [op_single, ra, qp_zero, add_assoc]

/-- Powers of `b` on `a^i b^j c^l`. -/
theorem opB_pow (n i j l : ℕ) :
    (opB q ^ n) (e (.inl (i, j, l))) = (e (.inl (i, j + n, l)) : M k) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ', Module.End.mul_apply, ih]
    simp [op_single, rb, add_assoc]

/-- Powers of `c` on `a^i b^j c^l`. -/
theorem opC_pow (n i j l : ℕ) :
    (opC q ^ n) (e (.inl (i, j, l))) = (e (.inl (i, j, l + n)) : M k) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ', Module.End.mul_apply, ih]
    simp [op_single, rc, add_assoc]

/-- Powers of `d` on `b^j c^l d^(m+1)`. -/
theorem opD_pow (n j l m : ℕ) :
    (opD q ^ n) (e (.inr (j, l, m))) = (e (.inr (j, l, m + n)) : M k) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ', Module.End.mul_apply, ih]
    simp [op_single, rd, add_assoc]

/-- The orbit map `x ↦ e₀ · x` of the basis vector of the empty word. -/
def orbit : QuantumSLTwo k q →ₗ[k] M k where
  toFun x := (rep q x).unop (e (.inl (0, 0, 0)))
  map_add' x y := by simp
  map_smul' c x := by simp

/-- The empty word acted on by the normal monomial of index `w` is the basis vector of `w`. -/
theorem orbit_monomial (w : NormalWord) : orbit q (monomial k q w) = e w := by
  rcases w with ⟨i, j, l⟩ | ⟨j, l, m⟩
  · simp only [orbit, monomial, LinearMap.coe_mk, AddHom.coe_mk, map_mul, map_pow, rep_a, rep_b,
      rep_c, MulOpposite.unop_mul, MulOpposite.unop_pow, MulOpposite.unop_op,
      Module.End.mul_apply, opA_pow, opB_pow, opC_pow, zero_add]
  · simp only [orbit, monomial, LinearMap.coe_mk, AddHom.coe_mk, map_mul, map_pow, rep_b, rep_c,
      rep_d, MulOpposite.unop_mul, MulOpposite.unop_pow, MulOpposite.unop_op,
      Module.End.mul_apply, opB_pow, opC_pow, zero_add, pow_succ']
    rw [show (opD q (e (.inl (0, j, l))) : M k) = e (.inr (j, l, 0)) by simp [op_single, rd],
      opD_pow, zero_add]

/-- The normal monomials of `O_q[SL₂]` are linearly independent, for every unit `q`. -/
theorem linearIndependent : LinearIndependentStatement k q := by
  apply LinearIndependent.of_comp (orbit q)
  have h : orbit q ∘ monomial k q = (Finsupp.basisSingleOne : Module.Basis NormalWord k (M k)) := by
    rw [Finsupp.coe_basisSingleOne]
    exact funext (orbit_monomial q)
  rw [h]
  exact Module.Basis.linearIndependent _

/-- The proposition proved is `LinearIndependent k (monomial k q)`. -/
example : LinearIndependentStatement k q ↔ LinearIndependent k (monomial k q) := Iff.rfl

end

end QuantumSLTwoBasis

namespace QuantumSLTwoBasis

open QuantumSLTwo

variable {k : Type u} [CommRing k]

/-- For `0 < N`, distinct indices have distinct images under `frobIndex N`. -/
theorem frobIndex_injective : FrobIndexInjectiveStatement := by
  intro N hN
  rintro (⟨i, j, l⟩ | ⟨j, l, m⟩) (⟨i', j', l'⟩ | ⟨j', l', m'⟩) h <;>
    simp only [frobIndex, Sum.inl.injEq, Sum.inr.injEq, Prod.mk.injEq, reduceCtorEq] at h
  · obtain ⟨h1, h2, h3⟩ := h
    rw [Nat.eq_of_mul_eq_mul_left hN h1, Nat.eq_of_mul_eq_mul_left hN h2,
      Nat.eq_of_mul_eq_mul_left hN h3]
  · obtain ⟨h1, h2, h3⟩ := h
    have h3' : N * m = N * m' := by omega
    rw [Nat.eq_of_mul_eq_mul_left hN h1, Nat.eq_of_mul_eq_mul_left hN h2,
      Nat.eq_of_mul_eq_mul_left hN h3']

/-- The index injectivity proved, unfolded. -/
example : FrobIndexInjectiveStatement ↔
    ∀ N : ℕ, 0 < N → Function.Injective (frobIndex N) := Iff.rfl

/-- For `0 < N`, a Frobenius morphism sends each normal monomial of `O_1[SL₂]` to the normal
monomial of `O_q[SL₂]` at the image index. -/
theorem frobeniusMonomial (q : kˣ) (N : ℕ) : FrobeniusMonomialStatement k q N := by
  intro hN F w
  rcases w with ⟨i, j, l⟩ | ⟨j, l, m⟩
  · simp only [monomial, frobIndex, map_mul, map_pow, F.map_gen, ← pow_mul]
  · simp only [monomial, frobIndex, map_mul, map_pow, F.map_gen, ← pow_mul]
    have h : N * (m + 1) = N * m + N - 1 + 1 := by rw [Nat.mul_succ]; omega
    rw [h]

/-- The proposition proved, unfolded. -/
example (q : kˣ) (N : ℕ) : FrobeniusMonomialStatement k q N ↔
    (0 < N → ∀ (F : Frobenius k q N) (w : NormalWord),
      F.toAlgHom (monomial k 1 w) = monomial k q (frobIndex N w)) := Iff.rfl

/-- If the normal monomials span `O_1[SL₂]`, then every Frobenius morphism with `0 < N` is
injective: it carries a basis to the linearly independent family of normal monomials at the
image indices. -/
theorem frobeniusInjective_of_span (q : kˣ) (N : ℕ) (hspan : SpanStatement k 1) :
    FrobeniusInjectiveStatement k q N := by
  intro hN F x y hxy
  have hsurj : Function.Surjective (Finsupp.linearCombination k (monomial k (1 : kˣ))) := by
    rw [← LinearMap.range_eq_top, Finsupp.range_linearCombination]
    exact hspan
  have hind : LinearIndependent k (monomial k q ∘ frobIndex N) :=
    (linearIndependent q).comp _ (frobIndex_injective N hN)
  have hF (l : NormalWord →₀ k) : F.toAlgHom (Finsupp.linearCombination k (monomial k 1) l) =
      Finsupp.linearCombination k (monomial k q ∘ frobIndex N) l := by
    have h := Finsupp.apply_linearCombination k F.toAlgHom.toLinearMap (monomial k 1) l
    rw [AlgHom.toLinearMap_apply] at h
    rw [h]
    congr 2
    funext w
    exact frobeniusMonomial q N hN F w
  obtain ⟨l, rfl⟩ := hsurj x
  obtain ⟨l', rfl⟩ := hsurj y
  rw [hF, hF] at hxy
  rw [hind hxy]

/-- Every Frobenius morphism `O_1[SL₂] → O_q[SL₂]` with `0 < N` is injective: ⸤embedding⸥.
See more: karuo-korinman-semi-weight, Definition 8.3(3). -/
theorem frobeniusInjective (q : kˣ) (N : ℕ) : FrobeniusInjectiveStatement k q N :=
  frobeniusInjective_of_span q N spanStatement

/-- The proposition proved, unfolded. -/
example (q : kˣ) (N : ℕ) : FrobeniusInjectiveStatement k q N ↔
    (0 < N → ∀ F : Frobenius k q N, Function.Injective F.toAlgHom) := Iff.rfl

end QuantumSLTwoBasis
