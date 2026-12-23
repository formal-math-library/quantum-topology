/-
The vector representation of `so(N)` as a colour of the quantum invariant of links.
-/
import Canon.Knot.Standard
import Canon.Knot.Sphere
import Canon.Lemmas.QuantumGroup.MatrixUnitRelations
import Canon.Lemmas.QuantumGroup.RootLatticePresentation
import Canon.Lemmas.RootSystem.FiniteTypeExamples
import Canon.QuantumInvariant.LinkValue
import Mathlib.Algebra.Lie.Classical

/-!
# The vector representation of `so(N)` as a colour

Let `N ≥ 3`.  The complex Lie algebra `so(N)` of skew-symmetric matrices acts on `ℂ ^ N`: this is
its vector representation.  Its Cartan type is `B_l` for `N = 2 l + 1` and `D_l` for `N = 2 l`,
so `l = N / 2` in both cases.  For `q` not a root of unity the quantum group of this type acts on
`ℂ ^ N`, in a basis `e_0, …, e_(N - 1)` of weight vectors with `e_j` opposite to
`e_(N - 1 - j)`, and colouring every component of a framed link by this module gives an
invariant, which we divide by its value on the unknot with framing zero.

The two parities of `N` have the same matrices: for a node `i < l` put `b = i + 1` and `a = i`,
except `a = i - 1` at the last node of type `D`; then, with `j'` for `N - 1 - j`, `F_i` sends
`e_a` to `e_b` and `e_b'` to `e_a'`, and `E_i` is a multiple of the transpose of `F_i`, the
multiple being `q + q⁻¹` at the short node of type `B` and `1` elsewhere.

## Main definitions

* `QuantumInvariant.soVectorColour N hN q hq`: the vector representation of `so(N)`, its quantum
  deformation and the normalised invariant of links coloured by it.
* `QuantumInvariant.soVectorColour.cartanDatum N`: the Cartan datum of `so(N)`.
* `QuantumInvariant.soVectorColour.quantumRep hN q hq`: the quantum deformation.
* `QuantumInvariant.soVectorColour.IsNormalisedValue hN q s L x`: `x` is a value on `L` of the
  normalised invariant.
-/

open scoped Manifold Matrix

namespace QuantumInvariant

open QuantumGroup

attribute [local instance] LieRing.ofAssociativeRing

namespace soVectorColour

/-- The Cartan datum of `so(N)`: of type `B` for odd `N` and of type `D` for even `N`, of rank
`N / 2`. -/
def cartanDatum (N : ℕ) : CartanDatum (Fin (N / 2)) :=
  if N % 2 = 1 then CartanDatum.FiniteTypes.typeB (N / 2) else CartanDatum.FiniteTypes.typeD (N / 2)

variable {N : ℕ}

/-- The index `a` of the node `i`: `F_i` sends `e_a` to `e_b`. -/
def src (i : Fin (N / 2)) : Fin N :=
  ⟨if 2 * (i.val + 1) = N then i.val - 1 else i.val, by split_ifs <;> omega⟩

/-- The index `b = i + 1` of the node `i`. -/
def tgt (i : Fin (N / 2)) : Fin N :=
  ⟨i.val + 1, by omega⟩

/-- The value at `e_j` of the coroot of the node `i`, before the short coroot is doubled: `1`
at `a` and at the opposite of `b`, `-1` at `b` and at the opposite of `a`. -/
def coroot (i : Fin (N / 2)) (j : Fin N) : ℤ :=
  (if j = src i then 1 else 0) + (if j = (tgt i).rev then 1 else 0) -
    (if j = tgt i then 1 else 0) - (if j = (src i).rev then 1 else 0)

/-- The exponent of `q` by which `K_i` acts on `e_j`: the coroot, scaled by `2` in type `B`. -/
def weightExponent (i : Fin (N / 2)) (j : Fin N) : ℤ :=
  (if N % 2 = 1 then 2 else 1) * coroot i j

/-- The matrix of `F_i`. -/
def lowering (i : Fin (N / 2)) : Matrix (Fin N) (Fin N) ℂ :=
  Matrix.single (tgt i) (src i) 1 + Matrix.single (src i).rev (tgt i).rev 1

/-- The factor of `E_i`: `q + q⁻¹` at the short node of type `B`, `1` elsewhere. -/
noncomputable def raisingFactor (q : ℂˣ) (i : Fin (N / 2)) : ℂ :=
  if 2 * (i.val + 1) + 1 = N then (q : ℂ) + ((q⁻¹ : ℂˣ) : ℂ) else 1

/-- The matrix of `E_i`. -/
noncomputable def raising (q : ℂˣ) (i : Fin (N / 2)) : Matrix (Fin N) (Fin N) ℂ :=
  raisingFactor q i • (lowering i)ᵀ

/-- The invertible diagonal matrix of `K_i`. -/
def torus (q : ℂˣ) (i : Fin (N / 2)) : (Matrix (Fin N) (Fin N) ℂ)ˣ :=
  Units.map (Matrix.diagonalRingHom (Fin N) ℂ).toMonoidHom
    (MulEquiv.piUnits.symm fun j => q ^ weightExponent i j)

theorem val_torus (q : ℂˣ) (i : Fin (N / 2)) :
    (torus q i : Matrix (Fin N) (Fin N) ℂ) =
      Matrix.diagonal fun j => ((q ^ weightExponent i j : ℂˣ) : ℂ) :=
  rfl

theorem val_inv_torus (q : ℂˣ) (i : Fin (N / 2)) :
    (((torus q i)⁻¹ : (Matrix (Fin N) (Fin N) ℂ)ˣ) : Matrix (Fin N) (Fin N) ℂ) =
      Matrix.diagonal fun j => (((q ^ weightExponent i j)⁻¹ : ℂˣ) : ℂ) :=
  rfl

theorem torus_comm (q : ℂˣ) (i j : Fin (N / 2)) : torus q i * torus q j = torus q j * torus q i :=
  Units.ext (by simp only [Units.val_mul, val_torus, Matrix.diagonal_mul_diagonal, mul_comm])

theorem lowering_transpose (i : Fin (N / 2)) :
    (lowering i)ᵀ =
      Matrix.single (src i) (tgt i) 1 + Matrix.single (tgt i).rev (src i).rev 1 := by
  simp [lowering, Matrix.transpose_single]

section Combinatorics

variable (hN : 3 ≤ N)
include hN

theorem src_lt_tgt (i : Fin (N / 2)) : src i < tgt i := by
  simp only [src, tgt, Fin.lt_def]
  split_ifs <;> omega

omit hN in
theorem cartanDatum_d (i : Fin (N / 2)) :
    (cartanDatum N).d i = if N % 2 = 1 ∧ 2 * (i.val + 1) + 1 ≠ N then 2 else 1 := by
  by_cases hpar : N % 2 = 1
  · rw [cartanDatum, if_pos hpar]
    show (if i.val + 1 = N / 2 then 1 else 2) = _
    split_ifs <;> omega
  · rw [cartanDatum, if_neg hpar, if_neg fun h => hpar h.1]
    rfl

omit hN in
theorem cartanDatum_cartan (i j : Fin (N / 2)) :
    (cartanDatum N).cartan i j =
      if N % 2 = 1 then
        if j.val = i.val then 2
        else if j.val + 1 = i.val then (if i.val = N / 2 - 1 then -2 else -1)
        else if i.val + 1 = j.val then -1 else 0
      else if i.val = j.val then 2
        else if N / 2 ≤ 2 then 0
        else if i.val + 1 = j.val ∧ j.val + 2 < N / 2 then -1
        else if j.val + 1 = i.val ∧ i.val + 2 < N / 2 then -1
        else if i.val + 3 = N / 2 ∧ (j.val + 2 = N / 2 ∨ j.val + 1 = N / 2) then -1
        else if j.val + 3 = N / 2 ∧ (i.val + 2 = N / 2 ∨ i.val + 1 = N / 2) then -1
        else 0 := by
  by_cases hpar : N % 2 = 1
  · rw [cartanDatum, if_pos hpar, if_pos hpar]
    show CartanMatrix.B (N / 2) j i = _
    simp only [CartanMatrix.B, Matrix.of_apply, Fin.ext_iff]
  · rw [cartanDatum, if_neg hpar, if_neg hpar]
    show CartanMatrix.D (N / 2) i j = _
    simp only [CartanMatrix.D, Matrix.of_apply, Fin.ext_iff]

theorem src_ne_rev_src (i j : Fin (N / 2)) : src i ≠ (src j).rev := by
  simp only [src, ne_eq, Fin.ext_iff, Fin.val_rev]
  split_ifs <;> omega

theorem src_ne_rev_tgt (i j : Fin (N / 2)) : src i ≠ (tgt j).rev := by
  simp only [src, tgt, ne_eq, Fin.ext_iff, Fin.val_rev]
  split_ifs <;> omega

theorem rev_tgt_eq_of_src_eq {i j : Fin (N / 2)} (h : i ≠ j) (hs : src i = src j) :
    (tgt i).rev = tgt j := by
  rw [Ne, Fin.ext_iff] at h
  simp only [src, tgt, Fin.ext_iff, Fin.val_rev] at hs ⊢
  split_ifs at hs <;> omega

omit hN in
theorem tgt_injective {i j : Fin (N / 2)} (h : tgt i = tgt j) : i = j := by
  simpa [tgt, Fin.ext_iff] using h

theorem coroot_src (i j : Fin (N / 2)) :
    coroot i (src j) = (if src i = src j then 1 else 0) - (if tgt i = src j then 1 else 0) := by
  simp only [coroot, src_ne_rev_tgt hN j i, src_ne_rev_src hN j i, if_false, add_zero, sub_zero,
    eq_comm (a := src j)]

theorem coroot_tgt (i j : Fin (N / 2)) :
    coroot i (tgt j) = (if src i = tgt j then 1 else 0) + (if (tgt i).rev = tgt j then 1 else 0) -
      if i = j then 1 else 0 := by
  have h : tgt j ≠ (src i).rev := fun e => src_ne_rev_tgt hN i j (by rw [e, Fin.rev_rev])
  have h3 : tgt i = tgt j ↔ i = j := ⟨tgt_injective, fun h => h ▸ rfl⟩
  simp only [coroot, h, if_false, sub_zero, eq_comm (a := tgt j), h3]

theorem coroot_sub (i j : Fin (N / 2)) :
    weightExponent i (src j) - weightExponent i (tgt j) =
      ((cartanDatum N).d i : ℤ) * (cartanDatum N).cartan i j := by
  rw [weightExponent, weightExponent, ← mul_sub, coroot_src hN, coroot_tgt hN, cartanDatum_d,
    cartanDatum_cartan]
  by_cases hpar : N % 2 = 1
  · have hs : ∀ p : Fin (N / 2), (src p).val = p.val := fun p => if_neg (by omega)
    simp only [hpar, true_and, if_true, hs, tgt, Fin.ext_iff, Fin.val_rev]
    split_ifs <;> omega
  · have hs : ∀ p : Fin (N / 2), (2 * (p.val + 1) = N ∧ (src p).val = p.val - 1) ∨
        (2 * (p.val + 1) ≠ N ∧ (src p).val = p.val) := fun p => by
      by_cases hp : 2 * (p.val + 1) = N
      · exact Or.inl ⟨hp, if_pos hp⟩
      · exact Or.inr ⟨hp, if_neg hp⟩
    simp only [hpar, false_and, if_false, Nat.cast_one, one_mul, tgt, Fin.ext_iff, Fin.val_rev]
    rcases hs i with ⟨hi, hsi⟩ | ⟨hi, hsi⟩ <;> rcases hs j with ⟨hj, hsj⟩ | ⟨hj, hsj⟩ <;>
      rw [hsi, hsj] <;> simp (disch := omega) only [if_pos, if_neg] <;>
        (try split_ifs) <;> omega

omit hN in
theorem coroot_rev (i : Fin (N / 2)) (j : Fin N) :
    weightExponent i j.rev = -weightExponent i j := by
  have h : ∀ a : Fin N, (j.rev = a ↔ j = a.rev) := fun a => Fin.rev_eq_iff
  simp only [weightExponent, coroot, h, Fin.rev_rev]
  ring

theorem coroot_eq (i : Fin (N / 2)) (j : Fin N) :
    coroot i j = 1 ∨ coroot i j = -1 ∨ coroot i j = 0 := by
  have hab : ¬(j = src i ∧ j = (tgt i).rev) := fun h =>
    src_ne_rev_tgt hN i i (h.1.symm.trans h.2)
  have hcd : ¬(j = tgt i ∧ j = (src i).rev) := fun h =>
    src_ne_rev_tgt hN i i (by rw [← h.1, h.2, Fin.rev_rev])
  unfold coroot
  split_ifs <;>
    first | (norm_num; done) | exact absurd ⟨‹_›, ‹_›⟩ hab | exact absurd ⟨‹_›, ‹_›⟩ hcd

theorem serreExp_cases (i j : Fin (N / 2)) (h : i ≠ j) :
    1 ≤ (cartanDatum N).serreExp i j ∧
      ((cartanDatum N).serreExp i j = 2 → 2 * (i.val + 1) + 1 ≠ N) ∧
      ((cartanDatum N).serreExp i j = 1 →
        tgt i ≠ src j ∧ src i ≠ tgt j ∧ (tgt i = (tgt j).rev → src i = src j)) := by
  rw [Ne, Fin.ext_iff] at h
  rw [CartanDatum.serreExp, cartanDatum_cartan]
  by_cases hpar : N % 2 = 1
  · simp only [hpar, if_true, src, tgt, ne_eq, Fin.ext_iff, Fin.val_rev]
    split_ifs <;> omega
  · simp only [hpar, if_false, src, tgt, ne_eq, Fin.ext_iff, Fin.val_rev]
    split_ifs <;> omega

theorem lowering_mul (i j : Fin (N / 2)) :
    lowering i * lowering j =
      (if src i = tgt j then Matrix.single (tgt i) (src j) 1 else 0) +
        ((if (tgt i).rev = tgt j then Matrix.single (src i).rev (src j) 1 else 0) +
          if tgt i = src j then Matrix.single (src i).rev (tgt j).rev 1 else 0) := by
  simp only [lowering, add_mul, mul_add, Matrix.single_mul_single_ite, mul_one, Fin.rev_inj,
    src_ne_rev_src hN i j, if_false, zero_add, add_assoc]

theorem transpose_lowering_mul (i j : Fin (N / 2)) :
    (lowering i)ᵀ * lowering j =
      (if i = j then Matrix.single (src i) (src j) 1 else 0) +
        if src i = src j then Matrix.single (tgt i).rev (tgt j).rev 1 else 0 := by
  have h1 : tgt i ≠ (src j).rev := fun h => src_ne_rev_tgt hN j i (by rw [h, Fin.rev_rev])
  have h2 : (src i).rev ≠ tgt j := fun h => src_ne_rev_tgt hN i j (by rw [← h, Fin.rev_rev])
  have h3 : tgt i = tgt j ↔ i = j := ⟨tgt_injective, fun h => h ▸ rfl⟩
  rw [lowering_transpose, lowering]
  simp only [add_mul, mul_add, Matrix.single_mul_single_ite, mul_one, Fin.rev_inj, h1, h2, h3,
    if_false, add_zero, zero_add]

theorem lowering_mul_transpose (i j : Fin (N / 2)) :
    lowering j * (lowering i)ᵀ =
      (if src j = src i then Matrix.single (tgt j) (tgt i) 1 else 0) +
        if j = i then Matrix.single (src j).rev (src i).rev 1 else 0 := by
  have h1 : src j ≠ (tgt i).rev := src_ne_rev_tgt hN j i
  have h2 : (tgt j).rev ≠ src i := (src_ne_rev_tgt hN i j).symm
  have h3 : tgt j = tgt i ↔ j = i := ⟨tgt_injective, fun h => h ▸ rfl⟩
  rw [lowering_transpose, lowering]
  simp only [add_mul, mul_add, Matrix.single_mul_single_ite, mul_one, Fin.rev_inj, h1, h2, h3,
    if_false, add_zero, zero_add]

theorem lowering_commute {i j : Fin (N / 2)} (h : i ≠ j)
    (h1 : (cartanDatum N).serreExp i j = 1) : lowering i * lowering j = lowering j * lowering i := by
  obtain ⟨ht, hs, hts⟩ := (serreExp_cases hN i j h).2.2 h1
  rw [lowering_mul hN, lowering_mul hN]
  simp only [ht, hs, ht.symm, hs.symm, if_false, zero_add, add_zero]
  by_cases hc : (tgt i).rev = tgt j
  · have hc' : (tgt j).rev = tgt i := by rw [← hc, Fin.rev_rev]
    rw [if_pos hc, if_pos hc', hts hc'.symm]
  · rw [if_neg hc, if_neg fun hc' => hc (by rw [← hc', Fin.rev_rev])]

theorem transpose_lowering_mul_lowering {i j : Fin (N / 2)} (h : i ≠ j) :
    (lowering i)ᵀ * lowering j = lowering j * (lowering i)ᵀ := by
  rw [transpose_lowering_mul hN, lowering_mul_transpose hN, if_neg h, if_neg h.symm]
  by_cases hs : src i = src j
  · rw [if_pos hs, if_pos hs.symm, zero_add, add_zero, rev_tgt_eq_of_src_eq hN h hs,
      rev_tgt_eq_of_src_eq hN h.symm hs.symm]
  · rw [if_neg hs, if_neg (Ne.symm hs), zero_add]

theorem lowering_sq {i : Fin (N / 2)} (h : 2 * (i.val + 1) + 1 ≠ N) :
    lowering i * lowering i = 0 := by
  have h1 : src i ≠ tgt i := (src_lt_tgt hN i).ne
  have h2 : (tgt i).rev ≠ tgt i := by
    simp only [tgt, ne_eq, Fin.ext_iff, Fin.val_rev]
    omega
  rw [lowering_mul hN, if_neg h1, if_neg h2, if_neg h1.symm, add_zero, add_zero]

theorem lowering_triple (i j : Fin (N / 2)) : lowering i * lowering j * lowering i = 0 := by
  have hzero : ∀ (a b : Fin N), b ≠ tgt i → b ≠ (src i).rev →
      Matrix.single a b (1 : ℂ) * lowering i = 0 := fun a b hb hb' => by
    simp only [lowering, mul_add, Matrix.single_mul_single_ite, hb, hb', if_false, add_zero]
  rw [lowering_mul hN, add_mul, add_mul, ite_mul, ite_mul, ite_mul, zero_mul]
  have key : ∀ (P : Prop) [Decidable P] (a b : Fin N), (P → b ≠ tgt i ∧ b ≠ (src i).rev) →
      (if P then Matrix.single a b (1 : ℂ) * lowering i else 0) = 0 := fun P _ a b h => by
    split_ifs with hP
    · exact hzero a b (h hP).1 (h hP).2
    · rfl
  rw [key _ _ _ fun e => ⟨fun e' => ?_, src_ne_rev_src hN j i⟩,
    key _ _ _ fun e => ⟨fun e' => ?_, src_ne_rev_src hN j i⟩,
    key _ _ _ fun e => ⟨fun e' => ?_, fun e' => ?_⟩]
  · simp
  · exact src_ne_rev_tgt hN j j (by rw [e', e])
  · have h1 := Fin.rev_injective e'
    exact lt_asymm (src_lt_tgt hN i) (by rw [e, ← h1]; exact src_lt_tgt hN j)
  · exact src_ne_rev_tgt hN j j (by rw [e', ← e, Fin.rev_rev])
  · exact lt_asymm (src_lt_tgt hN i) (by rw [e, ← e']; exact src_lt_tgt hN j)

theorem transpose_lowering_commutator (i : Fin (N / 2)) :
    (lowering i)ᵀ * lowering i - lowering i * (lowering i)ᵀ =
      Matrix.diagonal fun j => (coroot i j : ℂ) := by
  rw [transpose_lowering_mul hN, lowering_mul_transpose hN]
  simp only [if_true]
  ext a b
  by_cases hab : a = b
  · subst hab
    simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.single_apply, Matrix.diagonal_apply,
      coroot, and_self, if_true, eq_comm (a := a), Int.cast_sub, Int.cast_add, Int.cast_ite,
      Int.cast_one, Int.cast_zero]
    ring
  · have hne : ∀ c, ¬(c = a ∧ c = b) := fun c hc => hab (hc.1.symm.trans hc.2)
    simp [hab, hne]

end Combinatorics

theorem smul_qSerre_eq_zero {A : Type*} [Ring A] [Algebra ℂ A] (v : ℂˣ) {n : ℕ} (hn : 1 ≤ n)
    (x y : A) (h3 : x * x * x = 0) (hxyx : x * y * x = 0) (h1 : n = 1 → x * y = y * x)
    (h2 : n = 2 → x * x = 0) : qSerre ℂ v n x y = 0 := by
  rcases eq_or_lt_of_le hn with rfl | hn2
  · simp [qSerre, Finset.sum_range_succ, qBinomial, h1 rfl]
  refine Finset.sum_eq_zero fun l hl => ?_
  have hl' : l < n + 1 := Finset.mem_range.mp hl
  suffices h : x ^ (n - l) * y * x ^ l = 0 by rw [h, smul_zero]
  have hx3 : ∀ m, 3 ≤ m → x ^ m = 0 := fun m hm =>
    pow_eq_zero_of_le hm (by rw [pow_succ, pow_two, h3])
  have hx2 : n = 2 → ∀ m, 2 ≤ m → x ^ m = 0 := fun hn' m hm =>
    pow_eq_zero_of_le hm (by rw [pow_two, h2 hn'])
  rcases Nat.eq_zero_or_pos l with rfl | hl0
  · rcases eq_or_lt_of_le (Nat.succ_le_of_lt hn2) with h | h
    · rw [hx2 h.symm _ (by omega), zero_mul, zero_mul]
    · rw [hx3 _ (by omega), zero_mul, zero_mul]
  · rcases eq_or_lt_of_le (show l ≤ n by omega) with rfl | hln
    · rcases eq_or_lt_of_le (Nat.succ_le_of_lt hn2) with h | h
      · rw [hx2 h.symm l (by omega), mul_zero]
      · rw [hx3 l (by omega), mul_zero]
    · have hsplit : x ^ (n - l) * y * x ^ l =
          x ^ (n - l - 1) * (x * y * x) * x ^ (l - 1) := by
        obtain ⟨a, ha⟩ : ∃ a, n - l = a + 1 := ⟨n - l - 1, by omega⟩
        obtain ⟨b, rfl⟩ : ∃ b, l = b + 1 := ⟨l - 1, by omega⟩
        rw [ha, Nat.add_sub_cancel, Nat.add_sub_cancel, pow_succ, pow_succ']
        simp only [mul_assoc]
      rw [hsplit, hxyx, mul_zero, zero_mul]

section Relations

variable (hN : 3 ≤ N) (q : ℂˣ)
include hN

theorem torus_lowering (i j : Fin (N / 2)) :
    (torus q i : Matrix (Fin N) (Fin N) ℂ) * lowering j *
        (((torus q i)⁻¹ : (Matrix (Fin N) (Fin N) ℂ)ˣ) : Matrix (Fin N) (Fin N) ℂ) =
      (((q ^ (cartanDatum N).d i) ^ (-(cartanDatum N).cartan i j) : ℂˣ) : ℂ) • lowering j := by
  simp only [val_torus, val_inv_torus, lowering, mul_add, add_mul, smul_add,
    Matrix.diagonal_mul_single_eq, Matrix.single_mul_diagonal_eq, Matrix.smul_single, smul_eq_mul,
    mul_one, coroot_rev, ← Units.val_mul, ← zpow_neg, ← zpow_add, ← zpow_natCast, ← zpow_mul,
    mul_neg]
  congr 4 <;> have := coroot_sub hN i j <;> omega

theorem torus_raising (i j : Fin (N / 2)) :
    (torus q i : Matrix (Fin N) (Fin N) ℂ) * raising q j *
        (((torus q i)⁻¹ : (Matrix (Fin N) (Fin N) ℂ)ˣ) : Matrix (Fin N) (Fin N) ℂ) =
      (((q ^ (cartanDatum N).d i) ^ (cartanDatum N).cartan i j : ℂˣ) : ℂ) • raising q j := by
  simp only [raising, mul_smul_comm, smul_mul_assoc, smul_comm _ (raisingFactor q j)]
  congr 1
  simp only [val_torus, val_inv_torus, lowering_transpose, mul_add, add_mul, smul_add,
    Matrix.diagonal_mul_single_eq, Matrix.single_mul_diagonal_eq, Matrix.smul_single, smul_eq_mul,
    mul_one, coroot_rev, ← Units.val_mul, ← zpow_neg, ← zpow_add, ← zpow_natCast, ← zpow_mul]
  congr 4 <;> have := coroot_sub hN i j <;> omega

variable (hq : ¬ IsOfFinOrder q)
include hq

omit hN in
theorem zpow_sub_inv_ne_zero {m : ℕ} (hm : 0 < m) :
    ((q ^ m : ℂˣ) : ℂ) - (((q ^ m)⁻¹ : ℂˣ) : ℂ) ≠ 0 := by
  intro h
  refine hq (isOfFinOrder_iff_pow_eq_one.2 ⟨m + m, by omega, ?_⟩)
  have h2 : q ^ m = (q ^ m)⁻¹ := Units.ext (sub_eq_zero.1 h)
  rw [pow_add]
  nth_rw 1 [h2]
  rw [inv_mul_cancel]

omit hN hq in
theorem raisingFactor_mul (i : Fin (N / 2)) :
    (((q ^ (cartanDatum N).d i : ℂˣ) : ℂ) - (((q ^ (cartanDatum N).d i)⁻¹ : ℂˣ) : ℂ)) *
        raisingFactor q i =
      (if N % 2 = 1 then ((q ^ 2 : ℂˣ) : ℂ) - (((q ^ 2)⁻¹ : ℂˣ) : ℂ)
        else (q : ℂ) - ((q⁻¹ : ℂˣ) : ℂ)) := by
  rw [cartanDatum_d, raisingFactor]
  have := q.ne_zero
  split_ifs <;> first | omega | (simp [pow_two]; try field_simp; try ring)

theorem raising_lowering_commutator (i : Fin (N / 2)) :
    raising q i * lowering i - lowering i * raising q i =
      (((q ^ (cartanDatum N).d i : ℂˣ) : ℂ) - (((q ^ (cartanDatum N).d i)⁻¹ : ℂˣ) : ℂ))⁻¹ •
        ((torus q i : Matrix (Fin N) (Fin N) ℂ) -
          (((torus q i)⁻¹ : (Matrix (Fin N) (Fin N) ℂ)ˣ) : Matrix (Fin N) (Fin N) ℂ)) := by
  have hd := zpow_sub_inv_ne_zero q hq ((cartanDatum N).d_pos i)
  rw [eq_inv_smul_iff₀ hd]
  simp only [raising, smul_mul_assoc, mul_smul_comm, ← smul_sub,
    transpose_lowering_commutator hN, smul_smul, raisingFactor_mul q, val_torus,
    val_inv_torus, ← Matrix.diagonal_smul, Matrix.diagonal_sub]
  congr 1
  funext j
  simp only [Pi.smul_apply, smul_eq_mul, weightExponent]
  rcases coroot_eq hN i j with h | h | h <;> split_ifs <;>
    simp [h, pow_two, zpow_neg]

omit hq in
theorem raising_lowering_comm {i j : Fin (N / 2)} (h : i ≠ j) :
    raising q i * lowering j = lowering j * raising q i := by
  simp only [raising, smul_mul_assoc, mul_smul_comm, transpose_lowering_mul_lowering hN h]

omit hq in
theorem serre_lowering (v : ℂˣ) {i j : Fin (N / 2)} (h : i ≠ j) :
    qSerre ℂ v ((cartanDatum N).serreExp i j) (lowering i) (lowering j) = 0 := by
  obtain ⟨h0, h2, -⟩ := serreExp_cases hN i j h
  exact smul_qSerre_eq_zero v h0 _ _ (lowering_triple hN i i) (lowering_triple hN i j)
    (fun h1 => lowering_commute hN h h1) fun hn => lowering_sq hN (h2 hn)

omit hq in
theorem serre_raising (v : ℂˣ) {i j : Fin (N / 2)} (h : i ≠ j) :
    qSerre ℂ v ((cartanDatum N).serreExp i j) (raising q i) (raising q j) = 0 := by
  obtain ⟨h0, h2, -⟩ := serreExp_cases hN i j h
  refine smul_qSerre_eq_zero v h0 _ _ ?_ ?_ (fun h1 => ?_) (fun hn => ?_) <;>
    simp only [raising, smul_mul_assoc, mul_smul_comm, ← Matrix.transpose_mul]
  · rw [← mul_assoc, lowering_triple hN i i]
    simp
  · rw [← mul_assoc, lowering_triple hN i j]
    simp
  · rw [lowering_commute hN h h1, smul_comm]
  · rw [lowering_sq hN (h2 hn)]
    simp

end Relations

/-- The quantum deformation `V_q` of the vector representation of `so(N)`, for `q` not a root
of unity: the module of the quantum group of type `B_l` or `D_l`, `l = N / 2`, with torus the
root lattice, on `ℂ ^ N`, as an algebra map to the matrices.  `E_i`, `F_i` and `K_i` go to
`soVectorColour.raising`, `soVectorColour.lowering` and `soVectorColour.torus`. -/
noncomputable def quantumRep (hN : 3 ≤ N) (q : ℂˣ) (hq : ¬ IsOfFinOrder q) :
    Uq ℂ q (RootDatum.rootLattice (cartanDatum N)) →ₐ[ℂ] Matrix (Fin N) (Fin N) ℂ :=
  Uq.liftRootLattice (raising q) lowering (torus q) (torus_comm q) (torus_raising hN q)
    (torus_lowering hN q) (raising_lowering_commutator hN q hq)
    (fun _ _ h => raising_lowering_comm hN q h) (fun _ _ h => serre_raising hN q _ h)
    (fun _ _ h => serre_lowering hN _ h)

/-- The complex number `x` is a value on the oriented framed link `L` in the 3-sphere of the
normalised invariant of links coloured by the vector representation of `so(N)`.  The unit `s`
is a root of `q`, `s ^ D = q` with `D` the determinant of the Cartan matrix; `V_q` is irreducible
of highest weight `wt`; and `x` is the value of Reshetikhin and Turaev on `L` with every
component coloured by `V_q`, divided by the value on the unknot with framing zero so coloured,
which is not zero. -/
def IsNormalisedValue (hN : 3 ≤ N) (q s : ℂˣ) {m : ℕ}
    (L : Knot.IntFramedLink (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) m) (x : ℂ) :
    Prop :=
  s ^ (cartanDatum N).index = q ∧
    ∃ (h : ¬ IsOfFinOrder (s ^ (cartanDatum N).index)) (wt : Fin (N / 2) → ℤ) (y u : ℂ),
      IsLinkValue.IsHighestWeightSum (cartanDatum N) s
          (quantumRep hN (s ^ (cartanDatum N).index) h) (fun _ => wt) ∧
        IsLinkValue (cartanDatum N) s L (fun _ => wt) y ∧
          IsLinkValue (cartanDatum N) s
            (⟨Knot.unknot.toSphere, fun _ => 0⟩ :
              Knot.IntFramedLink (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1)
            (fun _ => wt) u ∧
            u ≠ 0 ∧ x = y / u

end soVectorColour

/-- The vector representation of `so(N)`, `N ≥ 3`, as a colour, for a complex number `q` that
is not a root of unity: the representation, its quantum deformation and the normalised link
invariant that it gives, in this order.

* The vector (standard, defining) representation `V = ℂ ^ N` of the Lie algebra `so(N)` of
  skew-symmetric complex matrices, which act on column vectors by multiplication.
* The colour `V_q` (`soVectorColour.quantumRep`): the quantum deformation of `V`, the module of
  the quantum group of `so(N)` on a space of dimension `N`.
* The invariant (`soVectorColour.IsNormalisedValue`): the relation between a root `s` of `q`, an
  oriented framed link in the 3-sphere and its values under the invariant of Reshetikhin and
  Turaev with every component coloured by `V_q`, divided by the value on the unknot.

See more: cdm-vassiliev-book p.60
See more: cdm-vassiliev-book p.60
Convention: N ≥ 3, where the source says all N; so(4) is semisimple; the value is (V, V_q, normalised invariant); V_q is written in a basis of weight vectors, in which the invariant symmetric form is anti-diagonal; s is a root of q, s ^ D = q, D the Cartan determinant; the unknot has framing zero. -/
noncomputable def soVectorColour (N : ℕ) (hN : 3 ≤ N) (q : ℂˣ) (hq : ¬ IsOfFinOrder q) :
    (LieAlgebra.Orthogonal.so (Fin N) ℂ →ₗ⁅ℂ⁆ Module.End ℂ (Fin N → ℂ)) ×
      (Uq ℂ q (RootDatum.rootLattice (soVectorColour.cartanDatum N)) →ₐ[ℂ]
          Matrix (Fin N) (Fin N) ℂ) ×
        (ℂˣ → ∀ {m : ℕ},
          Knot.IntFramedLink (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) m →
            ℂ → Prop) :=
  (LieModule.toEnd ℂ (LieAlgebra.Orthogonal.so (Fin N) ℂ) (Fin N → ℂ),
    soVectorColour.quantumRep hN q hq,
    fun s _ L x => soVectorColour.IsNormalisedValue hN q s L x)

end QuantumInvariant
