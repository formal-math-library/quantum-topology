import Canon.RingTheory.FilteredAlgebra.AssociatedGraded
import Canon.Lemmas.RingTheory.AlgebraFiltration
import Canon.RingTheory.FilteredRing.AssociatedGraded
import Mathlib.RingTheory.Congruence.Hom
import Mathlib.RingTheory.Polynomial.Basic

/-!
# Tests for filtered algebras and their associated graded algebras

For `AlgebraFiltration`: the degree filtration of a polynomial ring and the filtration with all
pieces the whole algebra are filtrations; families of submodules that miss the unit, do not
exhaust the algebra or are not multiplicative are not; a filtration of an algebra is the same as
an exhaustive ring filtration by submodules in Mathlib's sense.

For `AlgebraFiltration.gradedPiece`: the piece of degree `0` is `F₀`, the piece of degree `n + 1`
is `Fₙ₊₁ / Fₙ`, the associated graded algebra is the direct sum of its pieces, and the product of
the classes of `x ∈ Fₙ` and `y ∈ Fₖ` is the class of `x * y` in degree `n + k`. For the degree
filtration of a polynomial ring the piece of degree `n` is free of rank one on the class of `Xⁿ`,
and lower order terms do not change the class of a polynomial. The algebra agrees with the
associated graded ring `FilteredRing.AssociatedGraded` of the underlying ring filtration.
-/

namespace AlgebraFiltration

open Polynomial

variable {C A : Type*} [CommRing C] [Ring A] [Algebra C A] (F : AlgebraFiltration C A)

/-! ### Filtrations of an algebra -/

/-- Example: the degree filtration of a polynomial ring, whose piece of index `n` consists of the
polynomials of degree at most `n`. -/
noncomputable def polynomialDegree (C : Type*) [CommRing C] : AlgebraFiltration C C[X] where
  piece n := degreeLE C n
  mono _ _ h := degreeLE_mono (WithBot.coe_le_coe.2 h)
  one_mem := mem_degreeLE.2 degree_one_le
  mul_mem hx hy := mem_degreeLE.2 <| (degree_mul_le _ _).trans <| by
    rw [Nat.cast_add]
    exact add_le_add (mem_degreeLE.1 hx) (mem_degreeLE.1 hy)
  exhaustive p := ⟨p.natDegree, mem_degreeLE.2 degree_le_natDegree⟩

/-- Example: the filtration all of whose pieces are the whole algebra. -/
def whole (C A : Type*) [CommRing C] [Ring A] [Algebra C A] : AlgebraFiltration C A where
  piece _ := ⊤
  mono _ _ _ := le_rfl
  one_mem := Submodule.mem_top
  mul_mem _ _ := Submodule.mem_top
  exhaustive _ := ⟨0, Submodule.mem_top⟩

/-- Example: the polynomials of degree at most `n` are the pieces of a filtration of the
polynomial ring. -/
theorem exists_piece_eq_degreeLE (C : Type*) [CommRing C] :
    ∃ F : AlgebraFiltration C C[X], ∀ n : ℕ, F.piece n = degreeLE C n :=
  ⟨polynomialDegree C, fun _ => rfl⟩

/-- Example: every algebra has the filtration all of whose pieces are the whole algebra. -/
theorem exists_piece_eq_top : ∃ F : AlgebraFiltration C A, ∀ n : ℕ, F.piece n = ⊤ :=
  ⟨whole C A, fun _ => rfl⟩

/-- The scalars lie in the piece of index `0`. -/
theorem algebraMap_mem_piece_zero (c : C) : algebraMap C A c ∈ F.piece 0 := by
  rw [Algebra.algebraMap_eq_smul_one]
  exact Submodule.smul_mem _ c F.one_mem

/-- The piece of index `0` lies in every piece. -/
theorem piece_zero_le (n : ℕ) : F.piece 0 ≤ F.piece n :=
  F.mono n.zero_le

/-- The source's `Fᵢ ∗ Fⱼ ⊆ Fᵢ₊ⱼ`, for the product of submodules. -/
theorem piece_mul_le (n k : ℕ) : F.piece n * F.piece k ≤ F.piece (n + k) :=
  Submodule.mul_le.2 fun _ hx _ hy => F.mul_mem hx hy

/-- The `k`-th power of an element of the piece of index `n` lies in the piece of index
`k * n`. -/
theorem pow_mem_piece {n : ℕ} {x : A} (hx : x ∈ F.piece n) (k : ℕ) : x ^ k ∈ F.piece (k * n) := by
  induction k with
  | zero => rw [pow_zero, Nat.zero_mul]; exact F.one_mem
  | succ k ih => rw [pow_succ, Nat.succ_mul]; exact F.mul_mem ih hx

/-- The pieces exhaust the algebra. -/
theorem iSup_piece : ⨆ n, F.piece n = ⊤ := by
  refine eq_top_iff.2 fun x _ => ?_
  obtain ⟨n, hn⟩ := F.exhaustive x
  exact Submodule.mem_iSup_of_mem n hn

/-- The piece of index `0` is a subalgebra. -/
theorem exists_subalgebra_piece_zero : ∃ S : Subalgebra C A, Subalgebra.toSubmodule S = F.piece 0 :=
  ⟨{ F.piece 0 with
      mul_mem' := fun hx hy => F.mul_mem (n := 0) (k := 0) hx hy
      algebraMap_mem' := F.algebraMap_mem_piece_zero }, rfl⟩

/-- The pieces of a filtration of an algebra form a ring filtration in Mathlib's sense. -/
instance isRingFiltration_piece :
    IsRingFiltration F.piece fun n => ⨆ i, ⨆ (_ : i < n), F.piece i where
  mono := F.mono
  is_le h := le_iSup₂_of_le _ h le_rfl
  is_sup _ _ h := iSup₂_le h
  one_mem := F.one_mem
  mul_mem _ _ _ _ hx hy := F.mul_mem hx hy

/-- A family of submodules is the family of pieces of a filtration of the algebra exactly when it
is increasing, contains the unit in index `0`, is multiplicative and exhausts the algebra. -/
theorem exists_piece_eq_iff (P : ℕ → Submodule C A) :
    (∃ F : AlgebraFiltration C A, F.piece = P) ↔
      Monotone P ∧ SetLike.GradedMonoid P ∧ ⨆ n, P n = ⊤ := by
  constructor
  · rintro ⟨F, rfl⟩
    exact ⟨F.mono, { one_mem := F.one_mem, mul_mem := fun _ _ _ _ hx hy => F.mul_mem hx hy },
      F.iSup_piece⟩
  · rintro ⟨hmono, hgm, htop⟩
    refine ⟨⟨P, hmono, hgm.one_mem, fun hx hy => hgm.mul_mem hx hy, fun x => ?_⟩, rfl⟩
    have hx : x ∈ ⨆ n, P n := htop ▸ Submodule.mem_top
    exact (Submodule.mem_iSup_of_directed P hmono.directed_le).1 hx

/-- Non-example: the polynomials of degree at most `⌈n / 2⌉` do not form a filtration of `ℚ[X]`:
`X` has index `1` and `X * X` does not have index `2`. -/
theorem not_exists_piece_eq_degreeLE_half :
    ¬ ∃ F : AlgebraFiltration ℚ ℚ[X], ∀ n : ℕ, F.piece n = degreeLE ℚ ((n + 1) / 2 : ℕ) := by
  rintro ⟨F, hF⟩
  have hX : (X : ℚ[X]) ∈ F.piece 1 := by
    rw [hF]
    exact mem_degreeLE.2 degree_X_le
  have h := F.mul_mem hX hX
  rw [hF, mem_degreeLE, ← sq, degree_X_pow] at h
  exact absurd (WithBot.coe_le_coe.1 h) (by norm_num)

/-- Non-example: the constant polynomials alone do not form a filtration of `ℚ[X]`, which they
do not exhaust. -/
theorem not_exists_piece_eq_degreeLE_zero :
    ¬ ∃ F : AlgebraFiltration ℚ ℚ[X], ∀ n : ℕ, F.piece n = degreeLE ℚ 0 := by
  rintro ⟨F, hF⟩
  obtain ⟨n, hn⟩ := F.exhaustive X
  rw [hF, mem_degreeLE, degree_X] at hn
  exact absurd hn (by decide)

/-- Non-example: no filtration of `ℚ` has piece of index `0` equal to zero, because that piece
contains the unit. -/
theorem not_exists_piece_zero_eq_bot : ¬ ∃ F : AlgebraFiltration ℚ ℚ, F.piece 0 = ⊥ := by
  rintro ⟨F, hF⟩
  have h := F.one_mem
  rw [hF, Submodule.mem_bot] at h
  exact one_ne_zero h

/-- Non-example: no filtration of `ℚ[X]` has the whole algebra in index `0` and only the
constants in index `1`, because the pieces increase. -/
theorem not_exists_piece_decreasing :
    ¬ ∃ F : AlgebraFiltration ℚ ℚ[X], F.piece 0 = ⊤ ∧ F.piece 1 = degreeLE ℚ 0 := by
  rintro ⟨F, h0, h1⟩
  have hX : (X : ℚ[X]) ∈ F.piece 1 := F.piece_zero_le 1 (h0 ▸ Submodule.mem_top)
  rw [h1, mem_degreeLE, degree_X] at hX
  exact absurd hX (by decide)

/-! ### The pieces of the associated graded algebra -/

/-- The class of an element of `Fₙ` lies in the piece of degree `n`. -/
theorem gradedProj_mem (n : ℕ) (x : F.piece n) : F.gradedProj n x ∈ F.gradedPiece n :=
  F.gradedProj_mem_gradedPiece x

/-- The source's `G₀ = F₀ / F₋₁` with `F₋₁ = 0`: the piece of degree `0` is `F₀`, through the
class map. -/
theorem exists_gradedPiece_zero_equiv :
    ∃ e : F.piece 0 ≃ₗ[C] F.gradedPiece 0,
      ∀ x, (e x : F.AssociatedGraded) = F.gradedProj 0 x :=
  ⟨LinearEquiv.ofInjective (F.gradedProj 0) F.gradedProj_zero_injective, fun _ => rfl⟩

/-- The source's `Gᵢ = Fᵢ / Fᵢ₋₁` for `i = n + 1`: the piece of degree `n + 1` is the quotient of
`Fₙ₊₁` by `Fₙ`, through the class map. -/
theorem exists_gradedPiece_succ_equiv (n : ℕ) :
    ∃ e : (F.piece (n + 1) ⧸ (F.piece n).comap (F.piece (n + 1)).subtype) ≃ₗ[C]
        F.gradedPiece (n + 1),
      ∀ x, (e (Submodule.Quotient.mk x) : F.AssociatedGraded) = F.gradedProj (n + 1) x :=
  ⟨(Submodule.quotEquivOfEq _ _ (F.ker_gradedProj_succ n).symm).trans
    (F.gradedProj (n + 1)).quotKerEquivRange, fun _ => rfl⟩

/-- The class in degree `n + 1` of an element of `Fₙ₊₁` is zero exactly when the element lies in
`Fₙ`. -/
theorem gradedProj_succ_eq_zero_iff_mem {n : ℕ} (x : F.piece (n + 1)) :
    F.gradedProj (n + 1) x = 0 ↔ (x : A) ∈ F.piece n :=
  F.gradedProj_succ_eq_zero_iff x

/-- The class in degree `0` of a nonzero element of `F₀` is nonzero. -/
theorem gradedProj_zero_ne_zero {x : F.piece 0} (hx : x ≠ 0) : F.gradedProj 0 x ≠ 0 :=
  (map_ne_zero_iff _ F.gradedProj_zero_injective).2 hx

/-- The source's `G = ⊕ Gᵢ`: the associated graded algebra is the direct sum of its pieces. -/
theorem isInternal : DirectSum.IsInternal F.gradedPiece :=
  F.isInternal_gradedPiece

/-- The product of the associated graded algebra is induced by that of the algebra: the classes
of `x ∈ Fₙ` and `y ∈ Fₖ` multiply to the class of `x * y` in degree `n + k`. -/
theorem gradedProj_mul_gradedProj {n k : ℕ} (x : F.piece n) (y : F.piece k) :
    F.gradedProj n x * F.gradedProj k y = F.gradedProj (n + k) ⟨x * y, F.mul_mem x.2 y.2⟩ :=
  F.gradedProj_mul x y

/-- The class of `x * y` in degree `n + k` is determined by the classes of `x` in degree `n` and
of `y` in degree `k`. -/
theorem gradedProj_mul_congr {n k : ℕ} {x x' : F.piece n} {y y' : F.piece k}
    (hx : F.gradedProj n x = F.gradedProj n x') (hy : F.gradedProj k y = F.gradedProj k y') :
    F.gradedProj (n + k) ⟨x * y, F.mul_mem x.2 y.2⟩ =
      F.gradedProj (n + k) ⟨x' * y', F.mul_mem x'.2 y'.2⟩ := by
  rw [← gradedProj_mul, ← gradedProj_mul, hx, hy]

/-- The source's maps `Gᵢ ⊗ Gⱼ → Gᵢ₊ⱼ`: the product of the pieces of degrees `n` and `k` lies in
the piece of degree `n + k`. -/
theorem gradedPiece_mul_le (n k : ℕ) :
    F.gradedPiece n * F.gradedPiece k ≤ F.gradedPiece (n + k) :=
  Submodule.mul_le.2 fun _ ha _ hb => F.mul_mem_gradedPiece ha hb

/-- The unit of the associated graded algebra is the class of the unit, in degree `0`. -/
theorem gradedProj_zero_one : F.gradedProj 0 ⟨1, F.one_mem⟩ = 1 :=
  F.gradedProj_one

/-- The scalars of the associated graded algebra lie in the piece of degree `0`. -/
theorem algebraMap_mem_gradedPiece_zero (c : C) :
    algebraMap C F.AssociatedGraded c ∈ F.gradedPiece 0 := by
  rw [algebraMap_eq_gradedProj]
  exact Submodule.smul_mem _ c (F.gradedProj_mem_gradedPiece _)

/-- An element that lies in two pieces of different degrees is zero. -/
theorem eq_zero_of_mem_gradedPiece_of_mem_gradedPiece {n k : ℕ} (hnk : n ≠ k)
    {a : F.AssociatedGraded} (hn : a ∈ F.gradedPiece n) (hk : a ∈ F.gradedPiece k) : a = 0 :=
  (F.iSupIndep_gradedPiece.pairwiseDisjoint hnk).le_bot ⟨hn, hk⟩

/-! ### The degree filtration of a polynomial ring -/

section Polynomial

variable (C)

theorem X_pow_mem_polynomialDegree (n : ℕ) : (X : C[X]) ^ n ∈ (polynomialDegree C).piece n :=
  mem_degreeLE.2 (degree_X_pow_le n)

/-- The class of `Xⁿ` in the piece of degree `n` of the associated graded algebra of `C[X]`. -/
noncomputable def symbolXPow (n : ℕ) : (polynomialDegree C).AssociatedGraded :=
  (polynomialDegree C).gradedProj n ⟨X ^ n, X_pow_mem_polynomialDegree C n⟩

/-- Value: the class of `Xⁿ` in degree `n + 1` is zero. -/
theorem gradedProj_succ_X_pow (n : ℕ) :
    (polynomialDegree C).gradedProj (n + 1)
      ⟨X ^ n, (polynomialDegree C).mono n.le_succ (X_pow_mem_polynomialDegree C n)⟩ = 0 :=
  (polynomialDegree C).gradedProj_succ_of_mem (X_pow_mem_polynomialDegree C n)

/-- Value: the classes of the powers of `X` multiply as the powers do. -/
theorem symbolXPow_mul (n k : ℕ) : symbolXPow C n * symbolXPow C k = symbolXPow C (n + k) := by
  rw [symbolXPow, symbolXPow, gradedProj_mul]
  exact congrArg _ (Subtype.ext (pow_add X n k).symm)

/-- Value: the class in degree `n` of a polynomial of degree at most `n` is its coefficient of
`Xⁿ` times the class of `Xⁿ`: lower order terms do not contribute. -/
theorem gradedProj_eq_coeff_smul (n : ℕ) (p : (polynomialDegree C).piece n) :
    (polynomialDegree C).gradedProj n p = (p : C[X]).coeff n • symbolXPow C n := by
  have hp : Polynomial.degree (p : C[X]) ≤ n := mem_degreeLE.1 p.2
  rw [symbolXPow, ← map_smul]
  rcases n with _ | n
  · refine congrArg _ (Subtype.ext ?_)
    change (p : C[X]) = (p : C[X]).coeff 0 • (X : C[X]) ^ 0
    rw [pow_zero, smul_eq_C_mul, mul_one]
    exact eq_C_of_degree_le_zero hp
  · rw [gradedProj_succ_eq_iff, Submodule.coe_smul]
    refine mem_degreeLE.2 ((degree_le_iff_coeff_zero _ _).2 fun k hk => ?_)
    have hk' : n < k := WithBot.coe_lt_coe.1 hk
    rw [coeff_sub, coeff_smul, coeff_X_pow, smul_eq_mul]
    split_ifs with h
    · rw [h, mul_one, sub_self]
    · rw [mul_zero, sub_zero]
      have hlt : n + 1 < k := by omega
      exact coeff_eq_zero_of_degree_lt (hp.trans_lt (WithBot.coe_lt_coe.2 hlt))

/-- Value: a scalar multiple of the class of `Xⁿ` vanishes only if the scalar does, so the piece
of degree `n` is free of rank one on the class of `Xⁿ`. -/
theorem smul_symbolXPow_eq_zero_iff (n : ℕ) (c : C) : c • symbolXPow C n = 0 ↔ c = 0 := by
  refine ⟨fun h => ?_, fun h => by rw [h, zero_smul]⟩
  rw [symbolXPow, ← map_smul] at h
  rcases n with _ | n
  · have h0 : c • (X : C[X]) ^ 0 = 0 := congrArg Subtype.val
      ((polynomialDegree C).gradedProj_zero_injective (h.trans (map_zero _).symm))
    rw [pow_zero, smul_eq_C_mul, mul_one] at h0
    exact C_eq_zero.1 h0
  · rw [gradedProj_succ_eq_zero_iff, Submodule.coe_smul] at h
    have hc := coeff_eq_zero_of_degree_lt (n := n + 1)
      ((mem_degreeLE.1 h).trans_lt (WithBot.coe_lt_coe.2 n.lt_succ_self))
    rwa [coeff_smul, coeff_X_pow, if_pos rfl, smul_eq_mul, mul_one] at hc

/-- Value: the piece of degree `n` of the associated graded algebra of `C[X]` is spanned by the
class of `Xⁿ`. -/
theorem gradedPiece_polynomialDegree (n : ℕ) :
    (polynomialDegree C).gradedPiece n = Submodule.span C {symbolXPow C n} := by
  refine le_antisymm ?_ (Submodule.span_le.2 ?_)
  · rintro _ ⟨p, rfl⟩
    rw [gradedProj_eq_coeff_smul]
    exact Submodule.smul_mem _ _ (Submodule.subset_span rfl)
  · rintro _ rfl
    exact (polynomialDegree C).gradedProj_mem_gradedPiece _

/-- Value: over a nontrivial ring the class of `Xⁿ` in degree `n` is not zero. -/
theorem symbolXPow_ne_zero [Nontrivial C] (n : ℕ) : symbolXPow C n ≠ 0 := fun h =>
  one_ne_zero ((smul_symbolXPow_eq_zero_iff C n 1).1 (by rw [one_smul, h]))

/-- Non-example: over a nontrivial ring the class of `Xⁿ` lies in no piece of degree other than
`n`. -/
theorem symbolXPow_notMem_gradedPiece [Nontrivial C] {n k : ℕ} (hnk : n ≠ k) :
    symbolXPow C n ∉ (polynomialDegree C).gradedPiece k := fun h =>
  symbolXPow_ne_zero C n ((polynomialDegree C).eq_zero_of_mem_gradedPiece_of_mem_gradedPiece hnk
    ((polynomialDegree C).gradedProj_mem_gradedPiece _) h)

/-- Non-example: over a nontrivial ring the sum of the classes of `1` and of `X`, of degrees `0`
and `1`, lies in no piece. -/
theorem symbolXPow_zero_add_one_notMem_gradedPiece [Nontrivial C] (k : ℕ) :
    symbolXPow C 0 + symbolXPow C 1 ∉ (polynomialDegree C).gradedPiece k := fun h =>
  ((polynomialDegree C).eq_zero_or_eq_zero_of_add_mem_gradedPiece zero_ne_one
    ((polynomialDegree C).gradedProj_mem_gradedPiece _)
    ((polynomialDegree C).gradedProj_mem_gradedPiece _) h).elim
    (symbolXPow_ne_zero C 0) (symbolXPow_ne_zero C 1)

/-- Value: in degree `2` the class of `(X + 1) * (X - 1)` is the class of `X²`. -/
theorem gradedProj_X_add_one_mul_X_sub_one :
    (polynomialDegree ℚ).gradedProj 2 ⟨(X + 1) * (X - 1), (polynomialDegree ℚ).mul_mem
      (n := 1) (k := 1) (mem_degreeLE.2 (degree_X_add_C (1 : ℚ)).le)
      (mem_degreeLE.2 (degree_X_sub_C (1 : ℚ)).le)⟩ = symbolXPow ℚ 2 := by
  rw [gradedProj_eq_coeff_smul]
  have h : ((X + 1) * (X - 1) : ℚ[X]).coeff 2 = 1 := by
    rw [show ((X + 1) * (X - 1) : ℚ[X]) = X ^ 2 - 1 by ring, coeff_sub, coeff_X_pow, if_pos rfl,
      coeff_one, if_neg (by norm_num), sub_zero]
  rw [h, one_smul]

end Polynomial

/-! ### The filtration with all pieces the whole algebra -/

/-- Value: for the filtration all of whose pieces are the whole algebra, the pieces of positive
degree of the associated graded algebra are zero. -/
theorem gradedPiece_whole_succ (n : ℕ) : (whole C A).gradedPiece (n + 1) = ⊥ := by
  refine (Submodule.eq_bot_iff _).2 ?_
  rintro _ ⟨x, rfl⟩
  exact (gradedProj_succ_eq_zero_iff _ x).2 Submodule.mem_top

/-- Value: for the filtration all of whose pieces are the whole algebra, the piece of degree `0`
is the whole associated graded algebra. -/
theorem gradedPiece_whole_zero : (whole C A).gradedPiece 0 = ⊤ := by
  rw [← (whole C A).iSup_gradedPiece]
  refine le_antisymm (le_iSup _ 0) (iSup_le fun n => ?_)
  rcases n with _ | n
  · exact le_rfl
  · rw [gradedPiece_whole_succ]
    exact bot_le

/-! ### Agreement with the associated graded ring of a ring filtration -/

/-- The additive subgroups underlying the pieces of a filtration of an algebra form a ring
filtration in Mathlib's sense. -/
instance isRingFiltration_toAddSubgroup :
    IsRingFiltration (fun n => (F.piece n).toAddSubgroup)
      fun n => ⨆ i, ⨆ (_ : i < n), (F.piece i).toAddSubgroup where
  mono _ _ h _ hx := F.mono h hx
  is_le h := le_iSup₂_of_le _ h le_rfl
  is_sup _ _ h := iSup₂_le h
  one_mem := F.one_mem
  mul_mem _ _ _ _ hx hy := F.mul_mem hx hy

/-- The Rees algebra of a filtration of an algebra is the Rees ring of the underlying ring
filtration. -/
def reesEquiv : F.rees ≃+* FilteredRing.rees fun n => (F.piece n).toAddSubgroup where
  toFun p := ⟨p.1, p.2⟩
  invFun p := ⟨p.1, p.2⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_mul' _ _ := rfl
  map_add' _ _ := rfl

/-- The associated graded algebra of a filtration of an algebra is the associated graded ring
`FilteredRing.AssociatedGraded` of the underlying ring filtration, the class of `x ∈ Fₙ` in
degree `n` corresponding to its symbol `FilteredRing.symbol`. -/
theorem exists_ringEquiv_filteredRing :
    ∃ e : F.AssociatedGraded ≃+* FilteredRing.AssociatedGraded fun n => (F.piece n).toAddSubgroup,
      ∀ (n : ℕ) (x : F.piece n),
        e (F.gradedProj n x) = FilteredRing.symbol (fun n => (F.piece n).toAddSubgroup) n x := by
  have hX : F.reesEquiv F.reesX = FilteredRing.reesX fun n => (F.piece n).toAddSubgroup := rfl
  have hle : TwoSidedIdeal.span {F.reesX} ≤ (TwoSidedIdeal.span
      {FilteredRing.reesX fun n => (F.piece n).toAddSubgroup}).comap F.reesEquiv :=
    TwoSidedIdeal.span_le.2 fun x hx => by
      rw [Set.mem_singleton_iff.1 hx, SetLike.mem_coe, TwoSidedIdeal.mem_comap, hX]
      exact TwoSidedIdeal.subset_span rfl
  have hge : TwoSidedIdeal.span {FilteredRing.reesX fun n => (F.piece n).toAddSubgroup} ≤
      (TwoSidedIdeal.span {F.reesX}).comap F.reesEquiv.symm :=
    TwoSidedIdeal.span_le.2 fun x hx => by
      rw [Set.mem_singleton_iff.1 hx, SetLike.mem_coe, TwoSidedIdeal.mem_comap, ← hX,
        RingEquiv.symm_apply_apply]
      exact TwoSidedIdeal.subset_span rfl
  have h : (TwoSidedIdeal.span {F.reesX}).ringCon = (TwoSidedIdeal.span
      {FilteredRing.reesX fun n => (F.piece n).toAddSubgroup}).ringCon.comap F.reesEquiv :=
    RingCon.ext fun x y => by
      rw [RingCon.comap_rel, TwoSidedIdeal.rel_iff, TwoSidedIdeal.rel_iff, ← map_sub]
      refine ⟨fun hxy => (TwoSidedIdeal.mem_comap _).1 (hle hxy), fun hxy => ?_⟩
      have := (TwoSidedIdeal.mem_comap _).1 (hge hxy)
      rwa [RingEquiv.symm_apply_apply] at this
  exact ⟨RingCon.congr F.reesEquiv h, fun _ _ => rfl⟩

end AlgebraFiltration
