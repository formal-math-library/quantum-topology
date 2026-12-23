import Canon.Lemmas.ComplementaryLemmas.NilHecke.ActionRelations
import Canon.Lemmas.ComplementaryLemmas.NilHecke.FreeModules
import Canon.Lemmas.ComplementaryLemmas.NilHecke.RankCondition
import Canon.Lemmas.ComplementaryLemmas.SlTwoInterval.Module
import Canon.RepresentationTheory.Categorification.TwoKacMoody.Representation.Simple
import Mathlib.Algebra.Category.ModuleCat.Algebra
import Mathlib.CategoryTheory.Center.Linear

noncomputable section

open CategoryTheory Bicategory TensorProduct QuiverHecke

namespace TwoKacMoody

universe u v

variable (k : Type*) [CommRing k]

/-- `L(m, n, i, λ) = 0` if `i > 0` and `r = 0`.
Catalogue: qt-con-the-bimodules-l-m-n-i-and-l-m-n-i. -/
theorem bimoduleL_eq_bot (m n i : ℕ) (l : ℤ) (hm : i ≤ m) (hn : i ≤ n) (hi : 0 < i)
    (hr : (m : ℤ) - n + l = 0) : bimoduleL k m n i l hm hn = ⊥ := by
  rw [bimoduleL, Submodule.span_eq_bot]
  rintro x ⟨w, -, w', -, μ, hμ, -⟩
  have := hμ.1
  exfalso; omega

/-- `L(m, n, i, λ) ⊆ L̄(m, n, i, λ)` (take `1 ∈ 0H^f` on both sides).
Catalogue: qt-con-the-bimodules-l-m-n-i-and-l-m-n-i. -/
theorem bimoduleL_le_bimoduleLBar (m n i : ℕ) (l : ℤ) (hm : i ≤ m) (hn : i ≤ n) :
    bimoduleL k m n i l hm hn ≤ bimoduleLBar k m n i l hm hn := by
  rw [bimoduleL, Submodule.span_le]
  rintro _ ⟨w, hw, w', hw', μ, hμ, rfl⟩
  refine Submodule.subset_span ⟨w, hw, w', hw', μ, hμ, 1, Subalgebra.one_mem _, 1,
    Subalgebra.one_mem _, ?_⟩
  rw [mul_one, one_mul]

/-- `L(m, n, 0, λ) = 0` if `r > 0`.
Catalogue: qt-con-the-bimodules-l-m-n-i-and-l-m-n-i. -/
theorem bimoduleL_zero_eq_bot (m n : ℕ) (l : ℤ) (hr : 0 < (m : ℤ) - n + l) :
    bimoduleL k m n 0 l (Nat.zero_le m) (Nat.zero_le n) = ⊥ := by
  rw [bimoduleL, Submodule.span_eq_bot]
  rintro x ⟨w, -, w', -, μ, hμ, -⟩
  have := hμ.1
  exfalso; omega

/-- `1 ⊗ 1 ∈ L(m, n, 0, λ)` if `r ≤ 0` (`w = w' = 1`, `μ = ∅`).
Catalogue: qt-con-the-bimodules-l-m-n-i-and-l-m-n-i. -/
theorem tmul_one_one_mem_bimoduleL_zero (m n : ℕ) (l : ℤ) (hr : (m : ℤ) - n + l ≤ 0) :
    BalancedTensor.tmul k _ 1 1 ∈ bimoduleL k m n 0 l (Nat.zero_le m) (Nat.zero_le n) := by
  have hw : ∀ m, reducedWord m (1 : Equiv.Perm (Fin m)) = [] := by
    intro m
    have h1 : firstDescent m 1 = none := by
      rw [firstDescent, List.find?_eq_none]
      intro j _
      split <;> simp only [Equiv.Perm.coe_one, id_eq, Fin.mk_lt_mk, add_lt_iff_neg_left,
        not_lt_zero, decide_false, Bool.false_eq_true, not_false_eq_true]
    unfold reducedWord
    generalize m * m = f
    cases f with
    | zero => rfl
    | succ f => simp only [reducedWordAux, h1]
  have hT : ∀ m, permT k m 1 = 1 := fun m => by rw [permT, hw]; rfl
  refine Submodule.subset_span ⟨1, fun j h _ => ?_, 1, fun j h _ => ?_,
    ⟨0, Nat.Partition.indiscrete 0⟩, ⟨by push_cast; omega,
      by simp only [Nat.Partition.partition_zero_parts, Multiset.card_zero, le_refl],
      by simp only [Nat.Partition.partition_zero_parts, Multiset.notMem_zero, IsEmpty.forall_iff,
        implies_true]⟩, ?_⟩
  · simp only [Equiv.Perm.coe_one, id_eq, Fin.lt_def, lt_add_iff_pos_right, Order.lt_one_iff]
  · simp only [inv_one, Equiv.Perm.coe_one, id_eq, Fin.lt_def,
      lt_add_iff_pos_right, Order.lt_one_iff]
  · rw [hT, hT, mul_one]
    simp only [shiftedMonomial, tsub_zero, MvPolynomial.msymm_zero, Finset.univ_eq_empty, zero_tsub,
      pow_zero, Finset.prod_const_one, mul_one, map_one, NilAffineHecke.poly_eq_ev,
      OneMemClass.coe_one]

/-- `s_1 s_2 ∈ S_3` has the reduced word `[0, 1]`, so `T_{s_1 s_2} = T_1 T_2`.
Catalogue: qt-con-the-bimodules-l-m-n-i-and-l-m-n-i. -/
theorem reducedWord_swap_swap :
    reducedWord 3 (Equiv.swap 0 1 * Equiv.swap 1 2) = [0, 1] := by
  decide

/-- `L([a,b],[a',b'],i,λ) = 0` if `i > 0` and `r = 0`.
Catalogue: qt-con-the-bimodules-l-m-n-i-and-l-m-n-i. -/
theorem relBimoduleL_eq_bot (m n a b a' b' i : ℕ) (l : ℤ) (ha : 1 ≤ a) (ha' : 1 ≤ a')
    (hb : b ≤ m) (hb' : b' ≤ n) (hi : i + a ≤ b + 1) (hi' : i + a' ≤ b' + 1) (h0 : 0 < i)
    (hr : ((b + 1 - a : ℕ) : ℤ) - (b' + 1 - a' : ℕ) + l = 0) :
    relBimoduleL k m n a b a' b' i l ha ha' hb hb' hi hi' = ⊥ := by
  rw [relBimoduleL, Submodule.span_eq_bot]
  rintro x ⟨w, -, w', -, μ, hμ, -⟩
  have := hμ.1
  exfalso; omega

/-- At `[1, m]`, `[1, n]` the relative `L` is `bimoduleL`: its image in `0H_m ⊗_{0H_i} 0H_n`.
Catalogue: qt-con-the-bimodules-l-m-n-i-and-l-m-n-i. -/
theorem relBimoduleL_one_map (m n i : ℕ) (l : ℤ) (hm : i ≤ m) (hn : i ≤ n) :
    (relBimoduleL k m n 1 m 1 n i l le_rfl le_rfl le_rfl le_rfl (by omega) (by omega)).map
        (BalancedTensor.map k (relNilHecke k m 1 m).val (relNilHecke k n 1 n).val
          (relShiftPairs_val k m n i hm hn)) =
      bimoduleL k m n i l hm hn := by
  rw [relBimoduleL, bimoduleL, Submodule.map_span]
  congr 1
  ext x
  constructor
  · rintro ⟨_, ⟨w, hw, w', hw', μ, hμ, rfl⟩, rfl⟩
    refine ⟨w, hw, w', hw', μ, hμ, ?_⟩
    rw [BalancedTensor.map_tmul, map_mul]
    simp only [Subalgebra.val_apply, relPermT_one]
    rfl
  · rintro ⟨w, hw, w', hw', μ, hμ, rfl⟩
    refine ⟨_, ⟨w, hw, w', hw', μ, hμ, rfl⟩, ?_⟩
    rw [BalancedTensor.map_tmul, map_mul]
    simp only [Subalgebra.val_apply, relPermT_one]
    rfl

/-- `L([a,b],[a',b'],i,λ) ⊆ L̄([a,b],[a',b'],i,λ)` (take `c = e = 1`).
Catalogue: qt-con-the-bimodules-l-m-n-i-and-l-m-n-i. -/
theorem relBimoduleL_le_relBimoduleLBar (m n a b a' b' i : ℕ) (l : ℤ) (ha : 1 ≤ a)
    (ha' : 1 ≤ a') (hb : b ≤ m) (hb' : b' ≤ n) (hi : i + a ≤ b + 1) (hi' : i + a' ≤ b' + 1) :
    relBimoduleL k m n a b a' b' i l ha ha' hb hb' hi hi' ≤
      relBimoduleLBar k m n a b a' b' i l ha ha' hb hb' hi hi' := by
  rw [relBimoduleL, Submodule.span_le]
  rintro _ ⟨w, hw, w', hw', μ, hμ, rfl⟩
  refine Submodule.subset_span ⟨w, hw, w', hw', μ, hμ, 1, Subalgebra.one_mem _, 1,
    Subalgebra.one_mem _, ?_⟩
  rw [mul_one, one_mul]

/-- `L̄([a,b],[a',b'],i,λ) = 0` if `i > 0` and `r = 0`.
Catalogue: qt-con-the-bimodules-l-m-n-i-and-l-m-n-i. -/
theorem relBimoduleLBar_eq_bot (m n a b a' b' i : ℕ) (l : ℤ) (ha : 1 ≤ a) (ha' : 1 ≤ a')
    (hb : b ≤ m) (hb' : b' ≤ n) (hi : i + a ≤ b + 1) (hi' : i + a' ≤ b' + 1) (h0 : 0 < i)
    (hr : ((b + 1 - a : ℕ) : ℤ) - (b' + 1 - a' : ℕ) + l = 0) :
    relBimoduleLBar k m n a b a' b' i l ha ha' hb hb' hi hi' = ⊥ := by
  rw [relBimoduleLBar, Submodule.span_eq_bot]
  rintro x ⟨w, -, w', -, μ, hμ, -⟩
  have := hμ.1
  exfalso; omega

/-- `0H^f_{[1,d]} = 0H^f_d` inside `0H_m`.
Catalogue: qt-con-the-bimodules-l-m-n-i-and-l-m-n-i. -/
theorem relFiniteNilHecke_one (m d : ℕ) : relFiniteNilHecke k m 1 d = finiteNilHecke k m d := by
  rw [relFiniteNilHecke, finiteNilHecke]
  congr 2
  ext j
  simp only [Set.mem_ofPred_eq, Set.mem_Iio]
  omega

/-- At `[1, m]`, `[1, n]` the relative `L̄` is `bimoduleLBar`: its image in
`0H_m ⊗_{0H_i} 0H_n`.
Catalogue: qt-con-the-bimodules-l-m-n-i-and-l-m-n-i. -/
theorem relBimoduleLBar_one_map (m n i : ℕ) (l : ℤ) (hm : i ≤ m) (hn : i ≤ n) :
    (relBimoduleLBar k m n 1 m 1 n i l le_rfl le_rfl le_rfl le_rfl (by omega) (by omega)).map
        (BalancedTensor.map k (relNilHecke k m 1 m).val (relNilHecke k n 1 n).val
          (relShiftPairs_val k m n i hm hn)) =
      bimoduleLBar k m n i l hm hn := by
  have hle : ∀ p d, d ≤ p → finiteNilHecke k p d ≤ relNilHecke k p 1 p := fun p d hd =>
    Algebra.adjoin_le fun x ⟨j, hj, hx⟩ => Algebra.subset_adjoin
      (Or.inr ⟨j, ⟨by omega, by simp only [Set.mem_Iio] at hj; omega⟩, hx⟩)
  rw [relBimoduleLBar, bimoduleLBar, Submodule.map_span]
  congr 1
  ext x
  constructor
  · rintro ⟨_, ⟨w, hw, w', hw', μ, hμ, c, hc, e, he, rfl⟩, rfl⟩
    rw [relFiniteNilHecke_one] at hc he
    refine ⟨w, hw, w', hw', μ, hμ, c, hc, e, he, ?_⟩
    rw [BalancedTensor.map_tmul, map_mul, map_mul, map_mul]
    simp only [Subalgebra.val_apply, relPermT_one]
    rfl
  · rintro ⟨w, hw, w', hw', μ, hμ, c, hc, e, he, rfl⟩
    refine ⟨_, ⟨w, hw, w', hw', μ, hμ, ⟨c, hle m _ (Nat.sub_le m i) hc⟩,
      (relFiniteNilHecke_one k m _).symm ▸ hc, ⟨e, hle n _ (Nat.sub_le n i) he⟩,
      (relFiniteNilHecke_one k n _).symm ▸ he, rfl⟩, ?_⟩
    rw [BalancedTensor.map_tmul, map_mul, map_mul, map_mul]
    simp only [Subalgebra.val_apply, relPermT_one]
    rfl

/-- `L'(m, n, i, λ) = 0` if `i > 0` and `r = 0`.
Catalogue: qt-con-the-dual-bimodules-l-m-n-i-and-l-m-n-i. -/
theorem bimoduleLDual_eq_zero (m n i : ℕ) (l : ℤ) (hm : i ≤ m) (hn : i ≤ n) (hi : 0 < i)
    (hr : (m : ℤ) - n + l = 0) (f : BimoduleLDual k m n i l hm hn) : f = 0 := by
  ext x
  rw [show x = 0 from Subtype.ext ((Submodule.eq_bot_iff _).1
    (bimoduleL_eq_bot k n m i (-l) hn hm hi (by omega)) _ x.2), map_zero, LinearMap.zero_apply]

/-- `L'(m, n, 1, λ) = 0` if `r = -1`: it is dual to `L(n, m, 1, -λ)`, whose `P(1, -2)` is empty.
Catalogue: qt-con-the-dual-bimodules-l-m-n-i-and-l-m-n-i. -/
theorem bimoduleLDual_eq_zero_swap (m n : ℕ) (l : ℤ) (hm : 1 ≤ m) (hn : 1 ≤ n)
    (hr : (m : ℤ) - n + l = -1) (f : BimoduleLDual k m n 1 l hm hn) : f = 0 := by
  ext x
  have hb : bimoduleL k n m 1 (-l) hn hm = ⊥ := by
    rw [bimoduleL, Submodule.span_eq_bot]
    rintro y ⟨w, -, w', -, μ, hμ, -⟩
    have := hμ.1
    exfalso; omega
  rw [show x = 0 from Subtype.ext ((Submodule.eq_bot_iff _).1 hb _ x.2), map_zero,
    LinearMap.zero_apply]

/-- `(aᵒᵖ ⊗ b)(x ⊗ y) = x a ⊗ b y`: `0H^f_{m-i}` acts on `0H_m ⊗_{0H_i} 0H_n` by right
multiplication on the first factor and `0H^f_{n-i}` by left multiplication on the second.
Catalogue: qt-con-the-dual-bimodules-l-m-n-i-and-l-m-n-i. -/
theorem lBarRing_smul_tmul (m n i : ℕ) (hm : i ≤ m) (hn : i ≤ n)
    (a : finiteNilHecke k m (m - i)) (b : finiteNilHecke k n (n - i)) (x : NilAffineHecke k m)
    (y : NilAffineHecke k n) :
    (MulOpposite.op a ⊗ₜ b : LBarRing k m n i) •
        BalancedTensor.tmul k (shiftPairs k m n i hm hn) x y =
      BalancedTensor.tmul k (shiftPairs k m n i hm hn) (x * a) (b * y) :=
  shiftTensorAction_tmul k m n i hm hn a b x y

/-- `L̄'(m, n, i, λ) = 0` if `i > 0` and `r = 0`.
Catalogue: qt-con-the-dual-bimodules-l-m-n-i-and-l-m-n-i. -/
theorem bimoduleLBarDual_eq_zero (m n i : ℕ) (l : ℤ) (hm : i ≤ m) (hn : i ≤ n) (hi : 0 < i)
    (hr : (m : ℤ) - n + l = 0) (f : BimoduleLBarDual k m n i l hm hn) : f = 0 := by
  ext ⟨x, hx⟩
  have hb : bimoduleLBar k n m i (-l) hn hm = ⊥ := by
    rw [bimoduleLBar, Submodule.span_eq_bot]
    rintro y ⟨w, -, w', -, μ, hμ, -⟩
    have := hμ.1
    exfalso; omega
  obtain rfl : x = 0 := (Submodule.eq_bot_iff _).1 hb x hx
  exact map_zero f

/-- `L̄'(m, n, 1, λ) = 0` if `r = -1`: `L̄(n, m, 1, -λ)` has no admissible partitions.
Catalogue: qt-con-the-dual-bimodules-l-m-n-i-and-l-m-n-i. -/
theorem bimoduleLBarDual_eq_zero_swap (m n : ℕ) (l : ℤ) (hm : 1 ≤ m) (hn : 1 ≤ n)
    (hr : (m : ℤ) - n + l = -1) (f : BimoduleLBarDual k m n 1 l hm hn) : f = 0 := by
  ext ⟨x, hx⟩
  have hb : bimoduleLBar k n m 1 (-l) hn hm = ⊥ := by
    rw [bimoduleLBar, Submodule.span_eq_bot]
    rintro y ⟨w, -, w', -, μ, hμ, -⟩
    have := hμ.1
    exfalso; omega
  obtain rfl : x = 0 := (Submodule.eq_bot_iff _).1 hb x hx
  exact map_zero f

/-- `t_i ∘ ε_i = t_{i+1}`.
Catalogue: qt-con-counit-i-h-i-1-n-h-i-n-2-n-2i-1. -/
theorem frobeniusCounit_trace {n i : ℕ} {ι : Type*} [Fintype ι] (P : ParabolicForms k n i ι)
    (a : NilAffineHecke.parabolic k n (i + 1)) :
    P.tr (frobeniusCounit k n P a) = P.trSucc a := by
  have hexp : ∑ j, parabolicInclusion k n (Nat.le_succ i) (P.bDual j) *
      parabolicInclusion k n (Nat.zero_le (i + 1)) (P.tr (P.b j)) = 1 := by
    have := congrArg (parabolicInclusion k n (Nat.le_succ i)) P.casimir
    rw [map_sum, map_one] at this
    rw [← this]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [map_mul]
    exact congrArg _ (Subalgebra.inclusion_inclusion _ _ _).symm
  have h1 : frobeniusCounit k n P a = ∑ j, parabolicInclusion k n (Nat.zero_le i)
      (P.trSucc (a * parabolicInclusion k n (Nat.le_succ i) (P.bDual j))) * P.b j := by
    simp only [frobeniusCounit, Nat.succ_eq_add_one, LinearMap.coe_sum, LinearMap.coe_comp,
      AlgHom.coe_toLinearMap, Finset.sum_apply, Function.comp_apply, LinearMap.mulRight_apply]
  rw [h1, map_sum]
  conv_rhs => rw [← mul_one a, ← hexp, Finset.mul_sum, map_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [P.tr_mul_left, ← mul_assoc, P.trSucc_mul_right]

/-- For a one-element basis `{b}` with dual `{b^∨}`, `ε_i(a) = t_{i+1}(a b^∨) b`.
Catalogue: qt-con-counit-i-h-i-1-n-h-i-n-2-n-2i-1. -/
theorem frobeniusCounit_singleton {n i : ℕ} (P : ParabolicForms k n i Unit)
    (a : NilAffineHecke.parabolic k n (i + 1)) :
    frobeniusCounit k n P a = parabolicInclusion k n (Nat.zero_le i)
      (P.trSucc (a * parabolicInclusion k n (Nat.le_succ i) (P.bDual ()))) * P.b () := by
  simp only [frobeniusCounit, Finset.univ_unique, PUnit.default_eq_unit, Nat.succ_eq_add_one,
    Finset.sum_singleton, LinearMap.coe_comp, AlgHom.coe_toLinearMap, Function.comp_apply,
    LinearMap.mulRight_apply]

/-- `ε_i ≠ 0` when `H_{i+1,n}` is nontrivial: `t_i ∘ ε_i = t_{i+1}` and `t_{i+1}` is
nondegenerate (false for `t_{i+1} = 0`, which makes `ε_i = 0`).
Catalogue: qt-con-counit-i-h-i-1-n-h-i-n-2-n-2i-1. -/
theorem frobeniusCounit_ne_zero {n i : ℕ} {ι : Type*} [Fintype ι] (P : ParabolicForms k n i ι)
    [Nontrivial (NilAffineHecke.parabolic k n (i + 1))] : frobeniusCounit k n P ≠ 0 := by
  intro h0
  obtain ⟨N, c, cDual, hc⟩ := P.trSucc_dual
  have ht : ∀ y, P.trSucc y = 0 := fun y => by
    rw [← frobeniusCounit_trace k P y, h0, LinearMap.zero_apply, map_zero]
  apply one_ne_zero (α := NilAffineHecke.parabolic k n (i + 1))
  rw [← hc 1]
  simp only [ht, map_zero, zero_mul, Finset.sum_const_zero]

namespace FrobeniusCounitAux

variable {k} {n i : ℕ} {ι : Type*} [Fintype ι] (P : ParabolicForms k n i ι)

/-- `H_{0,n} = P_n^{S_n}` is commutative: it lies in the image of `k[X_1, …, X_n]`. -/
theorem parabolic_zero_mul_comm (x y : NilAffineHecke.parabolic k n 0) : x * y = y * x := by
  have hle : NilAffineHecke.parabolic k n 0 ≤
      ((NilAffineHecke.Dots k n).val.comp (NilAffineHecke.ev k n)).range :=
    Algebra.adjoin_le (by
      rintro _ (⟨j, hj, -⟩ | ⟨g, -, rfl⟩)
      · exact absurd hj (by simp)
      · exact ⟨g, (NilAffineHecke.poly_eq_ev k n g).symm⟩)
  obtain ⟨g, hg⟩ := hle x.2
  obtain ⟨g', hg'⟩ := hle y.2
  exact Subtype.ext (by
    rw [Subalgebra.coe_mul, Subalgebra.coe_mul, ← hg, ← hg', ← map_mul, ← map_mul, mul_comm])

theorem incl_incl (p : NilAffineHecke.parabolic k n 0) :
    parabolicInclusion k n (Nat.le_succ i) (parabolicInclusion k n (Nat.zero_le i) p) =
      parabolicInclusion k n (Nat.zero_le (i + 1)) p :=
  Subalgebra.inclusion_inclusion _ _ _

theorem tr_mul_incl (x : NilAffineHecke.parabolic k n i) (p : NilAffineHecke.parabolic k n 0) :
    P.tr (x * parabolicInclusion k n (Nat.zero_le i) p) = p * P.tr x := by
  rw [P.tr_comm, P.tr_mul_left]

theorem eq_of_tr {x y : NilAffineHecke.parabolic k n i}
    (h : ∀ j, P.tr (x * P.bDual j) = P.tr (y * P.bDual j)) : x = y := by
  rw [← P.b_dual x, ← P.b_dual y]
  simp only [h]

/-- The second dual-basis law `y = ∑_j b_j^∨ t_i(b_j y)`, from the symmetry of `t_i`. -/
theorem b_dual' (y : NilAffineHecke.parabolic k n i) :
    ∑ j, P.bDual j * parabolicInclusion k n (Nat.zero_le i) (P.tr (P.b j * y)) = y := by
  refine eq_of_tr P fun w => ?_
  rw [Finset.sum_mul, map_sum]
  have h1 : ∀ j, P.tr (P.bDual j * parabolicInclusion k n (Nat.zero_le i) (P.tr (P.b j * y)) *
      P.bDual w) = P.tr (P.b j * y) * P.tr (P.bDual w * P.bDual j) := fun j => by
    rw [P.tr_comm, ← mul_assoc, tr_mul_incl]
  simp only [h1]
  conv_rhs => rw [P.tr_comm, ← P.b_dual (P.bDual w), Finset.sum_mul, map_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [mul_assoc, P.tr_mul_left, parabolic_zero_mul_comm]

theorem frobeniusCounit_eq_sum (a : NilAffineHecke.parabolic k n (i + 1)) :
    frobeniusCounit k n P a = ∑ j, parabolicInclusion k n (Nat.zero_le i)
      (P.trSucc (a * parabolicInclusion k n (Nat.le_succ i) (P.bDual j))) * P.b j := by
  simp only [frobeniusCounit, Nat.succ_eq_add_one, LinearMap.coe_sum, LinearMap.coe_comp,
    AlgHom.coe_toLinearMap, Finset.sum_apply, Function.comp_apply, LinearMap.mulRight_apply]

/-- `t_i(ε_i(a) x) = t_{i+1}(a x)`. -/
theorem tr_frobeniusCounit_mul (a : NilAffineHecke.parabolic k n (i + 1))
    (x : NilAffineHecke.parabolic k n i) :
    P.tr (frobeniusCounit k n P a * x) =
      P.trSucc (a * parabolicInclusion k n (Nat.le_succ i) x) := by
  rw [frobeniusCounit_eq_sum, Finset.sum_mul, map_sum]
  conv_rhs => rw [← b_dual' P x, map_sum, Finset.mul_sum, map_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [mul_assoc, P.tr_mul_left, map_mul (parabolicInclusion k n (Nat.le_succ i)), ← mul_assoc a,
    incl_incl, P.trSucc_mul_right]

end FrobeniusCounitAux

open FrobeniusCounitAux in
/-- `ε_i` is a map of `(H_{i,n}, H_{i,n})`-bimodules: `ε_i(c a) = c ε_i(a)` and
`ε_i(a c) = ε_i(a) c` for `c ∈ H_{i,n}`, `a ∈ H_{i+1,n}`.
Catalogue: qt-con-counit-i-h-i-1-n-h-i-n-2-n-2i-1. -/
theorem frobeniusCounit_bimodule {n i : ℕ} {ι : Type*} [Fintype ι] (P : ParabolicForms k n i ι)
    (c : NilAffineHecke.parabolic k n i) (a : NilAffineHecke.parabolic k n (i + 1)) :
    frobeniusCounit k n P (parabolicInclusion k n (Nat.le_succ i) c * a) =
        c * frobeniusCounit k n P a ∧
      frobeniusCounit k n P (a * parabolicInclusion k n (Nat.le_succ i) c) =
        frobeniusCounit k n P a * c := by
  constructor
  · refine eq_of_tr P fun j => ?_
    rw [tr_frobeniusCounit_mul, mul_assoc c, P.tr_comm c, mul_assoc (frobeniusCounit k n P a),
      tr_frobeniusCounit_mul, map_mul (parabolicInclusion k n (Nat.le_succ i)), ← mul_assoc a,
      P.trSucc_comm (a * _), mul_assoc]
  · refine eq_of_tr P fun j => ?_
    rw [tr_frobeniusCounit_mul, mul_assoc (frobeniusCounit k n P a), tr_frobeniusCounit_mul,
      map_mul (parabolicInclusion k n (Nat.le_succ i)), mul_assoc]

/-- For a one-element basis `{c}` with dual `{c^∨}`, `η_i(h) = h c ⊗ c^∨`.
Catalogue: qt-con-unit-i-h-i-1-n-h-i-1-n-h-i-n-h-i-1-n-2-n-2i-1. -/
theorem frobeniusUnit_singleton {n i : ℕ} {ι : Type*} [Fintype ι] {P : ParabolicForms k n i ι}
    (F : ParabolicFrobeniusData k n P Unit) (h : NilAffineHecke.parabolic k n (i + 1)) :
    frobeniusUnit k n F h =
      BalancedTensor.tmul k _ (h * F.a ()) (F.aDual ()) := by
  simp only [frobeniusUnit, Finset.univ_unique, PUnit.default_eq_unit, Finset.sum_singleton,
    LinearMap.coe_comp, Function.comp_apply, LinearMap.mulRight_apply, LinearMap.flip_apply,
    mk_apply,     Submodule.mkQ_apply, BalancedTensor.tmul]

namespace FrobeniusUnitAux

/-- The balancing set `{(c, c) | c ∈ H_{i,n}}` of `H_{i+1,n} ⊗_{H_{i,n}} H_{i+1,n}`. -/
abbrev balSet (n i : ℕ) :
    Set (NilAffineHecke.parabolic k n (i + 1) × NilAffineHecke.parabolic k n (i + 1)) :=
  {p | p.1 = p.2 ∧ (p.1 : NilAffineHecke k n) ∈ NilAffineHecke.parabolic k n i}

theorem rmul_tmul {n i : ℕ} (S : Set (NilAffineHecke.parabolic k n (i + 1) ×
      NilAffineHecke.parabolic k n (i + 1))) (x y b : NilAffineHecke.parabolic k n (i + 1)) :
    BalancedTensor.rmul k S b (BalancedTensor.tmul k S x y) =
      BalancedTensor.tmul k S x (y * b) := by
  simp only [BalancedTensor.rmul, BalancedTensor.tmul]; rfl

theorem tmul_sum_right {n i : ℕ} {κ : Type*} [Fintype κ]
    (S : Set (NilAffineHecke.parabolic k n (i + 1) × NilAffineHecke.parabolic k n (i + 1)))
    (x) (y : κ → NilAffineHecke.parabolic k n (i + 1)) :
    BalancedTensor.tmul k S x (∑ l, y l) = ∑ l, BalancedTensor.tmul k S x (y l) := by
  simp [BalancedTensor.tmul]

theorem tmul_sum_left {n i : ℕ} {κ : Type*} [Fintype κ]
    (S : Set (NilAffineHecke.parabolic k n (i + 1) × NilAffineHecke.parabolic k n (i + 1)))
    (x : κ → NilAffineHecke.parabolic k n (i + 1)) (y) :
    BalancedTensor.tmul k S (∑ l, x l) y = ∑ l, BalancedTensor.tmul k S (x l) y := by
  simp [BalancedTensor.tmul]

theorem frobeniusUnit_eq_sum {n i : ℕ} {ι κ : Type*} [Fintype ι] [Fintype κ]
    {P : ParabolicForms k n i ι} (F : ParabolicFrobeniusData k n P κ) (x) :
    frobeniusUnit k n F x = ∑ j, BalancedTensor.tmul k (balSet k n i) (x * F.a j) (F.aDual j) := by
  simp [frobeniusUnit, BalancedTensor.tmul, balSet]

theorem tmul_balance_incl {n i : ℕ} (x y) (e : NilAffineHecke.parabolic k n i) :
    BalancedTensor.tmul k (balSet k n i) (x * parabolicInclusion k n (Nat.le_succ i) e) y =
      BalancedTensor.tmul k (balSet k n i) x (parabolicInclusion k n (Nat.le_succ i) e * y) := by
  have hc : ((parabolicInclusion k n (Nat.le_succ i) e : NilAffineHecke.parabolic k n (i + 1)) :
      NilAffineHecke k n) ∈ NilAffineHecke.parabolic k n i := by
    rw [Subalgebra.coe_inclusion]; exact e.2
  exact BalancedTensor.tmul_balance k (S := balSet k n i) (p := (_, _)) ⟨rfl, hc⟩ x y

end FrobeniusUnitAux

open FrobeniusUnitAux in
/-- `η_i` is right `H_{i+1,n}`-linear: `η_i(h h') = η_i(h) h'`.
Catalogue: qt-con-unit-i-h-i-1-n-h-i-1-n-h-i-n-h-i-1-n-2-n-2i-1. -/
theorem frobeniusUnit_mul {n i : ℕ} {ι κ : Type*} [Fintype ι] [Fintype κ]
    {P : ParabolicForms k n i ι} (F : ParabolicFrobeniusData k n P κ)
    (h h' : NilAffineHecke.parabolic k n (i + 1)) :
    frobeniusUnit k n F (h * h') = BalancedTensor.rmul k _ h' (frobeniusUnit k n F h) := by
  rw [frobeniusUnit_eq_sum, frobeniusUnit_eq_sum, map_sum]
  simp only [rmul_tmul]
  symm
  calc _ = ∑ j, ∑ l, BalancedTensor.tmul k (balSet k n i) (h * F.a j *
          parabolicInclusion k n (Nat.le_succ i)
            (frobeniusCounit k n P (F.aDual j * h' * F.a l))) (F.aDual l) := by
        refine Finset.sum_congr rfl fun j _ => ?_
        conv_lhs => rw [← F.a_dual (F.aDual j * h')]
        rw [tmul_sum_right]
        exact Finset.sum_congr rfl fun l _ => (tmul_balance_incl k _ _ _).symm
    _ = ∑ l, ∑ j, BalancedTensor.tmul k (balSet k n i) (h * F.a j *
          parabolicInclusion k n (Nat.le_succ i)
            (frobeniusCounit k n P (F.aDual j * h' * F.a l))) (F.aDual l) :=
        Finset.sum_comm
    _ = _ := by
        refine Finset.sum_congr rfl fun l _ => ?_
        rw [← tmul_sum_left]
        congr 1
        conv_rhs => rw [mul_assoc, ← F.a_dual' (h' * F.a l), Finset.mul_sum]
        simp only [mul_assoc]

/-- Balancing over `H_{i,n}`: `x c ⊗ y = x ⊗ c y` for `c ∈ H_{i,n}`.
Catalogue: qt-con-unit-i-h-i-1-n-h-i-1-n-h-i-n-h-i-1-n-2-n-2i-1. -/
theorem parabolicTensor_balance {n i : ℕ} (x y c : NilAffineHecke.parabolic k n (i + 1))
    (hc : (c : NilAffineHecke k n) ∈ NilAffineHecke.parabolic k n i) :
    (BalancedTensor.tmul k _ (x * c) y : ParabolicTensor k n i) =
      BalancedTensor.tmul k _ x (c * y) :=
  BalancedTensor.tmul_balance k
    (S := {p : NilAffineHecke.parabolic k n (i + 1) × NilAffineHecke.parabolic k n (i + 1) |
      p.1 = p.2 ∧ (p.1 : NilAffineHecke k n) ∈ NilAffineHecke.parabolic k n i})
    (p := (c, c)) ⟨rfl, hc⟩ x y

/-- The lowest weight `-n` of `L̃(−n)` is carried by `H_{0,n}`.
Catalogue: qt-con-the-sl2-action-on-l-n-via-induction-and-restriction-functors. -/
theorem tildeIndex_neg (n : ℕ) : tildeIndex n (-n) = 0 := by
  simp only [tildeIndex, add_neg_cancel, EuclideanDomain.zero_div, Int.toNat_zero]

/-- The highest weight `n` of `L̃(−n)` is carried by `H_{n,n}`.
Catalogue: qt-con-the-sl2-action-on-l-n-via-induction-and-restriction-functors. -/
theorem tildeIndex_self (n : ℕ) : tildeIndex n n = n := by unfold tildeIndex; omega

/-- `L̃(−n)_{n+2} = 0`.
Catalogue: qt-con-the-sl2-action-on-l-n-via-induction-and-restriction-functors. -/
theorem tildeWeight_out_of_range (n : ℕ) (M : TildeWeight.{v} k n (n + 2)) :
    Subsingleton ((TildeWeight.toModuleCat k n (n + 2)).obj M) :=
  M.property.2.2.resolve_left fun ⟨h, _⟩ => by have := le_abs_self ((n : ℤ) + 2); omega

/-- `x(1 ⊗ m) = X_{i+1} ⊗ m` on `Ind^{H_{i+1,n}}_{H_{i,n}} M`.
Catalogue: qt-con-the-sl2-action-on-l-n-via-induction-and-restriction-functors. -/
theorem tildeAction_x (k : Type u) [CommRing k] [IsDomain k] (n i : ℕ)
    (M : ModuleCat.{u} (NilAffineHecke.parabolic k n i)) (m : M) :
    (((tildeAction k n).x i).app M).hom (ModuleCat.indMk (Tilde.incl k n i) M 1 m) =
      ModuleCat.indMk (Tilde.incl k n i) M (Tilde.xElt k n i) m := by
  show ((Tilde.xNat k n i).app M).hom _ = _
  rw [Tilde.xNat, ModuleCat.indRightMul_indMk, one_mul]

/-- `τ(1 ⊗ 1 ⊗ m) = T_{i+1} ⊗ 1 ⊗ m` on `Ind^{H_{i+2,n}}_{H_{i+1,n}} Ind^{H_{i+1,n}}_{H_{i,n}} M`.
Catalogue: qt-con-the-sl2-action-on-l-n-via-induction-and-restriction-functors. -/
theorem tildeAction_tau (k : Type u) [CommRing k] [IsDomain k] (n i : ℕ)
    (M : ModuleCat.{u} (NilAffineHecke.parabolic k n i)) (m : M) :
    (((tildeAction k n).tau i).app M).hom
      (ModuleCat.indMk (Tilde.incl k n (i + 1)) _ 1 (ModuleCat.indMk (Tilde.incl k n i) M 1 m)) =
      ModuleCat.indMk (Tilde.incl k n (i + 1)) _ (Tilde.tauElt k n i)
        (ModuleCat.indMk (Tilde.incl k n i) M 1 m) :=
  ModuleCat.ind2RightMulApp_spec _ _ _ _ M m

/-- The operators `x` and `τ` of the source satisfy the relations of the nil affine Hecke algebra.
Catalogue: qt-con-the-sl2-action-on-l-n-via-induction-and-restriction-functors. -/
theorem isNilHecke_tildeAction (k : Type u) [CommRing k] [IsDomain k] (n : ℕ) :
    (tildeAction k n).IsNilHecke :=
  ComplementaryLemmas.TildeAction.isNilHecke_tildeAction k n

/-- The relations are a condition on the data: with `x = 0` and `τ = 0` they fail.
Catalogue: qt-con-the-sl2-action-on-l-n-via-induction-and-restriction-functors. -/
theorem exists_not_isNilHecke (k : Type u) [CommRing k] [IsDomain k] {n : ℕ} (hn : 1 < n) :
    ∃ A : TildeAction.{u} k n, ¬ A.IsNilHecke :=
  ComplementaryLemmas.TildeAction.exists_not_isNilHecke k n hn

namespace SlTwo

variable {k} {𝒱 : Type*} [Category 𝒱] {E F : 𝒱 ⥤ 𝒱}

/-- `ε_1 = ε`.
Catalogue: qt-def-iterated-evaluation-coevaluation-m-e-mf-m-1-m-1-f-me-m-sl2-c. -/
theorem powCounit_one (adj : E ⊣ F) (Z : 𝒱) :
    (powCounit adj 1).app Z = adj.counit.app Z := by
  simp only [powF, powE, Functor.comp_obj, Functor.id_obj, powCounit, powAdj,
    Adjunction.comp_counit_app, Adjunction.id_counit, NatTrans.id_app,
    CategoryTheory.Functor.map_id,     Category.id_comp]

/-- `η_1 = η`.
Catalogue: qt-def-iterated-evaluation-coevaluation-m-e-mf-m-1-m-1-f-me-m-sl2-c. -/
theorem powUnit_one (adj : E ⊣ F) (Z : 𝒱) : (powUnit adj 1).app Z = adj.unit.app Z := by
  simp only [Functor.id_obj, powE, powF, Functor.comp_obj, powUnit, powAdj,
    Adjunction.comp_unit_app, Adjunction.id_unit, NatTrans.id_app, Functor.id_map, Category.id_comp]

/-- `ε_2 = ε ∘ (E ε F)`.
Catalogue: qt-def-iterated-evaluation-coevaluation-m-e-mf-m-1-m-1-f-me-m-sl2-c. -/
theorem powCounit_two (adj : E ⊣ F) (Z : 𝒱) :
    (powCounit adj 2).app Z =
      E.map (adj.counit.app (F.obj Z)) ≫ adj.counit.app Z := by
  simp only [powF, powE, Functor.comp_obj, Functor.id_obj, powCounit, powAdj,
    Adjunction.comp_counit_app, Adjunction.id_counit, NatTrans.id_app,
    CategoryTheory.Functor.map_id,     Category.id_comp]

/-- `σ = (F E ε) ∘ (F τ F) ∘ (η E F)`.
Catalogue: qt-con-the-isomorphisms-m-n-e-mf-n-f-ne-m-sl2-case. -/
theorem sigma_app (adj : E ⊣ F) (τ : E ⋙ E ⟶ E ⋙ E) (Z : 𝒱) :
    (sigma adj τ).app Z = adj.unit.app (E.obj (F.obj Z)) ≫ F.map (τ.app (F.obj Z)) ≫
      F.map (E.map (adj.counit.app Z)) := by
  simp only [Functor.comp_obj, sigma, NatTrans.comp_app, Functor.whiskerLeft_app,
    Functor.whiskerRight_app, Functor.id_obj, Functor.comp_map]

/-- `σ_{1,1} = σ`.
Catalogue: qt-con-the-isomorphisms-m-n-e-mf-n-f-ne-m-sl2-case. -/
theorem sigmaPow_one_one (σ : F ⋙ E ⟶ E ⋙ F) (Z : 𝒱) :
    (sigmaPow σ 1 1).app Z = σ.app Z := by
  simp only [powF, powE, Functor.comp_obj, Functor.id_obj, sigmaPow, Nat.reduceAdd, sigmaPowOne,
    Functor.whiskerRight_comp, Functor.whiskerRight_twice, Category.assoc, NatTrans.comp_app,
    Functor.whiskerLeft_app, NatTrans.id_app, Functor.associator_hom_app, Functor.whiskerRight_app,
    Functor.comp_map, CategoryTheory.Functor.map_id, Functor.id_map, Functor.associator_inv_app,
    Category.id_comp]

/-- `σ_{2,1} = (σ E) ∘ (E σ)`.
Catalogue: qt-con-the-isomorphisms-m-n-e-mf-n-f-ne-m-sl2-case. -/
theorem sigmaPow_two_one (σ : F ⋙ E ⟶ E ⋙ F) (Z : 𝒱) :
    (sigmaPow σ 2 1).app Z = E.map (σ.app Z) ≫ σ.app (E.obj Z) := by
  simp only [powF, powE, Functor.comp_obj, Functor.id_obj, sigmaPow, Nat.reduceAdd, sigmaPowOne,
    Functor.whiskerRight_comp, Functor.whiskerRight_twice, Category.assoc, NatTrans.comp_app,
    Functor.whiskerLeft_app, NatTrans.id_app, Functor.associator_hom_app, Functor.whiskerRight_app,
    Functor.comp_map, CategoryTheory.Functor.map_id, Functor.id_map, Functor.associator_inv_app,
    Category.id_comp]

end SlTwo

end TwoKacMoody

section FormsTwo

open MvPolynomial

namespace TwoKacMoody.FormsTwo

/-- `s = (1 2)` on `k[X_1, X_2]`. -/
abbrev s2 : Equiv.Perm (Fin 2) := Equiv.swap 0 1

theorem exists_dd (f : MvPolynomial (Fin 2) ℚ) :
    ∃ q, (X 1 - X 0) * q = f - rename s2 f := by
  obtain ⟨q, -, hq⟩ := NilAffineHecke.demazure ℚ 2 ⟨0, by norm_num⟩ f
  exact ⟨q, hq⟩

theorem X_sub_ne_zero : (X 1 - X 0 : MvPolynomial (Fin 2) ℚ) ≠ 0 :=
  sub_ne_zero.2 fun h => by simpa using X_injective h

/-- The Demazure operator `∂ f = (f - s f) / (X_2 - X_1)`. -/
def dd (f : MvPolynomial (Fin 2) ℚ) : MvPolynomial (Fin 2) ℚ := (exists_dd f).choose

theorem dd_spec (f : MvPolynomial (Fin 2) ℚ) : (X 1 - X 0) * dd f = f - rename s2 f :=
  (exists_dd f).choose_spec

theorem dd_unique {f q : MvPolynomial (Fin 2) ℚ} (h : (X 1 - X 0) * q = f - rename s2 f) :
    dd f = q :=
  mul_left_cancel₀ X_sub_ne_zero ((dd_spec f).trans h.symm)

theorem rename_s2_X0 : rename s2 (X 0 : MvPolynomial (Fin 2) ℚ) = X 1 := by simp
theorem rename_s2_X1 : rename s2 (X 1 : MvPolynomial (Fin 2) ℚ) = X 0 := by simp
theorem rename_s2_s2 (f : MvPolynomial (Fin 2) ℚ) : rename s2 (rename s2 f) = f := by
  rw [rename_rename]
  convert rename_id_apply f
  ext a; fin_cases a <;> rfl

/-- `∂` as a `ℚ`-linear map. -/
def ddLin : MvPolynomial (Fin 2) ℚ →ₗ[ℚ] MvPolynomial (Fin 2) ℚ where
  toFun := dd
  map_add' f g := dd_unique (by rw [mul_add, dd_spec, dd_spec, map_add]; ring)
  map_smul' c f := dd_unique (by
    rw [RingHom.id_apply, mul_smul_comm, dd_spec, smul_sub, map_smul])

theorem dd_symm (f : MvPolynomial (Fin 2) ℚ) : rename s2 (dd f) = dd f := by
  refine mul_left_cancel₀ X_sub_ne_zero ?_
  have h := congrArg (rename s2) (dd_spec f)
  rw [map_mul, map_sub, map_sub, rename_s2_X0, rename_s2_X1, rename_s2_s2] at h
  rw [dd_spec]
  linear_combination -h

theorem dd_dd (f : MvPolynomial (Fin 2) ℚ) : dd (dd f) = 0 :=
  dd_unique (by rw [dd_symm, mul_zero, sub_self])

theorem dd_X0_mul (f : MvPolynomial (Fin 2) ℚ) : dd (X 0 * f) = X 1 * dd f - f :=
  dd_unique (by rw [map_mul, rename_s2_X0]; linear_combination X 1 * dd_spec f)

theorem dd_X1_mul (f : MvPolynomial (Fin 2) ℚ) : dd (X 1 * f) = X 0 * dd f + f :=
  dd_unique (by rw [map_mul, rename_s2_X1]; linear_combination X 0 * dd_spec f)

/-- The polynomial representation on generators: `x_a ↦ X_a`, `τ ↦ ∂`, `1_ν ↦ 1`. -/
def gens : Gen Unit 2 → Module.End ℚ (MvPolynomial (Fin 2) ℚ)
  | .idem _ => 1
  | .dot a _ => LinearMap.mulLeft ℚ (X a)
  | .cross _ _ => ddLin

theorem rel_resp : ∀ ⦃x y : FreeAlgebra ℚ (Gen Unit 2)⦄,
    (Rel (0 : Matrix Unit Unit (MvPolynomial (Fin 2) ℚ)) x y ∨
      x ∈ ({FreeAlgebra.ι ℚ (Gen.idem fun _ => ()) - 1} : Set _) ∧ y = 0) →
    FreeAlgebra.lift ℚ gens x = FreeAlgebra.lift ℚ gens y := by
  rintro x y (h | ⟨rfl, rfl⟩)
  · cases h with
    | idem ν ν' =>
      obtain rfl : ν = ν' := Subsingleton.elim _ _
      simp [gens]
    | dot a ν => simp [gens]
    | cross i ν => simp [gens]
    | dot_comm a b ν =>
      refine LinearMap.ext fun f => ?_; simp [gens, mul_left_comm]
    | quad i ν =>
      refine LinearMap.ext fun f => ?_; simp [gens, evalMul, ddLin, dd_dd]
    | far i j ν h => have := i.2; have := j.2; omega
    | braid i j ν h => have := i.2; have := j.2; omega
    | mixed i a ν =>
      obtain ⟨i, hi⟩ := i
      obtain rfl : i = 0 := by omega
      refine LinearMap.ext fun f => ?_
      fin_cases a <;> simp [gens, ddLin, sw, lft, rgt, dd_X0_mul, dd_X1_mul]
  · simp [gens]

/-- The polynomial representation `0H_2 → End_ℚ(ℚ[X_1, X_2])`. -/
def rho : NilAffineHecke ℚ 2 →ₐ[ℚ] Module.End ℚ (MvPolynomial (Fin 2) ℚ) :=
  RingQuot.liftAlgHom ℚ ⟨FreeAlgebra.lift ℚ gens, rel_resp⟩

/-- `f ↦ f(X_1, X_2) ∈ 0H_2`. -/
def polyAlg : MvPolynomial (Fin 2) ℚ →ₐ[ℚ] NilAffineHecke ℚ 2 :=
  (NilAffineHecke.Dots ℚ 2).val.comp (NilAffineHecke.ev ℚ 2)

theorem poly_eq (g : MvPolynomial (Fin 2) ℚ) : NilAffineHecke.poly ℚ 2 g = polyAlg g :=
  NilAffineHecke.poly_eq_ev ℚ 2 g

theorem rho_polyAlg (g : MvPolynomial (Fin 2) ℚ) :
    rho (polyAlg g) = LinearMap.mulLeft ℚ g := by
  have : rho.comp polyAlg = Algebra.lmul ℚ (MvPolynomial (Fin 2) ℚ) := by
    refine MvPolynomial.algHom_ext fun a => ?_
    simp only [AlgHom.comp_apply, polyAlg, Subalgebra.coe_val, NilAffineHecke.ev_X, rho,
      NilAffineHecke.dot,
      Hull.gen, RingQuot.liftAlgHom_mkAlgHom_apply, FreeAlgebra.lift_ι_apply, gens]
    rfl
  exact DFunLike.congr_fun this g

theorem rho_polyAlg_one (g : MvPolynomial (Fin 2) ℚ) : rho (polyAlg g) 1 = g := by
  simp [rho_polyAlg]

theorem polyAlg_mem_one (g : MvPolynomial (Fin 2) ℚ) :
    polyAlg g ∈ NilAffineHecke.parabolic ℚ 2 1 :=
  poly_eq g ▸ Algebra.subset_adjoin (Or.inr ⟨g, fun σ hσ => by
    obtain rfl : σ = 1 :=
      (by decide : ∀ σ : Equiv.Perm (Fin 2), σ 0 = 0 → σ = 1) σ (hσ 0 (by simp))
    exact rename_id_apply g, rfl⟩)

theorem polyAlg_mem_zero {g : MvPolynomial (Fin 2) ℚ} (hg : rename s2 g = g) :
    polyAlg g ∈ NilAffineHecke.parabolic ℚ 2 0 :=
  poly_eq g ▸ Algebra.subset_adjoin (Or.inr ⟨g, fun σ _ => by
    rcases (by decide : ∀ σ : Equiv.Perm (Fin 2), σ = 1 ∨ σ = s2) σ with rfl | rfl
    · exact rename_id_apply g
    · exact hg, rfl⟩)

/-- `g ∈ H_{1,2} = ℚ[X_1, X_2]`. -/
def pp (g : MvPolynomial (Fin 2) ℚ) : NilAffineHecke.parabolic ℚ 2 1 :=
  ⟨polyAlg g, polyAlg_mem_one g⟩

theorem mem_one_eq {h : NilAffineHecke ℚ 2} (hh : h ∈ NilAffineHecke.parabolic ℚ 2 1) :
    h = polyAlg (rho h 1) := by
  suffices ∃ g, h = polyAlg g by obtain ⟨g, rfl⟩ := this; rw [rho_polyAlg_one]
  induction hh using Algebra.adjoin_induction with
  | mem x hx =>
    rcases hx with ⟨j, hj, -⟩ | ⟨g, -, rfl⟩
    · exact absurd hj (Nat.not_lt_zero j)
    · exact ⟨g, poly_eq g⟩
  | algebraMap r => exact ⟨C r, (polyAlg.commutes r).symm⟩
  | add x y _ _ hx hy =>
    obtain ⟨g, rfl⟩ := hx; obtain ⟨g', rfl⟩ := hy; exact ⟨g + g', (map_add _ _ _).symm⟩
  | mul x y _ _ hx hy =>
    obtain ⟨g, rfl⟩ := hx; obtain ⟨g', rfl⟩ := hy; exact ⟨g * g', (map_mul _ _ _).symm⟩

theorem eq_pp (h : NilAffineHecke.parabolic ℚ 2 1) : h = pp (rho h 1) :=
  Subtype.ext (mem_one_eq h.2)

theorem pp_mul (g g' : MvPolynomial (Fin 2) ℚ) : pp g * pp g' = pp (g * g') :=
  Subtype.ext (map_mul polyAlg g g').symm

/-- `h ↦ ∂(h · 1)` on `H_{1,2}`, valued in `0H_2`. -/
def trOneAux : NilAffineHecke.parabolic ℚ 2 1 →ₗ[ℚ] NilAffineHecke ℚ 2 :=
  polyAlg.toLinearMap ∘ₗ ddLin ∘ₗ LinearMap.applyₗ (1 : MvPolynomial (Fin 2) ℚ) ∘ₗ
    rho.toLinearMap ∘ₗ (NilAffineHecke.parabolic ℚ 2 1).val.toLinearMap

theorem trOneAux_apply (h : NilAffineHecke.parabolic ℚ 2 1) :
    trOneAux h = polyAlg (dd (rho h 1)) := rfl

/-- `t_1 = ∂ : H_{1,2} = ℚ[X_1, X_2] → ℚ[X_1, X_2]^{S_2} = H_{0,2}`. -/
def trOne : NilAffineHecke.parabolic ℚ 2 1 →ₗ[ℚ] NilAffineHecke.parabolic ℚ 2 0 :=
  { toFun h := ⟨trOneAux h, polyAlg_mem_zero (dd_symm _)⟩
    map_add' x y := Subtype.ext (trOneAux.map_add x y)
    map_smul' c x := Subtype.ext (trOneAux.map_smul c x) }

theorem trOne_pp (g : MvPolynomial (Fin 2) ℚ) :
    (trOne (pp g) : NilAffineHecke ℚ 2) = polyAlg (dd g) := by
  show trOneAux (pp g) = _
  rw [trOneAux_apply]; exact congrArg (fun g => polyAlg (dd g)) (rho_polyAlg_one g)

/-- A symmetric polynomial `s` is a scalar for `∂`: `∂(g s) = ∂(g) s`. -/
theorem dd_mul_symm (g : MvPolynomial (Fin 2) ℚ) {s : MvPolynomial (Fin 2) ℚ}
    (hs : rename s2 s = s) : dd (g * s) = dd g * s :=
  dd_unique (by rw [map_mul, hs, ← mul_assoc, dd_spec]; ring)

/-- `H_{0,2} = ℚ[X_1, X_2]^{S_2}`: every element is a symmetric polynomial in the dots. -/
theorem mem_zero_eq {p : NilAffineHecke ℚ 2} (hp : p ∈ NilAffineHecke.parabolic ℚ 2 0) :
    ∃ g, rename s2 g = g ∧ p = polyAlg g := by
  induction hp using Algebra.adjoin_induction with
  | mem x hx =>
    rcases hx with ⟨j, hj, -⟩ | ⟨g, hg, rfl⟩
    · exact absurd hj (Nat.not_lt_zero j)
    · exact ⟨g, hg s2 fun a ha => absurd ha (Nat.not_lt_zero _), poly_eq g⟩
  | algebraMap r => exact ⟨C r, rename_C _ _, (polyAlg.commutes r).symm⟩
  | add x y _ _ hx hy =>
    obtain ⟨g, hg, rfl⟩ := hx; obtain ⟨g', hg', rfl⟩ := hy
    exact ⟨g + g', by rw [map_add, hg, hg'], (map_add _ _ _).symm⟩
  | mul x y _ _ hx hy =>
    obtain ⟨g, hg, rfl⟩ := hx; obtain ⟨g', hg', rfl⟩ := hy
    exact ⟨g * g', by rw [map_mul, hg, hg'], (map_mul _ _ _).symm⟩

theorem inclusion_zero_zero (p : NilAffineHecke.parabolic ℚ 2 0) :
    parabolicInclusion ℚ 2 (Nat.zero_le 0) p = p :=
  Subtype.ext (Subalgebra.coe_inclusion _ _)

/-- `t_1 = ∂` is `ℚ[X_1, X_2]^{S_2}`-linear. -/
theorem trOne_mul_sym (y : NilAffineHecke.parabolic ℚ 2 1) (p : NilAffineHecke.parabolic ℚ 2 0) :
    trOne (y * parabolicInclusion ℚ 2 (Nat.zero_le 1) p) = trOne y * p := by
  obtain ⟨g', hg', hp⟩ := mem_zero_eq p.2
  have hincl : parabolicInclusion ℚ 2 (Nat.zero_le 1) p = pp g' := by
    apply Subtype.ext; rw [Subalgebra.coe_inclusion, hp]; rfl
  rw [eq_pp y, hincl, pp_mul]
  apply Subtype.ext
  rw [Subalgebra.coe_mul, trOne_pp, trOne_pp, hp, ← map_mul, dd_mul_symm _ hg']

theorem casimir_one : ∑ _j : Fin 1, (1 : NilAffineHecke.parabolic ℚ 2 0) *
    parabolicInclusion ℚ 2 (Nat.zero_le 0)
      (LinearMap.id (R := ℚ) (1 : NilAffineHecke.parabolic ℚ 2 0)) = 1 := by
  rw [Fin.sum_univ_one, LinearMap.id_apply, map_one, one_mul]

end TwoKacMoody.FormsTwo

namespace TwoKacMoody

open FormsTwo

/-- The symmetrizing data of `0H_2 ⊇ H_{1,2} = ℚ[X_1, X_2] ⊇ H_{0,2} = ℚ[X_1, X_2]^{S_2}` at
`i = 0`: `t_0 = id`, `t_1 = ∂` the Demazure operator, `B_0 = B_0^∨ = (1)`.
See more: Rouquier, *2-Kac–Moody algebras*, p. 52, prose.
Catalogue: qt-con-counit-i-h-i-1-n-h-i-n-2-n-2i-1. -/
def parabolicFormsQ2 : ParabolicForms ℚ 2 0 (Fin 1) where
  tr := LinearMap.id
  trSucc := trOne
  b _ := 1
  bDual _ := 1
  b_dual x := by simp
  tr_mul_left p x := by rw [LinearMap.id_apply, LinearMap.id_apply, inclusion_zero_zero]
  trSucc_mul_right := trOne_mul_sym
  casimir := casimir_one
  tr_comm x y := by
    rw [LinearMap.id_apply, LinearMap.id_apply, FrobeniusCounitAux.parabolic_zero_mul_comm]
  trSucc_comm x y := by rw [eq_pp x, eq_pp y, pp_mul, pp_mul, mul_comm]
  trSucc_dual := ⟨2, ![pp (X 1), pp (-1)], ![pp 1, pp (X 0)], fun h => by
    rw [eq_pp h]
    refine Subtype.ext ?_
    simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
      Subalgebra.coe_add, Subalgebra.coe_mul, Subalgebra.coe_inclusion]
    rw [pp_mul, pp_mul, trOne_pp, trOne_pp]
    change polyAlg _ * polyAlg _ + polyAlg _ * polyAlg _ = polyAlg _
    rw [← map_mul, ← map_mul, ← map_add, mul_comm _ (X 0), dd_X0_mul]
    congr 1
    simp only [mul_one]
    ring⟩

theorem frobeniusCounit_pp (g : MvPolynomial (Fin 2) ℚ) :
    (frobeniusCounit ℚ 2 parabolicFormsQ2 (pp g) : NilAffineHecke ℚ 2) = polyAlg (dd g) := by
  simp only [frobeniusCounit, parabolicFormsQ2, Finset.univ_unique, Finset.sum_singleton,
    LinearMap.coe_comp, Function.comp_apply, LinearMap.mulRight_apply, map_one, mul_one,
    AlgHom.toLinearMap_apply, Subalgebra.coe_inclusion]
  exact trOne_pp g

theorem frobeniusCounit_pp_mul (g g' : MvPolynomial (Fin 2) ℚ) :
    (frobeniusCounit ℚ 2 parabolicFormsQ2 (pp g * pp g') : NilAffineHecke ℚ 2) =
      polyAlg (dd (g * g')) := by
  have := frobeniusCounit_pp (g * g')
  rwa [← pp_mul] at this

theorem coe_pp (g : MvPolynomial (Fin 2) ℚ) : (pp g : NilAffineHecke ℚ 2) = polyAlg g := rfl

/-- The Frobenius data of `H_{1,2} = ℚ[X_1, X_2]` over `H_{0,2} = ℚ[X_1, X_2]^{S_2}` for
`ε_0 = ∂`: the basis `(1, X_1)` with dual basis `(X_2, -1)`.
See more: Rouquier, *2-Kac–Moody algebras*, p. 52, prose.
Catalogue: qt-con-unit-i-h-i-1-n-h-i-1-n-h-i-n-h-i-1-n-2-n-2i-1. -/
def parabolicFrobeniusQ2 : ParabolicFrobeniusData ℚ 2 parabolicFormsQ2 (Fin 2) where
  a := ![pp 1, pp (X 0)]
  aDual := ![pp (X 1), pp (-1)]
  a_dual h := by
    rw [eq_pp h]
    refine Subtype.ext ?_
    simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
      Subalgebra.coe_add, Subalgebra.coe_mul, Subalgebra.coe_inclusion]
    rw [frobeniusCounit_pp_mul, frobeniusCounit_pp_mul, coe_pp, coe_pp, coe_pp]
    rw [← map_mul, ← map_mul, ← map_add, mul_comm _ (X 0), dd_X0_mul]
    congr 1
    simp only [mul_one]
    ring
  a_dual' h := by
    rw [eq_pp h]
    refine Subtype.ext ?_
    simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
      Subalgebra.coe_add, Subalgebra.coe_mul, Subalgebra.coe_inclusion]
    rw [frobeniusCounit_pp_mul, frobeniusCounit_pp_mul, coe_pp, coe_pp, coe_pp]
    rw [← map_mul, ← map_mul, ← map_add, dd_X1_mul, neg_one_mul,
      show dd (-_) = -dd _ from ddLin.map_neg _]
    congr 1
    simp only [one_mul]
    ring

/-- `L̃(−2)` over `ℚ`: `E = ⊕ Ind^{H_{i+1,2}}_{H_{i,2}}` with its adjunction to `F = ⊕ Res`,
`x` right multiplication by `X_{i+1}`, `τ` right multiplication by `T_{i+1}`.
See more: Rouquier, *2-Kac–Moody algebras*, §5.2.3, prose, p. 56.
Catalogue: qt-con-the-sl2-action-on-l-n-via-induction-and-restriction-functors. -/
def tildeActionQ2 : TildeAction ℚ 2 := tildeAction ℚ 2

end TwoKacMoody

end FormsTwo

namespace TwoKacMoody.BaseChangeSl₂

/-- The ring congruence generated by `xy ~ yx`. -/
def commCon (R : Type*) [Ring R] : RingCon R :=
  ringConGen fun a b => ∃ x y : R, a = x * y ∧ b = y * x

/-- The largest commutative quotient `R / ⟨xy - yx⟩` of a ring `R`. -/
abbrev CommQuot (R : Type*) [Ring R] : Type _ := (commCon R).Quotient

theorem commQuot_mul_comm {R : Type*} [Ring R] (a b : CommQuot R) : a * b = b * a := by
  induction a using Quotient.inductionOn' with
  | h x =>
  induction b using Quotient.inductionOn' with
  | h y =>
    change ((x * y : R) : CommQuot R) = ((y * x : R) : CommQuot R)
    exact (RingCon.eq _).2 (RingCon.le_ringConGen (x * y) (y * x) ⟨x, y, rfl, rfl⟩)

theorem commQuot_center_eq_top (k R : Type*) [CommRing k] [Ring R] [Algebra k R] :
    Subalgebra.center k (CommQuot R) = ⊤ :=
  eq_top_iff.2 fun a _ => Subalgebra.mem_center_iff.2 fun b => commQuot_mul_comm b a

def toCommQuotCenter (k R : Type*) [CommRing k] [Ring R] [Algebra k R] :
    R →ₐ[k] Subalgebra.center k (CommQuot R) :=
  ((commCon R).mkₐ k).codRestrict _ fun a => by
    rw [commQuot_center_eq_top]; trivial

/-- The Cartan matrix of type `A₁`. -/
def cartanA₁ : Matrix (Fin 1) (Fin 1) ℤ := !![2]

/-- Multiplication `ℤ × ℤ → ℤ` is a perfect pairing. -/
theorem isPerfPair_mul : (LinearMap.mul ℤ ℤ).IsPerfPair where
  bijective_left := ⟨fun a b h => by simpa using LinearMap.congr_fun h 1,
    fun f => ⟨f 1, LinearMap.ext_ring (by simp)⟩⟩
  bijective_right := ⟨fun a b h => by simpa using LinearMap.congr_fun h 1,
    fun f => ⟨f 1, LinearMap.ext_ring (by simp)⟩⟩

/-- `A₁` is a generalized Cartan matrix. -/
theorem isGeneralizedCartan_cartanA₁ : cartanA₁.IsGeneralizedCartan :=
  ⟨fun i => by fin_cases i; rfl, fun i j h => absurd (Subsingleton.elim i j) h,
    fun i j => by fin_cases i; fin_cases j; exact Iff.rfl⟩

/-- The root datum of `SL₂`: `X = Y = ℤ`, `α = 2`, `α^∨ = 1`. -/
def rootDatumSl₂ : cartanA₁.RootDatum ℤ ℤ where
  isGeneralizedCartan := isGeneralizedCartan_cartanA₁
  free_X := inferInstance
  finite_X := inferInstance
  free_Y := inferInstance
  finite_Y := inferInstance
  pairing := LinearMap.mul ℤ ℤ
  isPerfPair := isPerfPair_mul
  simpleRoot _ := 2
  simpleCoroot _ := 1
  injective_simpleRoot := Function.injective_of_subsingleton _
  injective_simpleCoroot := Function.injective_of_subsingleton _
  pairing_simpleCoroot_simpleRoot i j := by fin_cases i; fin_cases j; simp [cartanA₁]

/-- Rouquier's matrix of parameters for `sl₂` over `ℚ`: the `1 × 1` matrix `Q_ss = 0`. -/
def qMatrixSl₂ : ParameterMatrix cartanA₁ ℚ where
  toMatrix := 0
  self_eq_zero _ := rfl
  swap_eq _ _ := by simp
  leading_isUnit i j h := absurd (Subsingleton.elim i j) h
  support_degree i j h := absurd (Subsingleton.elim i j) h

end TwoKacMoody.BaseChangeSl₂

namespace ComplementaryLemmas.Multiplicity

open Equiv TensorProduct QuiverHecke TwoKacMoody

/-- The permutations `w` of the definition of `L(m, n, i, λ)` are the elements of least length of
the cosets `w S_a`. -/
theorem minLeftCosetReps_eq (n a : ℕ) :
    minLeftCosetReps (n + 1) a = Perm.minLengthLeftCosetReps n {j | (j : ℕ) + 1 < a} := by
  ext w
  refine ⟨fun hw u hu => ?_, fun hw j hj hja => ?_⟩
  · have hu' : ∀ x : Fin (n + 1), a ≤ x → u x = x := by
      induction hu using Subgroup.closure_induction with
      | mem u hu =>
        obtain ⟨j, hj, rfl⟩ := hu
        have hj : (j : ℕ) + 1 < a := hj
        exact fun x hx => swap_apply_of_ne_of_ne (Fin.ne_of_gt (by simp [Fin.lt_def]; omega))
          (Fin.ne_of_gt (by simp [Fin.lt_def]; omega))
      | one => exact fun x _ => rfl
      | mul u v _ _ hu hv => exact fun x hx => by rw [Perm.mul_apply, hv x hx, hu x hx]
      | inv u _ hu => exact fun x hx => by rw [Perm.inv_eq_iff_eq, hu x hx]
    rw [SlTwoMultiplicity.coxeterLength_mul_of_mem hw hu']
    exact Nat.le_add_right _ _
  · by_contra h
    let i : Fin n := ⟨j, by omega⟩
    have h1 := SlTwoMultiplicity.coxeterLength_mul_coxeterGen n (w := w) (j := i)
      (lt_of_le_of_ne (not_lt.1 h) fun e => by simpa using congrArg Fin.val (w.injective e))
    have h2 := hw (Perm.coxeterGen n i) (Subgroup.subset_closure ⟨i, hja, rfl⟩)
    omega

open MvPolynomial in
/-- The permutations `w'` of the definition of `L(m, n, i, λ)` are the elements of least length of
the cosets `S_a w'`. -/
theorem minRightCosetReps_eq (n a : ℕ) :
    minRightCosetReps (n + 1) a = Perm.minLengthRightCosetReps n {j | (j : ℕ) + 1 < a} := by
  ext w
  change w⁻¹ ∈ minLeftCosetReps (n + 1) a ↔ _
  rw [minLeftCosetReps_eq]
  refine ⟨fun hw u hu => ?_, fun hw u hu => ?_⟩
  · have h := hw u⁻¹ (inv_mem hu)
    rwa [← mul_inv_rev, Schubert.coxeterLength_inv, Schubert.coxeterLength_inv] at h
  · have h := hw u⁻¹ (inv_mem hu)
    rwa [← Schubert.coxeterLength_inv, ← Schubert.coxeterLength_inv n (u⁻¹ * w), mul_inv_rev,
      inv_inv] at h

/-- The element `T_w` of a permutation is the product of the crossings along a reduced word. -/
theorem permT_eq_prod (k : Type*) [CommRing k] (n : ℕ) (w : Perm (Fin (n + 1))) :
    permT k (n + 1) w =
      ((Perm.reducedWord n w).map fun j : Fin n => NilAffineHecke.T k (n + 1) j).prod :=
  SlTwoMultiplicity.permT_eq_prod k w

variable (k : Type*) [CommRing k] {m n i : ℕ} (l : ℤ) (hm : i ≤ m) (hn : i ≤ n)

/-- The sum in the definition of `L(m, n, i, λ)` is direct. The rank of the module is the number of
copies of `E^{m-i} F^{n-i} 1_λ` in `F^n E^m 1_λ` that the relations of `sl₂` give for
`m - n + λ ≤ 0`. -/
theorem free_and_finrank_bimoduleL [Nontrivial k] (hr : (m : ℤ) - n + l ≤ 0) :
    Module.Free k (bimoduleL k m n i l hm hn) ∧ Module.finrank k (bimoduleL k m n i l hm hn) =
      m.descFactorial i * n.descFactorial i * (-((m : ℤ) - n + l)).toNat.choose i :=
  ⟨inferInstance, SlTwoMultiplicity.finrank_bimoduleL k l hm hn hr⟩

/-- For `m = n = i = 2` and `λ = -2` the module `L(m, n, i, λ)` has rank `4`. -/
theorem finrank_bimoduleL_two [Nontrivial k] :
    Module.finrank k (bimoduleL k 2 2 2 (-2) le_rfl le_rfl) = 4 :=
  (SlTwoMultiplicity.finrank_bimoduleL k (-2) le_rfl le_rfl (by norm_num)).trans (by decide)

/-- The tensor `T_w ⊗ 1` of a permutation of three letters, for `n = i = 1`. -/
theorem element_three_one (w : Perm (Fin 3)) :
    SlTwoMultiplicity.element k (by norm_num : 1 ≤ 3) (le_refl 1) w 1
        ⟨0, Nat.Partition.indiscrete 0⟩ =
      BalancedTensor.tmul k (shiftPairs k 3 1 1 (by norm_num) le_rfl) (permT k 3 w) 1 := by
  have h1 : permT k 1 1 = 1 := rfl
  have h2 : shiftedMonomial k 1 1 le_rfl ⟨0, Nat.Partition.indiscrete 0⟩ = 1 := by
    simp [shiftedMonomial]
  rw [SlTwoMultiplicity.element, h1, h2, mul_one, NilAffineHecke.poly_eq_ev, map_one]
  rfl

/-- For `m = 3` and `n = i = 1` the element `T_w ⊗ 1` of a permutation `w` lies in `L(m, n, i, λ)`
if and only if `w` has the least length in its coset `w S_2`. -/
theorem tmul_mem_bimoduleL_iff [Nontrivial k] (w : Perm (Fin 3)) :
    BalancedTensor.tmul k _ (permT k 3 w) 1 ∈ bimoduleL k 3 1 1 (-3) (by norm_num) le_rfl ↔
      w 0 < w 1 := by
  have hw : w ∈ minLeftCosetReps 3 2 ↔ w 0 < w 1 :=
    ⟨fun h => h 0 (by norm_num) (by norm_num), fun h j hj hj' => by
      obtain rfl : j = 0 := by omega
      exact h⟩
  rw [← element_three_one, ← hw]
  refine ⟨fun h => ?_, fun h => Submodule.subset_span ⟨w, h, 1, fun j hj => by omega, _,
    ⟨by norm_num, by simp, by simp⟩, rfl⟩⟩
  by_contra hne
  have hi := SlTwoMultiplicity.linearIndependent_element k (by norm_num : 1 ≤ 3) (le_refl 1)
  refine hi.notMem_span_image (s := {x | x.1 ∈ minLeftCosetReps 3 2})
    (x := ⟨w, 1, ⟨0, Nat.Partition.indiscrete 0⟩, by simp⟩) hne (Submodule.span_mono ?_ h)
  rintro _ ⟨v, hv, v', -, μ, hμ, rfl⟩
  exact ⟨⟨v, v', μ, hμ.2.1⟩, hv, rfl⟩

/-- The module `L̄(m, n, i, λ)` is the least submodule that contains `L(m, n, i, λ)` and on which
the nil Hecke algebras of ranks `m - i` and `n - i` act. -/
theorem isLeast_bimoduleLBar : IsLeast {N | bimoduleL k m n i l hm hn ≤ N ∧
    ∀ s : LBarRing k m n i, ∀ x ∈ N, s • x ∈ N} (bimoduleLBar k m n i l hm hn) := by
  refine ⟨⟨bimoduleL_le_bimoduleLBar k m n i l hm hn,
    fun s x hx => (bimoduleLBarSub k m n i l hm hn).smul_mem s hx⟩, fun N hN => ?_⟩
  rw [bimoduleLBar, Submodule.span_le]
  rintro _ ⟨w, hw, w', hw', μ, hμ, a, ha, b, hb, rfl⟩
  have h := hN.2 (MulOpposite.op ⟨a, ha⟩ ⊗ₜ ⟨b, hb⟩) _
    (hN.1 (Submodule.subset_span ⟨w, hw, w', hw', μ, hμ, rfl⟩))
  rwa [lBarRing_smul_tmul] at h

/-- The module `L̄(m, n, i, λ)` is a bimodule over the nil Hecke algebras of ranks `m` and `n`. -/
theorem mul_mem_bimoduleLBar {x : BalancedTensor k _ _ (shiftPairs k m n i hm hn)}
    (hx : x ∈ bimoduleLBar k m n i l hm hn) :
    (∀ c ∈ finiteNilHecke k m m, BalancedTensor.lmul k _ c x ∈ bimoduleLBar k m n i l hm hn) ∧
      ∀ c ∈ finiteNilHecke k n n, BalancedTensor.rmul k _ c x ∈ bimoduleLBar k m n i l hm hn :=
  ⟨fun _ hc => SlTwoMultiplicity.lmul_mem_bimoduleLBar k hm hn l hc hx,
    fun _ hc => SlTwoMultiplicity.rmul_mem_bimoduleLBar k hm hn l hc hx⟩

/-- The module `L̄(m, n, i, λ)` is free. Its rank is the one of `L(m, n, i, λ)` times
`(m - i)! (n - i)!`, the rank of the nil Hecke algebras that act on it. -/
theorem free_and_finrank_bimoduleLBar [Nontrivial k] (hr : (m : ℤ) - n + l ≤ 0) :
    Module.Free k (bimoduleLBar k m n i l hm hn) ∧
      Module.finrank k (bimoduleLBar k m n i l hm hn) =
        m.factorial * n.factorial * (-((m : ℤ) - n + l)).toNat.choose i :=
  ⟨inferInstance, SlTwoMultiplicity.finrank_bimoduleLBar k hm hn l hr⟩

/-- For `m = n = i = 2` and `λ = -2` the module `L̄(m, n, i, λ)` has rank `4`. -/
theorem finrank_bimoduleLBar_two [Nontrivial k] :
    Module.finrank k (bimoduleLBar k 2 2 2 (-2) le_rfl le_rfl) = 4 :=
  (SlTwoMultiplicity.finrank_bimoduleLBar k le_rfl le_rfl (-2) (by norm_num)).trans (by decide)

section Interval

variable {a b a' b' : ℕ} (ha : 1 ≤ a) (ha' : 1 ≤ a') (hb : b ≤ m) (hb' : b' ≤ n)
  (hi : i + a ≤ b + 1) (hi' : i + a' ≤ b' + 1)

/-- The shift of the strands takes `L(m', n', i, λ)` onto `L([a, b], [a', b'], i, λ)`, for the
numbers `m' = b + 1 - a` and `n' = b' + 1 - a'` of strands in the two intervals. -/
theorem map_shift_bimoduleL :
    (bimoduleL k (b + 1 - a) (b' + 1 - a') i l (by omega) (by omega)).map
        (SlTwoMultiplicity.intervalTensorEquiv k ha ha' hb hb' hi hi').toLinearMap =
      relBimoduleL k m n a b a' b' i l ha ha' hb hb' hi hi' :=
  SlTwoMultiplicity.map_bimoduleL k l ha ha' hb hb' hi hi'

/-- The shift of the strands takes `L̄(m', n', i, λ)` onto `L̄([a, b], [a', b'], i, λ)`. -/
theorem map_shift_bimoduleLBar :
    (bimoduleLBar k (b + 1 - a) (b' + 1 - a') i l (by omega) (by omega)).map
        (SlTwoMultiplicity.intervalTensorEquiv k ha ha' hb hb' hi hi').toLinearMap =
      relBimoduleLBar k m n a b a' b' i l ha ha' hb hb' hi hi' :=
  SlTwoMultiplicity.map_bimoduleLBar k l ha ha' hb hb' hi hi'

/-- The module `L([a, b], [a', b'], i, λ)` is free, and its rank is that of `L(m', n', i, λ)`. -/
theorem free_and_finrank_relBimoduleL [Nontrivial k]
    (hr : ((b + 1 - a : ℕ) : ℤ) - (b' + 1 - a' : ℕ) + l ≤ 0) :
    Module.Free k (relBimoduleL k m n a b a' b' i l ha ha' hb hb' hi hi') ∧
      Module.finrank k (relBimoduleL k m n a b a' b' i l ha ha' hb hb' hi hi') =
        (b + 1 - a).descFactorial i * (b' + 1 - a').descFactorial i *
          (-(((b + 1 - a : ℕ) : ℤ) - (b' + 1 - a' : ℕ) + l)).toNat.choose i :=
  ⟨map_shift_bimoduleL k l ha ha' hb hb' hi hi' ▸ Module.Free.of_equiv
      ((SlTwoMultiplicity.intervalTensorEquiv k ha ha' hb hb' hi hi').submoduleMap _),
    SlTwoMultiplicity.finrank_relBimoduleL k l ha ha' hb hb' hi hi' hr⟩

/-- The module `L̄([a, b], [a', b'], i, λ)` is free, and its rank is that of `L̄(m', n', i, λ)`. -/
theorem free_and_finrank_relBimoduleLBar [Nontrivial k]
    (hr : ((b + 1 - a : ℕ) : ℤ) - (b' + 1 - a' : ℕ) + l ≤ 0) :
    Module.Free k (relBimoduleLBar k m n a b a' b' i l ha ha' hb hb' hi hi') ∧
      Module.finrank k (relBimoduleLBar k m n a b a' b' i l ha ha' hb hb' hi hi') =
        (b + 1 - a).factorial * (b' + 1 - a').factorial *
          (-(((b + 1 - a : ℕ) : ℤ) - (b' + 1 - a' : ℕ) + l)).toNat.choose i :=
  ⟨map_shift_bimoduleLBar k l ha ha' hb hb' hi hi' ▸ Module.Free.of_equiv
      ((SlTwoMultiplicity.intervalTensorEquiv k ha ha' hb hb' hi hi').submoduleMap _),
    SlTwoMultiplicity.finrank_relBimoduleLBar k l ha ha' hb hb' hi hi' hr⟩

/-- The second and third of three strands, with two others, give a module of rank `4`. -/
theorem finrank_relBimoduleL_two [Nontrivial k] :
    Module.finrank k (relBimoduleL k 3 2 2 3 1 2 2 (-2) (by norm_num) le_rfl le_rfl le_rfl le_rfl
      le_rfl) = 4 :=
  (SlTwoMultiplicity.finrank_relBimoduleL k (-2) _ _ _ _ _ _ (by norm_num)).trans (by decide)

/-- The second and third of three strands, with two others, give a module `L̄` of rank `4`. -/
theorem finrank_relBimoduleLBar_two [Nontrivial k] :
    Module.finrank k (relBimoduleLBar k 3 2 2 3 1 2 2 (-2) (by norm_num) le_rfl le_rfl le_rfl le_rfl
      le_rfl) = 4 :=
  (SlTwoMultiplicity.finrank_relBimoduleLBar k (-2) _ _ _ _ _ _ (by norm_num)).trans (by decide)

end Interval

end ComplementaryLemmas.Multiplicity

namespace ComplementaryLemmas.WeightCategory

open CategoryTheory Limits QuiverHecke TwoKacMoody

universe v u

/-- The weight `0` of the `2`-representation `L̃(-2)` belongs to the algebra `H_{1,2}`. -/
theorem tildeIndex_two_zero : tildeIndex 2 0 = 1 := rfl

variable (k : Type u) [CommRing k] (n : ℕ) (l : ℤ)

/-- **Counting ranks.** For `λ ∈ {-n, -n + 2, …, n}` the category of weight `λ` has biproducts, its
split Grothendieck group is the group of integers, and the class of a module is its rank. So the
categories of all weights together give a group of rank `n + 1`, the dimension of the simple
`sl₂`-module with the highest weight `n`. -/
theorem exists_addEquiv_tildeWeight [Nontrivial k] (hl : |l| ≤ n) (he : Even ((n : ℤ) + l)) :
    ∃ (_ : HasBinaryBiproducts (TildeWeight.{u} k n l))
      (e : SplitGrothendieckGroup (TildeWeight.{u} k n l) ≃+ ℤ),
      ∀ (M : TildeWeight.{u} k n l) (r : ℕ), Nonempty (Module.Basis (Fin r)
        (NilAffineHecke.parabolic k n (tildeIndex n l)) ((TildeWeight.toModuleCat k n l).obj M)) →
          e (SplitGrothendieckGroup.of M) = r :=
  FreeModules.exists_addEquiv_int fun _ =>
    ⟨fun h => ⟨h.1, h.2.1⟩, fun h => ⟨h.1, h.2, Or.inl ⟨hl, he⟩⟩⟩

/-- For `λ ∈ {-n, -n + 2, …, n}` the free module of rank `1` is in the category of weight `λ`. -/
theorem exists_iso_tildeWeight (hl : |l| ≤ n) (he : Even ((n : ℤ) + l)) :
    ∃ M : TildeWeight.{u} k n l, Nonempty ((TildeWeight.toModuleCat k n l).obj M ≅
      ModuleCat.of _ (NilAffineHecke.parabolic k n (tildeIndex n l))) :=
  ⟨⟨ModuleCat.of _ (NilAffineHecke.parabolic k n (tildeIndex n l)),
    Module.Free.self _, Module.Finite.self _, Or.inl ⟨hl, he⟩⟩, ⟨Iso.refl _⟩⟩

/-- For the other integers `λ` the category of weight `λ` has only zero objects. -/
theorem subsingleton_tildeWeight (h : ¬(|l| ≤ n ∧ Even ((n : ℤ) + l))) (M : TildeWeight.{v} k n l) :
    Subsingleton ((TildeWeight.toModuleCat k n l).obj M) :=
  M.property.2.2.resolve_left h

/-- A free module of infinite rank is not an object of a weight category. -/
theorem not_nonempty_linearEquiv_tildeWeight [Nontrivial k] (M : TildeWeight.{v} k n l) :
    ¬ Nonempty ((TildeWeight.toModuleCat k n l).obj M
      ≃ₗ[NilAffineHecke.parabolic k n (tildeIndex n l)]
        (ℕ →₀ NilAffineHecke.parabolic k n (tildeIndex n l))) := by
  rintro ⟨e⟩
  have : Module.Finite (NilAffineHecke.parabolic k n (tildeIndex n l))
    ((TildeWeight.toModuleCat k n l).obj M) := M.property.2.1
  have h := Module.Finite.equiv e
  rw [Module.finite_finsupp_self_iff] at h
  have := nontrivial_of_invariantBasisNumber (NilAffineHecke.parabolic k n (tildeIndex n l))
  exact h.elim (not_subsingleton _) fun h => not_finite ℕ

end ComplementaryLemmas.WeightCategory
