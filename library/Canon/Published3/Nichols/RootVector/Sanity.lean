/-
Tests for the root vectors of diagonal braidings of Cartan type.
-/
import Canon.Lemmas.QuantumGroup.DCK.StraightenPos
import Canon.Published3.Nichols.Multidegree.Sanity
import Canon.Published3.Nichols.RootVector
import Canon.QuantumGroup.RootVector.Sanity
import Mathlib.Tactic

/-!
# Tests for root vectors of diagonal braidings of Cartan type

* The twist of a product of homogeneous elements is given by the bicharacter of the matrix.
* At the first position the root vector is the generator. For the Cartan integer `-1` the second
  root vector is the braided commutator of two generators.
* In a quantized enveloping algebra with its own braiding the root vectors are multiples of
  Lusztig's.
* In finite type, when `ζ` is no root of unity, there are root vectors for every braiding of Cartan
  type.
-/

namespace Published3.Nichols.RootVectorSanity

open FreeAlgebra QuantumGroup _root_.QuantumGroup.RootVectorSanity

variable {k I : Type*} [Field k]

section Twist

variable {B : Type*} [Ring B] [Algebra k B] (σ : I → I → kˣ) (e : I → B)

/-- The twisted evaluation of a word. -/
theorem twist_word (w : List I) :
    twist σ e (w.map (ι k)).prod = wordTwist σ w • (w.map e).prod := by
  have h : basisFreeMonoid k I (FreeMonoid.ofList w) = (w.map (ι k)).prod := by
    rw [← FreeMonoid.toList_ofList w, ← FreeMonoid.lift_apply]
    simp [basisFreeMonoid, equivMonoidAlgebraFreeMonoid, MonoidAlgebra.lift_single]
  rw [← h, twist, Module.Basis.constr_basis]
  rfl

/-- On the generators the twist is the evaluation. -/
theorem twist_ι (i : I) : twist σ e (ι k i) = e i := by
  simpa [wordTwist] using twist_word σ e [i]

/-- The twist of a product of two generators. -/
theorem twist_two (i j : I) : twist σ e (ι k i * ι k j) = σ i j • (e i * e j) := by
  simpa [wordTwist] using twist_word σ e [i, j]

theorem wordTwist_append (u v : List I) : wordTwist σ (u ++ v) =
    (u.map fun i => (v.map (σ i)).prod).prod * wordTwist σ u * wordTwist σ v := by
  induction u with
  | nil => simp [wordTwist]
  | cons i u ih =>
    rw [List.cons_append, wordTwist, ih, wordTwist, List.map_append, List.prod_append, List.map_cons,
      List.prod_cons]
    simp only [mul_assoc, mul_comm, mul_left_comm]

theorem prod_letters (u v : List I) : (u.map fun i => (v.map (σ i)).prod).prod =
    (u.map fun i => Finsupp.single i (1 : ℤ)).sum.prod fun i m =>
      (v.map fun i => Finsupp.single i (1 : ℤ)).sum.prod fun j n => σ i j ^ (m * n) := by
  have h (i : I) (m : ℤ) (v : List I) : (v.map fun i => Finsupp.single i (1 : ℤ)).sum.prod
      (fun j n => σ i j ^ (m * n)) = (v.map (σ i)).prod ^ m := by
    induction v with
    | nil => simp
    | cons j v ih =>
      rw [List.map_cons, List.sum_cons, Finsupp.prod_add_index', ih, Finsupp.prod_single_index]
      · simp [mul_zpow]
      · simp
      · simp
      · intro j m n
        rw [mul_add, zpow_add]
  induction u with
  | nil => simp
  | cons i u ih =>
    rw [List.map_cons, List.map_cons, List.sum_cons, List.prod_cons, Finsupp.prod_add_index', ← ih,
      Finsupp.prod_single_index, h, zpow_one]
    · simp
    · simp
    · intro i m n
      simp only [h, zpow_add]

/-- The rule for products of homogeneous elements, with the bicharacter of `σ`. -/
theorem twist_mul {μ ν : I →₀ ℤ} {a b : FreeAlgebra k I} (ha : a ∈ multidegreePart k (ι k) μ)
    (hb : b ∈ multidegreePart k (ι k) ν) : twist σ e (a * b) =
      (μ.prod fun i m => ν.prod fun j n => σ i j ^ (m * n)) • (twist σ e a * twist σ e b) := by
  induction ha, hb using Submodule.span_induction₂ with
  | mem_mem a b ha hb =>
    obtain ⟨u, rfl, rfl⟩ := ha
    obtain ⟨v, rfl, rfl⟩ := hb
    rw [← List.prod_append, ← List.map_append, twist_word, twist_word, twist_word, wordTwist_append,
      prod_letters, List.map_append, List.prod_append, smul_mul_smul_comm, smul_smul, mul_assoc]
  | zero_left b _ => simp
  | zero_right a _ => simp
  | add_left a b c _ _ _ h h' => rw [add_mul, map_add, h, h', map_add, add_mul, smul_add]
  | add_right a b c _ _ _ h h' => rw [mul_add, map_add, h, h', map_add, mul_add, smul_add]
  | smul_left r a b _ _ h => rw [smul_mul_assoc, map_smul, h, map_smul, smul_mul_assoc, smul_comm]
  | smul_right r a b _ _ h => rw [mul_smul_comm, map_smul, h, map_smul, mul_smul_comm, smul_comm]

/-- The inverse of a twist. -/
theorem untwist_mem {ν : I →₀ ℤ} {p : FreeAlgebra k I} (hp : p ∈ multidegreePart k (ι k) ν) :
    twist (fun i j => (σ i j)⁻¹) (ι k) p ∈ multidegreePart k (ι k) ν ∧
      twist σ e (twist (fun i j => (σ i j)⁻¹) (ι k) p) = lift k e p := by
  have h (u : List I) : wordTwist (fun i j => (σ i j)⁻¹) u = (wordTwist σ u)⁻¹ := by
    induction u with
    | nil => simp [wordTwist]
    | cons i u ih => rw [wordTwist, wordTwist, ih, mul_inv, List.prod_inv, List.map_map]; rfl
  induction hp using Submodule.span_induction with
  | mem p hp =>
    obtain ⟨u, hu, rfl⟩ := hp
    rw [twist_word, h, Units.smul_def, map_smul, twist_word]
    refine ⟨Submodule.smul_mem _ _ (Submodule.subset_span ⟨u, hu, rfl⟩), ?_⟩
    rw [← Units.smul_def, inv_smul_smul, map_list_prod, List.map_map]
    congr 2
    funext i
    simp
  | zero => simp
  | add a b _ _ ha hb => simp only [map_add, ha.2, hb.2, add_mem ha.1 hb.1, and_self]
  | smul r a _ ha => simp only [map_smul, ha.2, Submodule.smul_mem _ r ha.1, and_self]

end Twist

section Symmetric

variable [DecidableEq I]

theorem sum_single_apply (u : List I) (i : I) :
    (u.map fun i => Finsupp.single i (1 : ℤ)).sum i = u.count i := by
  induction u with
  | nil => simp
  | cons j u ih =>
    rw [List.map_cons, List.sum_cons, Finsupp.add_apply, ih, List.count_cons, Finsupp.single_apply]
    push_cast
    simp [add_comm]

variable (σ : I → I → kˣ)

omit [DecidableEq I] in
theorem wordTwist_perm {u v : List I} (h : u.Perm v) (hσ : ∀ i ∈ u, ∀ j ∈ u, σ i j = σ j i) :
    wordTwist σ u = wordTwist σ v := by
  induction h with
  | nil => rfl
  | cons i h ih =>
    rw [wordTwist, wordTwist, (h.map (σ i)).prod_eq,
      ih fun a ha b hb => hσ a (.tail _ ha) b (.tail _ hb)]
  | swap i j u =>
    simp only [wordTwist, List.map_cons, List.prod_cons, hσ j (by simp) i (by simp)]
    simp only [mul_assoc, mul_left_comm]
  | trans h h' ih ih' =>
    exact (ih hσ).trans (ih' fun a ha b hb => hσ a (h.mem_iff.2 ha) b (h.mem_iff.2 hb))

/-- A symmetric twist is a multiple of the evaluation, on each homogeneous part. -/
theorem exists_twist_eq_smul {B : Type*} [Ring B] [Algebra k B] (e : I → B) {ν : I →₀ ℤ}
    (hσ : ∀ i ∈ ν.support, ∀ j ∈ ν.support, σ i j = σ j i) :
    ∃ t : kˣ, ∀ p ∈ multidegreePart k (ι k) ν, twist σ e p = t • lift k e p := by
  by_cases h : ∃ u : List I, (u.map fun i => Finsupp.single i 1).sum = ν
  · obtain ⟨u, rfl⟩ := h
    refine ⟨wordTwist σ u, fun p hp => ?_⟩
    induction hp using Submodule.span_induction with
    | mem p hp =>
      obtain ⟨v, hv, rfl⟩ := hp
      have huv : u.Perm v := List.perm_iff_count.2 fun i => by
        rw [← Nat.cast_inj (R := ℤ), ← sum_single_apply, ← sum_single_apply, hv]
      have hu (i : I) (hi : i ∈ u) : i ∈ (u.map fun i => Finsupp.single i (1 : ℤ)).sum.support := by
        rw [Finsupp.mem_support_iff, sum_single_apply]
        exact_mod_cast (List.count_pos_iff.2 hi).ne'
      rw [twist_word, wordTwist_perm σ huv fun i hi j hj => hσ i (hu i hi) j (hu j hj), map_list_prod,
        List.map_map]
      congr 3
      funext i
      simp
    | zero => simp
    | add a b _ _ ha hb => rw [map_add, ha, hb, map_add, smul_add]
    | smul r a _ ha => rw [map_smul, ha, map_smul, smul_comm]
  · refine ⟨1, fun p hp => ?_⟩
    have : {a | ∃ w : List I, (w.map fun i => Finsupp.single i 1).sum = ν ∧
        (w.map (ι k)).prod = a} = ∅ :=
      Set.eq_empty_of_forall_notMem fun _ ⟨u, hu, _⟩ => h ⟨u, hu⟩
    rw [multidegreePart, this, Submodule.span_empty, Submodule.mem_bot] at hp
    simp [hp]

end Symmetric

section RootVector

variable [DecidableEq I] (q : I → I → kˣ) (C : QuantumGroup.CartanDatum I) (ζ : kˣ)
  {A : Type*} [Ring A] [Algebra k A] (x : I → A)

/-- At the first position the root vector is the generator, exactly when the diagonal entry of the
braiding matrix is the one of the quantized enveloping algebra. -/
theorem isRootVector_gen_iff (i : I) (w : List I) :
    IsRootVector q C ζ (i :: w) ⟨0, Nat.succ_pos _⟩ (ι k) (ι k i) ↔ q i i = ζ ^ (2 * C.d i) := by
  have hp : C.pairing i i = (2 * C.d i : ℕ) := by
    rw [QuantumGroup.CartanDatum.pairing, C.cartan_diag]
    push_cast
    ring
  constructor
  · rintro ⟨-, -, -, σ, -, h, -⟩
    have hi : i ∈ (C.wordRoot (i :: w) ⟨0, Nat.succ_pos _⟩).support := by
      rw [C.wordRoot_zero]
      simp
    have := mul_right_cancel (h i hi i hi)
    rw [← this, hp, zpow_natCast]
  · intro h
    refine ⟨ι k i, Submodule.subset_span ⟨[i], by rw [C.wordRoot_zero]; simp, by simp⟩, by simp, 1, 1,
      fun a ha b hb => ?_, ?_⟩
    · simp only [C.wordRoot_zero, Finsupp.mem_support_iff, Finsupp.single_apply, ne_eq,
        ite_eq_right_iff, one_ne_zero, imp_false, not_not] at ha hb
      subst ha hb
      rw [h, hp, zpow_natCast]
    · rw [twist_ι, uq_posRootVector_zero, one_smul]

/-- At the first position the power of the root vector is a power of the generator. -/
theorem isRootPower_gen (i : I) (w : List I) (h : q i i = ζ ^ (2 * C.d i)) :
    IsRootPower q C ζ (i :: w) ⟨0, Nat.succ_pos _⟩ (ι k) (ι k i ^ orderOf (q i i)) :=
  ⟨ι k i, (isRootVector_gen_iff q C ζ i w).2 h, rfl⟩

/-- For `a i j = -1` the second root vector is the braided commutator of the two generators. -/
theorem isRootVector_commutator {i j : I} (hij : j ≠ i) (h : C.cartan i j = -1)
    (hi : q i i = ζ ^ (2 * C.d i)) (hj : q j j = ζ ^ (2 * C.d j))
    (hq : q i j * q j i = q i i ^ C.cartan i j) (w : List I) :
    IsRootVector q C ζ (i :: j :: w) ⟨1, by simp⟩ x (x i * x j - q i j • (x j * x i)) := by
  have hβ : C.wordRoot (i :: j :: w) ⟨1, by simp⟩ = Finsupp.single i 1 + Finsupp.single j 1 := by
    change C.wordProd [i] (Finsupp.single j 1) = _
    simp [QuantumGroup.CartanDatum.wordProd, QuantumGroup.CartanDatum.rootLatticeReflection,
      QuantumGroup.CartanDatum.simpleCoroot, h, add_comm]
  have hp (a : I) : C.pairing a a = (2 * C.d a : ℕ) := by
    rw [QuantumGroup.CartanDatum.pairing, C.cartan_diag]
    push_cast
    ring
  have hij' : C.pairing i j = -C.d i := by rw [QuantumGroup.CartanDatum.pairing, h, mul_neg_one]
  have hji' : C.pairing j i = -C.d i := by rw [← hij', QuantumGroup.CartanDatum.pairing, ← C.symm]; rfl
  have hq' : q i j * q j i = (ζ ^ (-C.d i : ℤ)) ^ 2 := by
    rw [hq, hi, h, zpow_neg_one, zpow_neg, inv_pow, ← zpow_natCast, ← zpow_natCast, ← zpow_mul]
    push_cast
    rw [mul_comm]
  refine ⟨ι k i * ι k j - q i j • (ι k j * ι k i), ?_, by simp [Units.smul_def], fun a b =>
    if a = i ∧ b = j then q i j * (ζ ^ (-C.d i : ℤ))⁻¹ else 1, q i j * (ζ ^ (-C.d i : ℤ))⁻¹, ?_, ?_⟩
  · rw [hβ]
    refine sub_mem (Submodule.subset_span ⟨[i, j], by simp, by simp⟩) ?_
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨[j, i], by simp [add_comm], by simp⟩)
  · have hs (a : I) (ha : a ∈ (C.wordRoot (i :: j :: w) ⟨1, by simp⟩).support) : a = i ∨ a = j := by
      rw [hβ] at ha
      by_contra hn
      rw [not_or] at hn
      simp [Ne.symm hn.1, Ne.symm hn.2] at ha
    intro a ha b hb
    rcases hs a ha with rfl | rfl <;> rcases hs b hb with rfl | rfl
    · simp [hij.symm, hp, hi]
      norm_cast
    · simp [hij', hij, hij.symm]
    · simp only [hji', hij, hij.symm, and_self, if_false, if_true, mul_one]
      rw [← mul_assoc, mul_comm (q a b), hq', sq, mul_inv_cancel_right]
    · simp [hij, hp, hj]
      norm_cast
  · rw [uq_posRootVector_one k ζ C hij h, map_sub, Units.smul_def, map_smul, twist_two, twist_two]
    simp only [hij, hij.symm, and_self, if_false, if_true, one_smul, smul_sub, Units.smul_def]
    rw [smul_smul, ← Units.val_mul, zpow_neg, inv_inv, zpow_natCast, mul_inv_cancel_right]

/-- In the quantized enveloping algebra itself the root vectors are multiples of Lusztig's. -/
theorem exists_eq_smul {w : List I} {r : Fin w.length} {y : Uq k ζ (RootDatum.rootLattice C)}
    (h : IsRootVector (fun i j => ζ ^ C.pairing i j) C ζ w r (Uq.E k ζ _) y) :
    ∃ c : kˣ, y = c • Uq.posRootVector k ζ C w r := by
  obtain ⟨p, hp, rfl, σ, c, hσ, h⟩ := h
  obtain ⟨t, ht⟩ := exists_twist_eq_smul σ (Uq.E k ζ (RootDatum.rootLattice C))
    fun i hi j hj => mul_left_cancel (hσ i hi j hj)
  exact ⟨t⁻¹ * c, by rw [mul_smul, ← h, ht p hp, inv_smul_smul]⟩

/-- In finite type, when `ζ` is no root of unity, every position of a reduced word has a root
vector, for every braiding of Cartan type. -/
theorem exists_isRootVector [Fintype I] (hC : C.IsFiniteType) (hζ : ∀ n : ℕ, n ≠ 0 → ζ ^ n ≠ 1)
    (hi : ∀ i, q i i = ζ ^ (2 * C.d i)) (hq : ∀ i j, q i j * q j i = q i i ^ C.cartan i j)
    {w : List I} (hw : C.IsReducedWord w) (r : Fin w.length) : ∃ y, IsRootVector q C ζ w r x y := by
  classical
  have hp : Uq.posRootVector k ζ C w r ∈
      multidegreePart k (Uq.E k ζ (RootDatum.rootLattice C)) (C.wordRoot w r) := by
    refine Submodule.span_mono ?_ (Uq.mem_monomialSpan_E_of_mem_posPart
      (uq_posRootVector_mem_posPart k ζ C hC hζ hw r).1 (uq_posRootVector_mem_gradedPart k ζ C w r))
    rintro _ ⟨u, hu, rfl⟩
    exact ⟨u, hu, rfl⟩
  have hE : (fun i => lift k (Uq.E k ζ (RootDatum.rootLattice C)) (ι k i)) = Uq.E k ζ _ := by
    simp
  rw [← hE, ← MultidegreeSanity.map_multidegreePart] at hp
  obtain ⟨p, hp, hpE⟩ := hp
  let σ (i j : I) : kˣ := if WellOrderingRel i j then q i j * (ζ ^ C.pairing i j)⁻¹ else 1
  obtain ⟨hp', hpE'⟩ := untwist_mem σ (Uq.E k ζ (RootDatum.rootLattice C)) hp
  refine ⟨_, _, hp', rfl, σ, 1, fun i _ j _ => ?_, by rw [hpE', one_smul]; exact hpE⟩
  have hs : C.pairing j i = C.pairing i j := (C.symm i j).symm
  have hi' : q i i = ζ ^ C.pairing i i := by
    rw [hi, QuantumGroup.CartanDatum.pairing, C.cartan_diag, ← zpow_natCast]
    push_cast
    rw [mul_comm]
  have hij : q i j * q j i = ζ ^ C.pairing i j * ζ ^ C.pairing i j := by
    rw [hq, hi, ← zpow_add, ← zpow_natCast, ← zpow_mul, QuantumGroup.CartanDatum.pairing]
    push_cast
    congr 1
    ring
  rcases trichotomous_of WellOrderingRel i j with h | rfl | h
  · simp only [σ, if_pos h, if_neg (asymm h), mul_one]
    rw [mul_comm, inv_mul_cancel_right]
  · rw [hi']
  · simp only [σ, if_pos h, if_neg (asymm h), mul_one, hs]
    rw [← mul_assoc, hij, mul_inv_cancel_right]

end RootVector

end Published3.Nichols.RootVectorSanity
