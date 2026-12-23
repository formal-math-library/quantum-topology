import Canon.Other.Proofs.Lemmas.QuantumInvariant.Cyclotomic.BraidDecomposition
import Canon.Other.Proofs.Lemmas.QuantumInvariant.Cyclotomic.EvenExponential
import Canon.Other.Proofs.Lemmas.QuantumInvariant.Cyclotomic.Symmetry

/-!
# Divisibility of the cyclotomic coefficients of a closed braid

Cut a closed braid at the base of one component and let the other components keep their indices in
the `s_p`. If the cut does not depend on the label there, it is a function `G` of the dimension
`N` of that component given at every bound `K` by one exponential sum `P_K`, and the labels `0`
and `N` show that `P_K(-N) - P_K(N)` is a multiple of `∏ (q ^ j - q ^ N)` over `N < j ≤ K`. So
the coefficient of `s_k` is a multiple of `{2k+1}_k [k+1]`.

## Main results

* `Canon.BraidWord.dvd_expansionCoeff`
-/

noncomputable section

open Finset LaurentPolynomial

namespace Canon

variable {R : Type*} [CommRing R] (v : Rˣ)

lemma exists_laurent_eq_of_mem_expSums {f : ℤ → R} (hf : f ∈ expSums v) (s : ℤ) :
    ∃ H : R[T;T⁻¹], ∀ n : ℤ, eval₂ (RingHom.id R) (v ^ (2 * n)) H = f (n + s) := by
  induction hf using Algebra.adjoin_induction with
  | algebraMap r => exact ⟨C r, fun n => by simp⟩
  | add f g _ _ hf hg =>
    obtain ⟨a, ha⟩ := hf
    obtain ⟨b, hb⟩ := hg
    exact ⟨a + b, fun n => by simp [ha, hb]⟩
  | mul f g _ _ hf hg =>
    obtain ⟨a, ha⟩ := hf
    obtain ⟨b, hb⟩ := hg
    exact ⟨a * b, fun n => by simp [ha, hb]⟩
  | mem f hf =>
    obtain ⟨e, rfl⟩ := hf
    refine ⟨C ((v ^ (2 * e * s) : Rˣ) : R) * T e, fun n => ?_⟩
    rw [eval₂_C_mul_T, RingHom.id_apply, ← zpow_mul, ← Units.val_mul, ← zpow_add]
    ring_nf

/-- A product of brackets `{N + s}`, one power of `v ^ N` at each, is an exponential sum. -/
lemma prod_qBraceProd_mem_expSums (s : Multiset (ℤ × ℕ)) :
    (fun N : ℤ => ((v ^ (N * ((s.map Prod.snd).sum : ℕ)) : Rˣ) : R) *
      (s.map fun x => qBraceProd v (N + x.1) x.2).prod) ∈ expSums v := by
  induction s using Multiset.induction with
  | empty =>
    simp only [Multiset.map_zero, Multiset.sum_zero, Multiset.prod_zero, Nat.cast_zero, mul_zero,
      zpow_zero, Units.val_one, mul_one]
    exact one_mem (expSums v)
  | cons x s ih =>
    have hfac : (fun N : ℤ => ((v ^ (N * (x.2 : ℤ)) : Rˣ) : R) * qBraceProd v (N + x.1) x.2) =
        ∏ i ∈ range x.2, ((algebraMap R (ℤ → R) ((v ^ (x.1 - i) : Rˣ) : R) *
            fun N : ℤ => ((v ^ (2 * 1 * N) : Rˣ) : R)) -
          algebraMap R (ℤ → R) ((v ^ (-(x.1 - i)) : Rˣ) : R)) := by
      ext N
      simp only [prod_apply, Pi.sub_apply, Pi.mul_apply, Pi.algebraMap_apply,
        Algebra.algebraMap_self, RingHom.id_apply, qBraceProd]
      rw [show ((v ^ (N * (x.2 : ℤ)) : Rˣ) : R) = ∏ _i ∈ range x.2, ((v ^ N : Rˣ) : R) by
        rw [prod_const, card_range, ← Units.val_pow_eq_pow_val, ← zpow_natCast, ← zpow_mul],
        ← prod_mul_distrib]
      refine prod_congr rfl fun i _ => ?_
      simp only [qBrace, mul_sub, ← Units.val_mul, ← zpow_add]
      ring_nf
    have hmem : (fun N : ℤ => ((v ^ (N * (x.2 : ℤ)) : Rˣ) : R) * qBraceProd v (N + x.1) x.2) ∈
        expSums v := hfac ▸ prod_mem fun i _ =>
      sub_mem (mul_mem (Subalgebra.algebraMap_mem _ _) (zpow_mem_expSums v 1))
        (Subalgebra.algebraMap_mem _ _)
    convert mul_mem hmem ih using 1
    ext N
    simp only [Multiset.map_cons, Multiset.sum_cons, Multiset.prod_cons, Pi.mul_apply,
      Nat.cast_add, mul_add, zpow_add, Units.val_mul]
    ring

lemma qBraceProd_self_dvd_cyclotomicProd {M hi : ℕ} (h : M < hi) :
    qBraceProd v M M ∣ cyclotomicProd v 1 hi := by
  refine (?_ : qBraceProd v M M ∣ cyclotomicProd v 1 (M + 1)).trans
    (cyclotomicProd_dvd v le_rfl h)
  induction M with
  | zero => simp [qBraceProd]
  | succ M ih =>
    rw [qBraceProd_succ', cyclotomicProd, prod_Ico_succ_top (by omega), ← cyclotomicProd,
      Nat.cast_succ, add_sub_cancel_right, mul_comm]
    refine mul_dvd_mul (ih (by omega)) ⟨((v ^ ((M : ℤ) + 1) : Rˣ) : R), ?_⟩
    simp only [qBrace, sub_mul, ← Units.val_mul, ← zpow_add]
    ring_nf
    simp
    ring

lemma cyclotomicProd_dvd_prod_rootFactor (a K : ℕ) :
    cyclotomicProd v 1 (K + 1 - a) ∣ ∏ j ∈ Icc ((a : ℤ) + 1) K, rootFactor v j a := by
  have himg : Icc ((a : ℤ) + 1) K = (Ico 1 (K + 1 - a)).image fun i : ℕ => (a : ℤ) + i := by
    ext j
    simp only [mem_Icc, mem_image, mem_Ico]
    exact ⟨fun h => ⟨(j - a).toNat, by omega, by omega⟩, by rintro ⟨i, hi, rfl⟩; omega⟩
  rw [himg, prod_image fun i _ i' _ h => by simpa using h, cyclotomicProd]
  refine prod_dvd_prod_of_dvd _ _ fun i _ => ⟨-((v ^ (2 * (a : ℤ)) : Rˣ) : R), ?_⟩
  simp only [rootFactor, sub_mul, mul_neg, ← Units.val_mul, ← zpow_add]
  ring_nf

/-- Vanishing sums over products of the `s_p`, on a set of colours closed downwards, have vanishing
coefficients there. -/
lemma eq_zero_of_sum_prod_cyclotomicBasis_eq_zero {X : Type*} [Fintype X] [DecidableEq X]
    [IsDomain R] (hv : ∀ i : ℕ, 0 < i → qBrace v i ≠ 0) {P : (X → ℕ) → Prop}
    (hP : ∀ p q, (∀ j, q j ≤ p j) → P p → P q) {F : (X → ℕ) → R}
    (h : ∀ n : X → ℕ, P n → ∑ p ∈ Fintype.piFinset fun j => range (n j + 1),
      F p * ∏ j, cyclotomicBasis v (p j) (n j) = 0) :
    ∀ p, P p → F p = 0 := by
  suffices ∀ d p, ∑ j, p j = d → P p → F p = 0 from fun p => this _ p rfl
  intro d
  induction d using Nat.strong_induction_on with
  | _ d ih =>
    intro p hd hp
    have h' := h p hp
    rw [sum_eq_single p (fun q hq hqp => ?_) (fun h => absurd (Fintype.mem_piFinset.2 fun j =>
      mem_range.2 (Nat.lt_succ_self _)) h)] at h'
    · refine (mul_eq_zero.1 h').resolve_right (prod_ne_zero_iff.2 fun j _ => ?_)
      rw [cyclotomicBasis_self]
      refine prod_ne_zero_iff.2 fun t ht => ?_
      have := mem_range.1 ht
      rw [← Nat.cast_sub this.le]
      exact hv _ (by omega)
    · have hle : ∀ j, q j ≤ p j := fun j =>
        Nat.lt_succ_iff.1 (mem_range.1 (Fintype.mem_piFinset.1 hq j))
      obtain ⟨j, hj⟩ := Function.ne_iff.1 hqp
      rw [ih _ (hd ▸ sum_lt_sum (fun j _ => hle j) ⟨j, mem_univ j, (hle j).lt_of_ne hj⟩) q rfl
        (hP p q hle hp), zero_mul]

lemma eval₂_T_two_injective :
    Function.Injective (eval₂ (Int.castRingHom ℤ[T;T⁻¹]) ((isUnit_T (R := ℤ) 1).unit ^ 2)) := by
  have hcoeff : ∀ (f : ℤ[T;T⁻¹]) (n : ℤ),
      (eval₂ (Int.castRingHom ℤ[T;T⁻¹]) ((isUnit_T (R := ℤ) 1).unit ^ 2) f).coeff (2 * n) =
        f.coeff n := by
    intro f n
    induction f using LaurentPolynomial.induction_on' with
    | add p q hp hq => simp [map_add, AddMonoidAlgebra.coeff_add, hp, hq]
    | C_mul_T k a =>
      rw [eval₂_C_mul_T, eq_intCast (Int.castRingHom ℤ[T;T⁻¹]), ← zpow_natCast _ 2, ← zpow_mul,
        unit_T_one_zpow]
      rw [show ((a : ℤ[T;T⁻¹])) = C a from (eq_intCast C a).symm, ← single_eq_C_mul_T,
        ← single_eq_C_mul_T]
      simp only [AddMonoidAlgebra.coeff_single, Finsupp.single_apply]
      split_ifs <;> omega
  intro f g h
  refine AddMonoidAlgebra.ext (Finsupp.ext fun n => ?_)
  rw [← hcoeff f, ← hcoeff g, h]

namespace BraidWord

open BraidGroup Equiv

variable {m : ℕ} {C : Type*} [Fintype C] [DecidableEq C] (w : BraidWord m) (c : Fin m → C)
  (b : C → Fin m)

/-- The cut at the base of `i` with the label `a` there, as a function of the dimension `N` of
`i`, at the indices `q` of the other components and with steps below `K`. -/
def cutCoeff (i : C) (q : C → ℕ) (K : ℕ) (a N : ℤ) : R :=
  ∑ k ∈ Fintype.piFinset fun _ : Fin w.length => range K, stepCoeff w b v k *
    (∏ j ∈ univ.erase i, eval₂ (Int.castRingHom R) v (componentCoeff w c b j k (q j))) *
    componentTerm w c b v i k 1 N a

lemma map_cutCoeff {S : Type*} [CommRing S] (φ : R →+* S) (i : C) (q : C → ℕ) (K : ℕ) (a N : ℤ) :
    φ (cutCoeff v w c b i q K a N) =
      cutCoeff (Units.map (φ : R →* S) v) w c b i q K a N := by
  have heval : ∀ f : ℤ[T;T⁻¹], φ (eval₂ (Int.castRingHom R) v f) =
      eval₂ (Int.castRingHom S) (Units.map (φ : R →* S) v) f := fun f => by
    induction f using LaurentPolynomial.induction_on' with
    | add p q hp hq => simp [map_add, hp, hq]
    | C_mul_T k a => simp [← map_zpow]
  simp only [cutCoeff, map_sum, map_mul, map_prod, heval, componentTerm_eq, map_multiset_prod,
    Multiset.map_map, Function.comp_def, map_qChoose, map_qBraceProd]
  refine sum_congr rfl fun k _ => ?_
  simp only [stepCoeff, apply_ite φ, map_zero, map_mul, map_pow, map_neg, map_one, ← map_zpow,
    Units.coe_map, MonoidHom.coe_coe]

variable {w c b} (hc : ∀ p q, c p = c q ↔ (toPerm (ofWord w)).SameCycle p q)
  (hb : ∀ j, c (b j) = j) (hlink : ∀ X, linkForm w c X = 0)
include hc hb hlink

/-- The steps that do not fit the indices and the dimension do not contribute to a cut. -/
lemma cut_term_eq_zero (i : C) (q : C → ℕ) {K : ℕ} (hq : ∀ j, j ≠ i → q j < K) {a N : ℕ}
    (ha : a < N) (hN : N ≤ K) {k : Fin w.length → ℕ}
    (hk : k ∉ Fintype.piFinset fun _ => range K) :
    stepCoeff w b v k *
      (∏ j ∈ univ.erase i, eval₂ (Int.castRingHom R) v (componentCoeff w c b j k (q j))) *
      componentTerm w c b v i k 1 N a = 0 := by
  by_cases ho : afterLabels w k (closedOffset w b k) = closedOffset w b k
  swap
  · rw [stepCoeff, if_neg ho, zero_mul, zero_mul]
  simp only [Fintype.mem_piFinset, mem_range, not_forall, not_lt] at hk
  obtain ⟨t, ht⟩ := hk
  rcases eq_or_ne (stepComponent w c t) i with hti | hti
  · refine mul_eq_zero_of_right _ ?_
    by_contra h
    have hf := right_ne_zero_of_mul h
    have hb0 : closedOffset w b k (b i) = 0 := (closedOffset_spec hc hb ho).2.1 i
    have hclosed : afterLabels w k (fun p => (a : ℤ) + closedOffset w b k p) =
        fun p => (a : ℤ) + closedOffset w b k p := by
      have h := afterLabels_add w k (closedOffset w b k) fun _ => (a : ℤ)
      rw [ho] at h
      simp only [show (fun p => (a : ℤ) + closedOffset w b k p) =
        closedOffset w b k + fun _ => (a : ℤ) from funext fun p => add_comm _ _]
      exact h
    have hbox := fun p hp => mem_colourBox_of_fallProd_ne_zero hc hb hclosed hf
      (by simp [hb0]) (by simp [hb0]; omega) (p := p) hp
    have := lt_of_fallProd_ne_zero hf (fun p hp => (hbox p hp).1) (fun p hp => by
      rw [hclosed]
      refine (hbox p ?_).2
      rw [← hp]
      exact (congrFun (comp_eq_of_sameCycle hc) p).symm) t hti
    omega
  · refine mul_eq_zero_of_left (mul_eq_zero_of_right _ (prod_eq_zero
      (mem_erase.2 ⟨hti, mem_univ _⟩) ?_)) _
    rw [componentCoeff_eq_zero hc hb hlink ho rfl ((hq _ hti).trans_le ht), map_zero]

/-- A cut does not depend on the bound of the steps. -/
lemma cutCoeff_eq_of_le (i : C) (q : C → ℕ) {K K' : ℕ} (hq : ∀ j, j ≠ i → q j < K) {a N : ℕ}
    (ha : a < N) (hN : N ≤ K) (hK : K ≤ K') :
    cutCoeff v w c b i q K a N = cutCoeff v w c b i q K' a N :=
  sum_subset (Fintype.piFinset_subset _ _ fun _ => range_subset_range.2 hK) fun _ _ hk =>
    cut_term_eq_zero v hc hb hlink i q hq ha hN hk

omit [Fintype C] in
/-- As a function of the dimension a cut is an exponential sum. -/
lemma componentTerm_mem_expSums {k : Fin w.length → ℕ}
    (ho : afterLabels w k (closedOffset w b k) = closedOffset w b k) (i : C) (a : ℤ) :
    (fun N => componentTerm w c b v i k 1 N a) ∈ expSums v := by
  obtain ⟨r, hr⟩ := odd_componentExp_add hc hb hlink ho i
  set F := falls i w k c (closedOffset w b k)
  set s := F.map fun x => ((-1 - a - x.1 + x.2 : ℤ), x.2)
  have hcard : (((F.bind stepLevels).card : ℕ) : ℤ) = ((s.map Prod.snd).sum : ℕ) := by
    rw [Multiset.card_bind, Multiset.map_map]
    simp [stepLevels, Function.comp_def]
  have heq : (fun N => componentTerm w c b v i k 1 N a) =
      algebraMap R (ℤ → R) (((v ^ ((-1 - 2 * a) * (componentExp w c b i k + 1)) : Rˣ) : R) *
          (F.map fun x => qChoose v (a + x.1) x.2).prod) *
        ((fun N : ℤ => ((v ^ (2 * (r + 1 - ((s.map Prod.snd).sum : ℕ)) * N) : Rˣ) : R)) *
          fun N : ℤ => ((v ^ (N * ((s.map Prod.snd).sum : ℕ)) : Rˣ) : R) *
            (s.map fun x => qBraceProd v (N + x.1) x.2).prod) := by
    ext N
    have hprod : (F.map fun x => qBraceProd v (N - 1 - a - x.1 + x.2) x.2).prod =
        (s.map fun x => qBraceProd v (N + x.1) x.2).prod := by
      rw [Multiset.map_map]
      refine congrArg Multiset.prod (Multiset.map_congr rfl fun x _ => ?_)
      simp only [Function.comp_apply]
      ring_nf
    simp only [componentTerm_eq, Pi.mul_apply, Pi.algebraMap_apply, Algebra.algebraMap_self,
      RingHom.id_apply]
    rw [hcard] at hr
    rw [hprod, show (N - 1 - 2 * a) * (componentExp w c b i k + 1) =
      (-1 - 2 * a) * (componentExp w c b i k + 1) +
        (2 * (r + 1 - ((s.map Prod.snd).sum : ℕ)) * N + N * ((s.map Prod.snd).sum : ℕ)) by
      linear_combination N * hr, zpow_add, zpow_add]
    simp only [Units.val_mul]
    ring
  rw [heq]
  exact mul_mem (Subalgebra.algebraMap_mem _ _)
    (mul_mem (zpow_mem_expSums v _) (prod_qBraceProd_mem_expSums v s))

lemma cutCoeff_mem_expSums (i : C) (q : C → ℕ) (K : ℕ) (a : ℤ) :
    (fun N => cutCoeff v w c b i q K a N) ∈ expSums v := by
  have h : (fun N => cutCoeff v w c b i q K a N) =
      ∑ k ∈ Fintype.piFinset fun _ : Fin w.length => range K, algebraMap R (ℤ → R)
        (stepCoeff w b v k *
          ∏ j ∈ univ.erase i, eval₂ (Int.castRingHom R) v (componentCoeff w c b j k (q j))) *
        fun N : ℤ => componentTerm w c b v i k 1 N a := by
    ext N
    simp [cutCoeff]
  rw [h]
  refine sum_mem fun k _ => ?_
  by_cases ho : afterLabels w k (closedOffset w b k) = closedOffset w b k
  · exact mul_mem (Subalgebra.algebraMap_mem _ _)
      (componentTerm_mem_expSums v hc hb hlink ho i a)
  · simp [stepCoeff, ho]

/-- A cut of the state sum, expanded in the other components. -/
lemma cutValue_eq_sum_cutCoeff (A : Rˣ) (i : C) (n : C → ℕ) {a K : ℕ}
    (ha : a < n i + 1) (hK : ∀ j, n j + 1 ≤ K) :
    cutValue A w c (fun j => n j + 1) (b i) a =
      ∑ q ∈ Fintype.piFinset fun j => range (Function.update n i 0 j + 1),
        cutCoeff (A ^ 2) w c b i q K a ((n i + 1 : ℕ) : ℤ) *
          ∏ j, cyclotomicBasis (A ^ 2) (q j) (Function.update n i 0 j) := by
  classical
  have hpiv : pivot A (n i + 1) a * (((A ^ 2) ^ ((n i : ℤ) - 2 * a) : Rˣ) : R) = 1 := by
    rw [pivot, ← Units.val_mul, ← zpow_add]
    simp
  set F : C → ℤ → R := fun j x => if j = i then (if x = (a : ℤ) then 1 else 0) else 1
  have hF : ∀ x : C → ℤ, ∏ j, F j (x j) = if x i = (a : ℤ) then 1 else 0 := fun x => by
    rw [← mul_prod_erase univ _ (mem_univ i), prod_eq_one fun j hj => by
      simp [F, (mem_erase.1 hj).1], mul_one]
    simp [F]
  have hmul : pivot A (n i + 1) a * cutValue A w c (fun j => n j + 1) (b i) a =
      ∑ k ∈ Fintype.piFinset fun _ : Fin w.length => range (univ.sup fun j => n j + 1),
        stepCoeff w b (A ^ 2) k *
          ∏ j, ∑ x ∈ range (n j + 1),
            F j x * componentTerm w c b (A ^ 2) j k 0 ((n j + 1 : ℕ) : ℤ) x := by
    simp only [← sum_closed_mul_eq A hc hb hlink]
    rw [sum_comm, cutValue, mul_sum, sum_filter]
    refine sum_congr rfl fun x _ => ?_
    rw [hF fun j => x (b j)]
    split_ifs with hx
    · simp only [one_mul, closedSum, mul_sum]
      refine sum_congr rfl fun k _ => ?_
      rw [← mul_prod_erase univ _ (mem_univ (b i)), hb, hx, mul_assoc]
    · simp
  have hstep : ∀ k : Fin w.length → ℕ, (((A ^ 2) ^ ((n i : ℤ) - 2 * a) : Rˣ) : R) *
      (stepCoeff w b (A ^ 2) k * ∏ j, ∑ x ∈ range (n j + 1),
        F j x * componentTerm w c b (A ^ 2) j k 0 ((n j + 1 : ℕ) : ℤ) x) =
      ∑ q ∈ Fintype.piFinset fun j => range (Function.update n i 0 j + 1),
        stepCoeff w b (A ^ 2) k *
          (∏ j ∈ univ.erase i,
            eval₂ (Int.castRingHom R) (A ^ 2) (componentCoeff w c b j k (q j))) *
          componentTerm w c b (A ^ 2) i k 1 ((n i + 1 : ℕ) : ℤ) a *
          ∏ j, cyclotomicBasis (A ^ 2) (q j) (Function.update n i 0 j) := by
    intro k
    by_cases ho : afterLabels w k (closedOffset w b k) = closedOffset w b k
    swap
    · simp [stepCoeff, ho]
    have hi : ∑ x ∈ range (n i + 1),
        F i x * componentTerm w c b (A ^ 2) i k 0 ((n i + 1 : ℕ) : ℤ) x =
          componentTerm w c b (A ^ 2) i k 0 ((n i + 1 : ℕ) : ℤ) a := by
      rw [sum_eq_single a (fun x _ hx => by simp [F, hx])
        fun h => absurd (mem_range.2 ha) h]
      simp [F]
    have hother : ∀ j ∈ univ.erase i, ∑ x ∈ range (n j + 1),
        F j x * componentTerm w c b (A ^ 2) j k 0 ((n j + 1 : ℕ) : ℤ) x =
          ∑ p ∈ range (Function.update n i 0 j + 1),
            eval₂ (Int.castRingHom R) (A ^ 2) (componentCoeff w c b j k p) *
              cyclotomicBasis (A ^ 2) p (Function.update n i 0 j) := fun j hj => by
      simp [F, (mem_erase.1 hj).1, ← componentSum_eq_sum_coeff hc hb hlink ho,
        componentSum_eq_sum]
    have hterm : (((A ^ 2) ^ ((n i : ℤ) - 2 * a) : Rˣ) : R) *
        componentTerm w c b (A ^ 2) i k 0 ((n i + 1 : ℕ) : ℤ) a =
          componentTerm w c b (A ^ 2) i k 1 ((n i + 1 : ℕ) : ℤ) a := by
      simp only [componentTerm]
      rw [← mul_assoc, ← Units.val_mul, ← zpow_add]
      push_cast
      ring_nf
    rw [← mul_prod_erase univ _ (mem_univ i), hi, prod_congr rfl hother,
      show ∀ (x s t y : R), x * (s * (t * y)) = s * (x * t) * y by intros; ring, hterm]
    have hprod : ∀ q ∈ Fintype.piFinset fun j => range (Function.update n i 0 j + 1),
        ∏ j, cyclotomicBasis (A ^ 2) (q j) (Function.update n i 0 j) =
          ∏ j ∈ univ.erase i, cyclotomicBasis (A ^ 2) (q j) (Function.update n i 0 j) := by
      intro q hq
      have := Fintype.mem_piFinset.1 hq i
      simp only [Function.update_self, zero_add, range_one, mem_singleton] at this
      rw [← mul_prod_erase univ _ (mem_univ i), this, Function.update_self,
        cyclotomicBasis_zero_zero, one_mul]
    symm
    rw [sum_congr rfl fun q hq => by rw [hprod q hq,
      show ∀ x y z t : R, x * y * z * t = x * z * (y * t) by intros; ring, ← prod_mul_distrib]]
    have hsum := prod_sum (univ.erase i) (fun j => range (Function.update n i 0 j + 1))
      fun j p => eval₂ (Int.castRingHom R) (A ^ 2) (componentCoeff w c b j k p) *
        cyclotomicBasis (A ^ 2) p (Function.update n i 0 j)
    rw [hsum, mul_sum]
    refine sum_bij' (fun q _ => fun j _ => q j) (fun q _ => fun j => if h : j ∈ univ.erase i then
      q j h else 0) (fun q hq => ?_) (fun q hq => ?_) (fun q hq => ?_) (fun q hq => ?_)
      fun q hq => ?_
    · exact mem_pi.2 fun j _ => Fintype.mem_piFinset.1 hq j
    · refine Fintype.mem_piFinset.2 fun j => ?_
      split_ifs with h
      · exact mem_pi.1 hq j h
      · obtain rfl : j = i := by simpa using h
        simp
    · funext j
      split_ifs with h
      · rfl
      · obtain rfl : j = i := by simpa using h
        simpa [eq_comm] using (Fintype.mem_piFinset.1 hq j)
    · funext j h
      simp [h]
    · rw [← prod_attach (univ.erase i) fun j =>
        eval₂ (Int.castRingHom R) (A ^ 2) (componentCoeff w c b j k (q j)) *
          cyclotomicBasis (A ^ 2) (q j) (Function.update n i 0 j)]
  calc cutValue A w c (fun j => n j + 1) (b i) a
      = (((A ^ 2) ^ ((n i : ℤ) - 2 * a) : Rˣ) : R) *
          (pivot A (n i + 1) a * cutValue A w c (fun j => n j + 1) (b i) a) := by
        rw [← mul_assoc, mul_comm _ (pivot A (n i + 1) (a : ℤ)), hpiv, one_mul]
    _ = _ := by
      rw [hmul, mul_sum, sum_congr rfl fun k _ => hstep k, sum_comm]
      refine sum_congr rfl fun q hq => ?_
      rw [← sum_mul]
      refine congrArg (· * _) (sum_subset (Fintype.piFinset_subset _ _ fun _ =>
        range_subset_range.2 (Finset.sup_le fun j _ => hK j)) fun k _ hk =>
          cut_term_eq_zero _ hc hb hlink i q (fun j hj => ?_) ha
            (le_sup (f := fun j => n j + 1) (mem_univ i)) hk)
      have := mem_range.1 (Fintype.mem_piFinset.1 hq j)
      rw [Function.update_of_ne hj] at this
      exact this.trans_le (le_sup (f := fun j => n j + 1) (mem_univ j))

/-- If the cut at the base of `i` does not depend on the label, neither do the cuts expanded in the
other components. -/
lemma cutCoeff_eq_zero_label (i : C)
    (hcut : ∀ (n : C → ℕ) (a : ℕ), a < n (c (b i)) →
      cutValue (isUnit_T (R := ℤ) 1).unit w c n (b i) a =
        cutValue (isUnit_T (R := ℤ) 1).unit w c n (b i) 0)
    (q : C → ℕ) {K a N : ℕ} (hq : ∀ j, j ≠ i → q j < K) (ha : a < N) (hN : N ≤ K) :
    cutCoeff (isUnit_T (R := ℤ) 1).unit w c b i q K a N =
      cutCoeff (isUnit_T (R := ℤ) 1).unit w c b i q K 0 N := by
  have hu : Units.map (eval₂ (Int.castRingHom ℤ[T;T⁻¹]) ((isUnit_T (R := ℤ) 1).unit ^ 2) :
      ℤ[T;T⁻¹] →* ℤ[T;T⁻¹]) (isUnit_T (R := ℤ) 1).unit = (isUnit_T (R := ℤ) 1).unit ^ 2 :=
    Units.ext ((eval₂_T _ _ _).trans (by rw [zpow_one]))
  set u := (isUnit_T (R := ℤ) 1).unit with hudef
  let D : (C → ℕ) → ℤ[T;T⁻¹] := fun p =>
    let K' := max K (univ.sup p + 1)
    cutCoeff u w c b i (Function.update p i 0) K' a N -
      cutCoeff u w c b i (Function.update p i 0) K' 0 N
  have hD := eq_zero_of_sum_prod_cyclotomicBasis_eq_zero u qBrace_unit_T_ne_zero
    (P := fun n => n i = 0)
    (fun _ _ hle hp => Nat.le_zero.1 ((hle i).trans_eq hp)) (F := D)
    (fun n hn => eval₂_T_two_injective ?_) (Function.update q i 0) (Function.update_self ..)
  · simp only [D, Function.update_idem] at hD
    have hupd : ∀ (K' a' : ℕ), cutCoeff u w c b i (Function.update q i 0) K' a' N =
        cutCoeff u w c b i q K' a' N := fun K' a' => sum_congr rfl fun k _ => by
      rw [prod_congr rfl fun j hj => by rw [Function.update_of_ne (mem_erase.1 hj).1]]
    have h0 : (0 : ℤ) = ((0 : ℕ) : ℤ) := Nat.cast_zero.symm
    rw [h0, hupd, hupd, sub_eq_zero] at hD
    rw [h0, cutCoeff_eq_of_le _ hc hb hlink i q hq ha hN (le_max_left K _),
      cutCoeff_eq_of_le _ hc hb hlink i q hq (ha.trans_le' (Nat.zero_le a)) hN (le_max_left K _)]
    exact hD
  · rw [map_zero]
    obtain ⟨M, rfl⟩ : ∃ M, N = M + 1 := ⟨N - 1, by omega⟩
    set n' := Function.update n i M
    have hupd : Function.update n' i 0 = n := by
      simp only [n', Function.update_idem]
      exact Function.update_eq_self_iff.2 hn.symm
    set K' := max K (univ.sup fun j => n j + 1)
    have hK' : ∀ j, n' j + 1 ≤ K' := fun j => by
      rcases eq_or_ne j i with rfl | hj
      · simp only [n', Function.update_self]
        exact hN.trans (le_max_left _ _)
      · simp only [n', Function.update_of_ne hj]
        exact (le_sup (f := fun j => n j + 1) (mem_univ j)).trans (le_max_right _ _)
    have hni : n' i + 1 = M + 1 := by simp [n']
    have h := hcut (fun j => n' j + 1) a (by rw [hb, hni]; exact ha)
    rw [show (0 : ℤ) = ((0 : ℕ) : ℤ) from Nat.cast_zero.symm,
      cutValue_eq_sum_cutCoeff hc hb hlink u i n' (hni ▸ ha) hK',
      cutValue_eq_sum_cutCoeff hc hb hlink u i n' (hni ▸ (by omega : 0 < M + 1)) hK', hupd,
      ← sub_eq_zero,
      ← sum_sub_distrib] at h
    rw [map_sum, ← h]
    refine sum_congr rfl fun p hp => ?_
    have hpi : Function.update p i 0 = p := by
      refine Function.update_eq_self_iff.2 ?_
      have := mem_range.1 (Fintype.mem_piFinset.1 hp i)
      omega
    have hp' : ∀ j, p j ≤ n j := fun j =>
      Nat.lt_succ_iff.1 (mem_range.1 (Fintype.mem_piFinset.1 hp j))
    have hq' : ∀ j, j ≠ i → p j < max K (univ.sup p + 1) := fun j _ =>
      (Nat.lt_succ_of_le (le_sup (mem_univ j))).trans_le (le_max_right _ _)
    have hle : max K (univ.sup p + 1) ≤ K' :=
      max_le (le_max_left _ _) (Nat.succ_le_of_lt ((Finset.sup_lt_iff (by
        exact lt_of_lt_of_le (by omega : 0 < K) (le_max_left _ _))).2 fun j _ =>
          (Nat.lt_succ_of_le (hp' j)).trans_le
            ((le_sup (f := fun j => n j + 1) (mem_univ j)).trans (le_max_right _ _))))
    simp only [D, hpi, map_mul, map_sub, map_prod, map_cyclotomicBasis, map_cutCoeff, hudef, hni]
    simp only [hudef] at hu
    rw [hu]
    rw [sub_mul, show (0 : ℤ) = ((0 : ℕ) : ℤ) from Nat.cast_zero.symm,
      cutCoeff_eq_of_le _ hc hb hlink i p hq' ha (hN.trans (le_max_left _ _)) hle,
      cutCoeff_eq_of_le _ hc hb hlink i p hq' (by omega : 0 < M + 1)
        (hN.trans (le_max_left _ _)) hle]

/-- If the cut at the base of the component `i` does not depend on the label, the coefficient of
`∏ s_(p j)` is a multiple of `{2k+1}_k [k+1]` for `k = p i`. -/
theorem dvd_expansionCoeff (i : C)
    (hcut : ∀ (n : C → ℕ) (a : ℕ), a < n (c (b i)) →
      cutValue (isUnit_T (R := ℤ) 1).unit w c n (b i) a =
        cutValue (isUnit_T (R := ℤ) 1).unit w c n (b i) 0)
    (p : C → ℕ) :
    qBraceProd (isUnit_T (R := ℤ) 1).unit (2 * p i + 1 : ℕ) (p i) *
        qNat (isUnit_T (R := ℤ) 1).unit (p i + 1) ∣
      expansionCoeff w c b (isUnit_T (R := ℤ) 1).unit p := by
  set u := (isUnit_T (R := ℤ) 1).unit
  set S := univ.sup p + 1
  have hS : ∀ j, j ≠ i → p j < S := fun j _ => Nat.lt_succ_of_le (le_sup (mem_univ j))
  have huv : ∀ e : ℤ, u ^ e = 1 → e = 0 := fun e he => by
    have h : (T e : ℤ[T;T⁻¹]) = T 0 := by rw [← unit_T_one_zpow, he, Units.val_one, T_zero]
    by_contra hne
    have h' := congrArg (fun f : ℤ[T;T⁻¹] => f.coeff e) h
    simp [LaurentPolynomial.T_apply, -T_zero, Ne.symm hne] at h'
  set G : ℕ → ℤ[T;T⁻¹] := fun n =>
    cutCoeff u w c b i p (max (n + 1) S) 0 ((n + 1 : ℕ) : ℤ) with hG
  have hGK : ∀ n K, n + 1 ≤ K → S ≤ K → G n = cutCoeff u w c b i p K 0 ((n + 1 : ℕ) : ℤ) :=
    fun n K h h' => cutCoeff_eq_of_le u hc hb hlink i p (a := 0)
      (fun j hj => (hS j hj).trans_le (le_max_right _ _)) n.succ_pos (le_max_left _ _)
      (max_le h h')
  obtain ⟨d, hd, hdG⟩ := exists_coeff_dvd_of_symmetric u qBrace_unit_T_ne_zero (G := G) fun M => by
    set K := max (2 * M + 1) S
    set P : ℤ → ℤ[T;T⁻¹] := fun N => cutCoeff u w c b i p K 0 N with hP
    obtain ⟨H, hH⟩ := exists_laurent_eq_of_mem_expSums u
      (cutCoeff_mem_expSums u hc hb hlink i p K 0) 1
    refine ⟨H, fun n hn => ?_⟩
    have hpos : G n = P ((n + 1 : ℕ) : ℤ) := hGK n K (by omega) (le_max_right _ _)
    refine ⟨by rw [hH, hpos]; simp [hP], ?_⟩
    rw [hH, hpos, show -(n : ℤ) - 2 + 1 = -((n + 1 : ℕ) : ℤ) by push_cast; ring]
    have hneg : P (-((n + 1 : ℕ) : ℤ)) =
        cutCoeff u w c b i p K ((n + 1 : ℕ) : ℤ) ((n + 1 : ℕ) : ℤ) :=
      sum_congr rfl fun k _ => by rw [componentTerm_neg, zero_add]
    set f : ℤ → ℤ[T;T⁻¹] := (fun N => cutCoeff u w c b i p K ((n + 1 : ℕ) : ℤ) N) - P
    have hf : f ∈ expSums u := sub_mem (cutCoeff_mem_expSums u hc hb hlink i p K _)
      (cutCoeff_mem_expSums u hc hb hlink i p K 0)
    have h0 : ∀ j ∈ Icc (((n + 1 : ℕ) : ℤ) + 1) K, f j = 0 := fun j hj => by
      obtain ⟨hj₁, hj₂⟩ := mem_Icc.1 hj
      lift j to ℕ using by omega
      simp only [f, Pi.sub_apply, hP, sub_eq_zero]
      exact cutCoeff_eq_zero_label hc hb hlink i hcut p
        (fun t ht => (hS t ht).trans_le (le_max_right _ _)) (by omega) (by omega)
    have hdvd := (qBraceProd_self_dvd_cyclotomicProd u (M := M) (hi := K + 1 - (n + 1))
      (by omega)).trans ((cyclotomicProd_dvd_prod_rootFactor u (n + 1) K).trans
        (prod_rootFactor_dvd huv hf h0 _))
    simp only [hP, Pi.sub_apply, f] at hneg hdvd ⊢
    rw [hneg]
    exact (dvd_neg.2 hdvd).trans (dvd_of_eq (by ring))
  set q : ℕ → C → ℕ := fun r => Function.update p i r
  have hsum : ∀ n : ℕ, ∑ r ∈ range (n + 1),
      expansionCoeff w c b u (q r) * cyclotomicBasis u r n = qNat u (n + 1) * G n := by
    intro n
    set K := max (n + 1) S
    have hqS : ∀ r ∈ range (n + 1), univ.sup (q r) + 1 ≤ K := fun r hr => by
      refine Nat.succ_le_of_lt ((Finset.sup_lt_iff (lt_of_lt_of_le n.succ_pos
        (le_max_left _ _))).2 fun j _ => ?_)
      rcases eq_or_ne j i with rfl | hj
      · simp only [q, Function.update_self]
        exact (mem_range.1 hr).trans_le (le_max_left _ _)
      · simp only [q, Function.update_of_ne hj]
        exact (hS j hj).trans_le (le_max_right _ _)
    have hcoeff : ∀ r ∈ range (n + 1), expansionCoeff w c b u (q r) =
        ∑ k ∈ Fintype.piFinset fun _ : Fin w.length => range K, stepCoeff w b u k *
          (∏ j ∈ univ.erase i, eval₂ (Int.castRingHom _) u (componentCoeff w c b j k (p j))) *
          eval₂ (Int.castRingHom _) u (componentCoeff w c b i k r) := fun r hr => by
      rw [expansionCoeff, sum_subset (Fintype.piFinset_subset _ _ fun _ =>
        range_subset_range.2 (hqS r hr)) fun k _ hk =>
          stepCoeff_mul_prod_componentCoeff_eq_zero u hc hb hlink hk]
      refine sum_congr rfl fun k _ => ?_
      rw [← mul_prod_erase univ _ (mem_univ i), prod_congr rfl fun j hj => show
        eval₂ (Int.castRingHom _) u (componentCoeff w c b j k (q r j)) =
          eval₂ (Int.castRingHom _) u (componentCoeff w c b j k (p j)) by
        simp only [q, Function.update_of_ne (mem_erase.1 hj).1]]
      simp only [q, Function.update_self]
      ring
    rw [sum_congr rfl fun r hr => by rw [hcoeff r hr, sum_mul], sum_comm]
    have hterm : ∀ (k : Fin w.length → ℕ) (a : ℕ),
        componentTerm w c b u i k 0 ((n + 1 : ℕ) : ℤ) a =
          ((u ^ (2 * (a : ℤ) - n) : ℤ[T;T⁻¹]ˣ) : ℤ[T;T⁻¹]) *
            componentTerm w c b u i k 1 ((n + 1 : ℕ) : ℤ) a := fun k a => by
      simp only [componentTerm]
      rw [← mul_assoc, ← Units.val_mul, ← zpow_add]
      push_cast
      ring_nf
    calc _ = ∑ k ∈ Fintype.piFinset fun _ : Fin w.length => range K,
          ∑ a ∈ range (n + 1), stepCoeff w b u k *
            (∏ j ∈ univ.erase i, eval₂ (Int.castRingHom _) u (componentCoeff w c b j k (p j))) *
            componentTerm w c b u i k 0 ((n + 1 : ℕ) : ℤ) a := by
          refine sum_congr rfl fun k _ => ?_
          by_cases ho : afterLabels w k (closedOffset w b k) = closedOffset w b k
          · rw [← mul_sum, ← componentSum_eq_sum,
              componentSum_eq_sum_coeff hc hb hlink ho i u n, mul_sum]
            exact sum_congr rfl fun r _ => mul_assoc _ _ _
          · simp [stepCoeff, ho]
      _ = ∑ a ∈ range (n + 1), ((u ^ (2 * (a : ℤ) - n) : ℤ[T;T⁻¹]ˣ) : ℤ[T;T⁻¹]) *
            cutCoeff u w c b i p K a ((n + 1 : ℕ) : ℤ) := by
          rw [sum_comm]
          refine sum_congr rfl fun a _ => ?_
          simp only [cutCoeff, mul_sum, hterm]
          exact sum_congr rfl fun k _ => by ring
      _ = _ := by
          rw [sum_congr rfl fun a ha => by
            rw [cutCoeff_eq_zero_label hc hb hlink i hcut p
              (fun t ht => (hS t ht).trans_le (le_max_right _ _)) (mem_range.1 ha)
              (le_max_left _ _)], ← sum_mul, qNat]
          refine congrArg (· * _) ?_
          rw [← sum_range_reflect]
          refine sum_congr rfl fun a ha => ?_
          have := mem_range.1 ha
          congr 2
          omega
  have h := eq_zero_of_sum_cyclotomicBasis_eq_zero u qBrace_unit_T_ne_zero
    (c := fun r => expansionCoeff w c b u (q r) - d r) (k := p i + 1) (fun n _ => by
      simp only [sub_mul, sum_sub_distrib, hsum, hdG, sub_self]) (p i) (Nat.lt_succ_self _)
  rw [sub_eq_zero] at h
  simp only [q, Function.update_eq_self] at h
  rw [h]
  exact hd (p i)

end BraidWord

end Canon

end
