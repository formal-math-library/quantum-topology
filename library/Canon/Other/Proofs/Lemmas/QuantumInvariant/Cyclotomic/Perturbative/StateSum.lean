import Canon.Other.Proofs.FiniteType.Goussarov.BrunnianMove
import Canon.Other.Proofs.Lemmas.QuantumInvariant.Cyclotomic.BraidSum
import Canon.Other.Proofs.Lemmas.QuantumInvariant.Cyclotomic.BraidTermSplit
import Canon.Other.Proofs.Lemmas.QuantumInvariant.Cyclotomic.BraidValue
import Canon.Other.Proofs.Lemmas.QuantumInvariant.Cyclotomic.Perturbative.Operators

/-!
# The alternating state sum over inserted commutators

A commutator of two pure words, conjugated by any word, differs from one by a series of excess
one. So the alternating sum over `d` such insertions has excess `d`. A closed state is one
label for each component plus offsets, and on closing up each component costs one unit: at
`A = exp h` the coefficient of `h ^ j` of the alternating sum of the state sums agrees at the
colours with a function of degree at most `2 j + k - d`, `k` the number of components.

## Main definitions

* `Canon.Perturbative.closedSeries`, `Canon.Perturbative.commutatorWord`

## Main results

* `Canon.Perturbative.closedSeries_wordOperator_apply`
* `Canon.Perturbative.expSubst_braidValue`
* `Canon.Perturbative.exists_hasExcess_alternating_braidValue`
-/

noncomputable section

open Finset PowerSeries
open Canon.KnotPolynomial (expUnit expSubst expUnit_zpow coeff_expUnit expSubst_T)

namespace Canon.Perturbative

open BraidWord BraidGroup

attribute [local instance] labelsAction

variable {m : ℕ}

/-- A word and its inverse have inverse series. -/
theorem wordOperator_mul_invWord : ∀ w : BraidWord m,
    wordOperator w * wordOperator (invWord w) = 1
  | [] => by simp [invWord, wordOperator_nil]
  | (i, pos) :: w => by
    rw [show invWord ((i, pos) :: w) = invWord w ++ [(i, !pos)] by simp [invWord],
      wordOperator_cons, wordOperator_append, mul_assoc, ← mul_assoc (wordOperator w),
      wordOperator_mul_invWord w, one_mul, wordOperator_cons, wordOperator_nil, mul_one,
      letterOperator_mul_inverse]

/-- The word of the commutator of `u` and `v`, conjugated by `g`. -/
def commutatorWord (g u v : BraidWord m) : BraidWord m :=
  g ++ (u ++ (v ++ (invWord u ++ (invWord v ++ invWord g))))

/-- A conjugated commutator of pure words differs from one by excess one. -/
theorem isExcess_commutatorWord_sub_one (g : BraidWord m) {u v : BraidWord m}
    (hu : toPerm (ofWord u) = 1) (hv : toPerm (ofWord v) = 1) :
    IsExcess 1 (wordOperator (commutatorWord g u v) - 1) := by
  set G := wordOperator g
  set G' := wordOperator (invWord g)
  set U := wordOperator u
  set U' := wordOperator (invWord u)
  set W := wordOperator v
  set W' := wordOperator (invWord v)
  have h : wordOperator (commutatorWord g u v) - 1 = G * ((U * W - W * U) * (U' * W') * G') := by
    have h₁ : W * U * (U' * W') = 1 := by
      rw [mul_assoc W, ← mul_assoc U, wordOperator_mul_invWord, one_mul, wordOperator_mul_invWord]
    rw [sub_mul (U * W), h₁, sub_mul, one_mul, mul_sub, wordOperator_mul_invWord]
    simp only [commutatorWord, wordOperator_append, mul_assoc, G, G', U, U', W, W']
  rw [h]
  exact ((isExcess_wordOperator g).mul ((((isExcess_wordOperator u).commutator
    (isExcess_wordOperator v) (isTranslational_wordOperator hu)
    (isTranslational_wordOperator hv)).mul
      ((isExcess_wordOperator _).mul (isExcess_wordOperator _))).mul
        (isExcess_wordOperator _))).mono (by norm_num)

/-- The alternating sum over `d` insertions of excess one has excess `d`. -/
theorem isExcess_alternating : ∀ {d : ℕ} (b : Fin d → BraidWord m),
    (∀ i, IsExcess 1 (wordOperator (b i) - 1)) →
    IsExcess d (∑ s : Fin d → Bool, (∏ i, if s i then (-1 : ℤ) else 1) •
      wordOperator (List.ofFn fun i => if s i then [] else b i).flatten)
  | 0, _, _ => by simpa [wordOperator_nil] using isExcess_one
  | d + 1, b, hb => by
    have h : ∑ s : Fin (d + 1) → Bool, (∏ i, if s i then (-1 : ℤ) else 1) •
        wordOperator (List.ofFn fun i => if s i then [] else b i).flatten =
        (wordOperator (b 0) - 1) * ∑ s : Fin d → Bool, (∏ i, if s i then (-1 : ℤ) else 1) •
          wordOperator (List.ofFn fun i => if s i then [] else b i.succ).flatten := by
      rw [← (Fin.consEquiv fun _ => Bool).sum_comp, Fintype.sum_prod_type, Fintype.sum_bool,
        ← sum_add_distrib, mul_sum]
      refine sum_congr rfl fun s _ => ?_
      simp only [Fin.consEquiv_apply, Fin.prod_univ_succ, Fin.cons_zero, Fin.cons_succ,
        List.ofFn_succ, List.flatten_cons, if_true, Bool.false_eq_true, if_false,
        List.nil_append, one_mul, wordOperator_append, zsmul_eq_mul, Int.cast_neg, neg_mul,
        sub_mul]
      rw [← mul_assoc (wordOperator (b 0)), ← (Int.cast_commute _ (wordOperator (b 0))).eq,
        mul_assoc]
      exact (congrArg (· + _) (neg_mul _ _)).trans (neg_add_eq_sub _ _)
    rw [h]
    exact ((hb 0).mul (isExcess_alternating _ fun i => hb i.succ)).mono (by push_cast; omega)

/-- The pivots of all positions. -/
def pivotSeries (v : Labels m) : ℚ⟦X⟧ :=
  ∏ p, rescale ((-2 * (v.1 p - 1 - 2 * v.2 p) : ℤ) : ℚ) (exp ℚ)

theorem hasExcess_pivotSeries : HasExcess 0 (pivotSeries (m := m)) := by
  have h := HasExcess.finsetProd (univ : Finset (Fin m)) (d := fun _ => 0)
    (F := fun p (v : Labels m) => rescale ((-2 * (v.1 p - 1 - 2 * v.2 p) : ℤ) : ℚ) (exp ℚ))
    fun p _ => hasExcess_rescale_exp <| by
      convert ((((degreeLT_two_dimension p).sub ((degreeLT_one_const 1).mono one_le_two)).sub
        ((degreeLT_two_label p).const_mul 2)).const_mul (-2)).mono (show 2 ≤ 3 by norm_num) using 1
      funext v
      simp
  simp only [sum_const_zero, Finset.prod_fn] at h
  exact h

variable {k : ℕ} (c : Fin m → Fin k) (rep : Fin k → Fin m)

open Classical in
/-- The functions of a coefficient at the fixed labellings of their changes, these being constant
on the components up to offsets that vanish at the representatives. -/
def closedPart :
    SkewMonoidAlgebra (Labels m → ℚ) (Labels m ≃ᵃ[ℤ] Labels m) →+ (Labels k → ℚ) :=
  (Finsupp.liftAddHom fun g : Labels m ≃ᵃ[ℤ] Labels m =>
    { toFun := fun (f : Labels m → ℚ) (v : Labels k) =>
        if h : ∃ y : Fin m → ℤ, y ∘ rep = 0 ∧ g (0, y) = (0, y) then
          f (v.1 ∘ c, v.2 ∘ c + h.choose) else 0
      map_zero' := by funext v; simp
      map_add' := fun f f' => by funext v; simp only [Pi.add_apply]; split_ifs <;> simp }).comp
    SkewMonoidAlgebra.coeffAddEquiv.toAddMonoidHom

open Classical in
theorem closedPart_single (g : Labels m ≃ᵃ[ℤ] Labels m) (f : Labels m → ℚ) (v : Labels k) :
    closedPart c rep (SkewMonoidAlgebra.single g f) v =
      if h : ∃ y : Fin m → ℤ, y ∘ rep = 0 ∧ g (0, y) = (0, y) then
        f (v.1 ∘ c, v.2 ∘ c + h.choose) else 0 := by
  simp only [closedPart, AddMonoidHom.coe_comp, Function.comp_apply]
  rw [show SkewMonoidAlgebra.coeffAddEquiv.toAddMonoidHom (SkewMonoidAlgebra.single g f) =
    Finsupp.single g f from SkewMonoidAlgebra.coeff_single g f, Finsupp.liftAddHom_apply_single]
  rfl

/-- The functions of a series at the closed labellings, by the dimensions and the labels at the
representatives of the components. -/
def closedSeries (T : OperatorSeries m) (v : Labels k) : ℚ⟦X⟧ :=
  .mk fun j => closedPart c rep (coeff j T) v

theorem IsExcess.hasExcess_closedSeries {d : ℤ} {T : OperatorSeries m} (hT : IsExcess d T) :
    HasExcess d (closedSeries c rep T) := fun j => by
  classical
  simp only [closedSeries, coeff_mk]
  rw [← SkewMonoidAlgebra.sum_single (coeff j T), SkewMonoidAlgebra.sum_def', map_sum]
  refine DegreeLT.finsetSum _ fun g _ => ?_
  by_cases h : ∃ y : Fin m → ℤ, y ∘ rep = 0 ∧ g (0, y) = (0, y)
  · refine Eq.mpr (congrArg (DegreeLT _) (funext fun v =>
      (closedPart_single c rep g _ v).trans (dif_pos h))) ?_
    exact (hT j g).comp (L := fun v => (v.1 ∘ c, v.2 ∘ c)) fun v s => Prod.ext rfl <| by
      funext p
      simp only [Prod.snd_add, Pi.add_apply, Function.comp_apply]
      ring
  · refine Eq.mpr (congrArg (DegreeLT _) (funext fun v =>
      (closedPart_single c rep g _ v).trans (dif_neg h))) ?_
    exact degreeLT_zero _

/-- The series that multiplies every function by the pivots of all positions. -/
def pivotOperator : OperatorSeries m :=
  .mk fun j => SkewMonoidAlgebra.single 1 fun v => coeff j (pivotSeries v)

theorem isExcess_pivotOperator : IsExcess 0 (pivotOperator (m := m)) := fun j g => by
  classical
  rw [pivotOperator, coeff_mk, SkewMonoidAlgebra.coeff_single_apply]
  split_ifs
  exacts [hasExcess_pivotSeries j, degreeLT_zero _]

/-- The term of a state with a label outside the box at one position of a component, and inside
at another, vanishes. -/
theorem stateTerm_eq_zero_of_not_mem {R : Type*} [CommRing R] (A : Rˣ) {w : BraidWord m}
    (hc : c ∘ toPerm (ofWord w) = c) {n : Fin k → ℕ} {x : Fin m → ℤ} {t : Fin w.length → ℕ}
    (hclosed : afterLabels w t x = x) {p q : Fin m}
    (hpq : (toPerm (ofWord w)).SameCycle p q) (hp : 0 ≤ x p ∧ x p < n (c p))
    (hq : ¬(0 ≤ x q ∧ x q < n (c p))) :
    stateTerm A w t (fun r => (n (c r) : ℤ)) x = 0 := by
  have h := stateTerm_eq (C := Fin k) A (fun i => (n i : ℤ)) 0 w t c x
  simp only [Pi.zero_comp, zero_add] at h
  rw [show (fun r => (n (c r) : ℤ)) = (fun i : Fin k => (n i : ℤ)) ∘ c from rfl, h,
    prod_eq_zero (mem_univ (c p)) ?_, mul_zero]
  by_contra hne
  have h₁ := le_iff_of_sameCycle (θ := 0) (.inl rfl) hne hclosed hc hpq rfl
  have h₂ := le_iff_of_sameCycle (θ := (n (c p) : ℤ)) (.inr rfl) hne hclosed hc hpq rfl
  exact hq ⟨h₁.1 hp.1, not_le.1 fun h => not_le.2 hp.2 (h₂.2 h)⟩

/-- The term of a closed state in the boxes with a step at least every dimension vanishes. -/
theorem stateTerm_eq_zero_of_le {R : Type*} [CommRing R] (A : Rˣ) {w : BraidWord m}
    (hc : c ∘ toPerm (ofWord w) = c) {n : Fin k → ℕ} {x : Fin m → ℤ}
    (hx : x ∈ colourBox c n) {t : Fin w.length → ℕ} (hclosed : afterLabels w t x = x)
    {i : Fin w.length} (hi : univ.sup n ≤ t i) :
    stateTerm A w t (fun r => (n (c r) : ℤ)) x = 0 := by
  have hx' : ∀ q, 0 ≤ x q ∧ x q < n (c q) := fun q => by
    simpa [colourBox] using Fintype.mem_piFinset.1 hx q
  have h := stateTerm_eq (C := Fin k) A (fun i => (n i : ℤ)) 0 w t c x
  simp only [Pi.zero_comp, zero_add] at h
  set j := c (toPerm (ofWord (w.take i)) (upperPos (w.get i)))
  rw [show (fun r => (n (c r) : ℤ)) = (fun i : Fin k => (n i : ℤ)) ∘ c from rfl, h,
    prod_eq_zero (mem_univ j) ?_, mul_zero]
  by_contra hne
  have := lt_of_fallProd_ne_zero hne (fun q _ => (hx' q).1) (fun q hq => by
    rw [hclosed, show j = c q from ((congrFun hc q).symm.trans hq).symm]
    exact (hx' q).2) i rfl
  have := le_sup (f := n) (mem_univ j)
  omega

variable {c rep}

/-- Closed up, a word gives at the labels of the representatives the sum over the closed states
with these labels. -/
theorem closedSeries_wordOperator_apply {w : BraidWord m} (hc : c ∘ toPerm (ofWord w) = c)
    (hrep : ∀ i, c (rep i) = i) (hcycle : ∀ p, (toPerm (ofWord w)).SameCycle (rep (c p)) p)
    (n : Fin k → ℕ) {a : Fin k → ℤ} (ha : a ∈ colourBox id n) :
    closedSeries c rep (pivotOperator * wordOperator w) (fun i => (n i : ℤ), a) =
      ∑ x ∈ colourBox c n with x ∘ rep = a,
        pivotSeries (fun p => (n (c p) : ℤ), x) * closedSum (expUnit 1) w c n x := by
  classical
  set π := toPerm (ofWord w)
  set box := (colourBox c n).filter fun x => x ∘ rep = a
  ext j
  set B := max (j + 1) (univ.sup n)
  have hlhs : closedPart c rep (coeff j (pivotOperator * wordOperator w))
      (fun i => (n i : ℤ), a) = ∑ t : Fin w.length → Fin B,
        if h : ∃ y : Fin m → ℤ, y ∘ rep = 0 ∧ afterLabels w (fun i => (t i : ℕ)) y = y then
          coeff j (pivotSeries (fun p => (n (c p) : ℤ), a ∘ c + h.choose) *
            stateTerm (expUnit 1) w (fun i => (t i : ℕ)) (fun p => (n (c p) : ℤ))
              (a ∘ c + h.choose)) else 0 := by
    have hcoeff : coeff j (pivotOperator * wordOperator w) = ∑ t : Fin w.length → Fin B,
        SkewMonoidAlgebra.single (stepsMap w fun i => (t i : ℕ))⁻¹ fun v => coeff j
          (pivotSeries v * stateTerm (expUnit 1) w (fun i => (t i : ℕ)) v.1 v.2) := by
      rw [coeff_mul, sum_congr rfl fun p hp => by
        rw [pivotOperator, coeff_mk, coeff_wordOperator w
          (show p.2 < B by have := mem_antidiagonal.1 hp; omega), mul_sum]]
      rw [sum_comm]
      refine sum_congr rfl fun t _ => ?_
      simp only [SkewMonoidAlgebra.single_mul_single, one_mul, one_smul]
      simp only [← SkewMonoidAlgebra.singleAddHom_apply, ← map_sum]
      congr 1
      funext v
      simp [coeff_mul]
    rw [hcoeff, map_sum, Finset.sum_apply]
    refine sum_congr rfl fun t _ => ?_
    rw [closedPart_single]
    have hfix : ∀ y : Fin m → ℤ, (stepsMap w fun i => (t i : ℕ))⁻¹ ((0 : Fin m → ℤ), y) = (0, y) ↔
        afterLabels w (fun i => (t i : ℕ)) y = y := fun y => by
      rw [AffineEquiv.inv_def, AffineEquiv.symm_apply_eq, stepsMap_apply]
      simp [eq_comm]
    simp only [hfix]
    rfl
  have hrhs : coeff j (∑ x ∈ box,
      pivotSeries (fun p => (n (c p) : ℤ), x) * closedSum (expUnit 1) w c n x) =
      ∑ t : Fin w.length → Fin B, ∑ x ∈ box,
        if afterLabels w (fun i => (t i : ℕ)) x = x then
          coeff j (pivotSeries (fun p => (n (c p) : ℤ), x) *
            stateTerm (expUnit 1) w (fun i => (t i : ℕ)) (fun p => (n (c p) : ℤ)) x) else 0 := by
    rw [sum_comm, map_sum]
    refine sum_congr rfl fun x hx => ?_
    rw [closedSum, mul_sum, map_sum]
    refine Eq.trans (sum_subset (Fintype.piFinset_subset _ _ fun _ =>
      range_mono (le_max_right (j + 1) (univ.sup n))) fun t _ ht => ?_) ?_
    · split_ifs with hclosed
      · obtain ⟨i, hi⟩ : ∃ i, univ.sup n ≤ t i := by
          by_contra! h
          exact ht (Fintype.mem_piFinset.2 fun i => mem_range.2 (h i))
        rw [stateTerm_eq_zero_of_le c _ hc (mem_filter.1 hx).1 hclosed hi, mul_zero, map_zero]
      · rw [mul_zero, map_zero]
    refine Finset.sum_bij' (fun t ht i => ⟨t i, mem_range.1 (Fintype.mem_piFinset.1 ht i)⟩)
      (fun t _ i => (t i : ℕ)) (fun t _ => mem_univ _)
      (fun t _ => Fintype.mem_piFinset.2 fun i => mem_range.2 (t i).isLt) (fun t _ => rfl)
      (fun t _ => rfl) fun t _ => ?_
    rw [mul_ite, mul_zero, apply_ite (coeff j), map_zero]
  rw [closedSeries, coeff_mk, hlhs, hrhs]
  refine sum_congr rfl fun t _ => ?_
  set T := fun i => (t i : ℕ)
  -- a closed state is fixed by its labels at the representatives
  have hadd : ∀ y : Fin m → ℤ, afterLabels w T y = y →
      afterLabels w T (a ∘ c + y) = a ∘ c + y := fun y hy => by
    rw [add_comm, afterLabels_add, hy, Function.comp_assoc, hc]
  have huniq : ∀ x y : Fin m → ℤ, afterLabels w T x = x → afterLabels w T y = y →
      x ∘ rep = y ∘ rep → x = y := fun x y hx hy h => by
    have hd : (x - y) ∘ π = x - y := by
      have := afterLabels_add w T y (x - y)
      rw [add_sub_cancel, hx, hy] at this
      funext p
      have hp := congrFun this p
      simp only [Pi.add_apply, Pi.sub_apply, Function.comp_apply] at hp ⊢
      linarith
    funext p
    obtain ⟨i, hi⟩ := (hcycle p).exists_nat_pow_eq
    have hpow : ∀ i : ℕ, (x - y) ∘ ⇑(π ^ i) = x - y := fun i => by
      induction i with
      | zero => rfl
      | succ i ih =>
        rw [pow_succ, Equiv.Perm.coe_mul, ← Function.comp_assoc, ih, hd]
    have := congrFun (hpow i) (rep (c p))
    simp only [Function.comp_apply, Pi.sub_apply, hi, π] at this
    have h' := congrFun h (c p)
    simp only [Function.comp_apply] at h'
    omega
  by_cases h : ∃ y : Fin m → ℤ, y ∘ rep = 0 ∧ afterLabels w T y = y
  · rw [dif_pos h]
    obtain ⟨hy₀, hy⟩ := h.choose_spec
    set x₀ := a ∘ c + h.choose with hx₀
    have hxrep : x₀ ∘ rep = a := funext fun i => by
      have := congrFun hy₀ i
      simp only [Function.comp_apply, Pi.zero_apply] at this
      simp [hx₀, hrep, this]
    rw [sum_eq_single x₀ (fun x hx hne => ?_) fun hmem => ?_, if_pos (hadd _ hy)]
    · refine if_neg fun hx' => hne (huniq _ _ hx' (hadd _ hy) ?_)
      rw [(mem_filter.1 hx).2, hxrep]
    · rw [if_pos (hadd _ hy)]
      obtain ⟨q, hq⟩ : ∃ q, ¬(0 ≤ x₀ q ∧ x₀ q < n (c q)) := by
        by_contra! hall
        exact hmem (mem_filter.2 ⟨Fintype.mem_piFinset.2 fun q => mem_Ico.2 (hall q), hxrep⟩)
      rw [stateTerm_eq_zero_of_not_mem c _ hc (hadd _ hy) (hcycle q) ?_ ?_, mul_zero, map_zero]
      · rw [hrep, show (a ∘ c + h.choose) (rep (c q)) = a (c q) from congrFun hxrep (c q)]
        simpa [colourBox] using Fintype.mem_piFinset.1 ha (c q)
      · rwa [hrep]
  · rw [dif_neg h]
    refine (sum_eq_zero fun x hx => if_neg fun hx' => h ⟨x - a ∘ c, ?_, ?_⟩).symm
    · rw [show (x - a ∘ c) ∘ rep = x ∘ rep - a from funext fun i => by simp [hrep],
        (mem_filter.1 hx).2, sub_self]
    · have := afterLabels_add w T (x - a ∘ c) (a ∘ c)
      rw [sub_add_cancel, hx', Function.comp_assoc, hc] at this
      exact eq_sub_of_add_eq this.symm

/-- The iterated sum over the intervals from zero in all coordinates. -/
def boxSum : {k : ℕ} → ((Fin k → ℤ) → ℚ) → (Fin k → ℤ) → ℚ
  | 0, g, _ => g 0
  | _ + 1, g, N => intervalSum (fun i => boxSum (fun x => g (Fin.cons i x)) (Fin.tail N)) (N 0)

theorem boxSum_zero : ∀ {k : ℕ} (N : Fin k → ℤ), boxSum (fun _ => (0 : ℚ)) N = 0
  | 0, _ => rfl
  | _ + 1, N => by
    simp only [boxSum, boxSum_zero]
    cases N 0 <;> simp [intervalSum]

theorem boxSum_natCast : ∀ {k : ℕ} (g : (Fin k → ℤ) → ℚ) (n : Fin k → ℕ),
    boxSum g (fun i => (n i : ℤ)) = ∑ x ∈ Fintype.piFinset fun i => Ico (0 : ℤ) (n i), g x
  | 0, g, n => by
    rw [boxSum, Fintype.piFinset_of_isEmpty, Fintype.sum_unique]
    exact congrArg g (Subsingleton.elim _ _)
  | k + 1, g, n => by
    rw [boxSum, show Fin.tail (fun i => (n i : ℤ)) = fun i : Fin k => (n i.succ : ℤ) from rfl]
    simp only [boxSum_natCast, intervalSum]
    rw [← sum_product']
    refine Finset.sum_bij' (fun p _ => Fin.cons ((p.1 : ℕ) : ℤ) p.2)
      (fun x _ => ((x 0).toNat, Fin.tail x)) ?_ ?_ ?_ ?_ fun _ _ => rfl
    · intro p hp
      simp only [mem_product, mem_range, Fintype.mem_piFinset, mem_Ico] at hp ⊢
      refine Fin.cases (by simpa using hp.1) fun i => by simpa using hp.2 i
    · intro x hx
      simp only [mem_product, mem_range, Fintype.mem_piFinset, mem_Ico] at hx ⊢
      exact ⟨by have := hx 0; omega, fun i => hx i.succ⟩
    · intro p _
      simp
    · intro x hx
      simp only [Fintype.mem_piFinset, mem_Ico] at hx
      rw [Int.toNat_of_nonneg (hx 0).1, Fin.cons_self_tail]

theorem DegreeLT.boxSum : ∀ {k : ℕ} {V : Type} [AddCommGroup V] {n : ℕ}
    {f : V × (Fin k → ℤ) → ℚ}, DegreeLT n f →
    DegreeLT (n + k) fun p : V × (Fin k → ℤ) =>
      Perturbative.boxSum (fun x => f (p.1, x)) p.2
  | 0, V, _, n, f, hf => by
    exact hf.comp (φ := fun p : V × (Fin 0 → ℤ) => (p.1, 0)) (L := fun p => (p.1, 0)) fun _ _ =>
      Prod.ext rfl (by simp)
  | k + 1, V, _, n, f, hf => by
    have hcons : DegreeLT n fun p : (V × ℤ) × (Fin k → ℤ) => f (p.1.1, Fin.cons p.1.2 p.2) :=
      hf.comp (φ := fun p : (V × ℤ) × (Fin k → ℤ) =>
          ((p.1.1, Fin.cons p.1.2 p.2) : V × (Fin (k + 1) → ℤ)))
        (L := fun p => ((p.1.1, Fin.cons p.1.2 p.2) : V × (Fin (k + 1) → ℤ))) fun w s =>
          Prod.ext rfl (funext fun i => by induction i using Fin.cases <;> simp)
    have h₁ := ((DegreeLT.boxSum hcons).comp
      (φ := fun p : (V × (Fin k → ℤ)) × ℤ => ((p.1.1, p.2), p.1.2))
      (L := fun p => ((p.1.1, p.2), p.1.2)) fun _ _ => rfl).sum_interval
    exact h₁.comp (φ := fun p : V × (Fin (k + 1) → ℤ) => ((p.1, Fin.tail p.2), p.2 0))
      (L := fun p => ((p.1, Fin.tail p.2), p.2 0)) fun _ _ => rfl

/-- Summing the labels over the boxes of the dimensions costs one unit of excess per strand. -/
theorem HasExcess.sum_labels {d : ℤ} {F : Labels m → ℚ⟦X⟧} (hF : HasExcess d F) :
    HasExcess (d - m) fun N : Fin m → ℤ =>
      .mk fun j => boxSum (fun x => coeff j (F (N, x))) N := fun j => by
  simp only [coeff_mk]
  have h := hF j
  by_cases h0 : 2 * (j : ℤ) + 1 - d ≤ 0
  · rw [Int.toNat_of_nonpos h0] at h
    rw [show (fun N : Fin m → ℤ => boxSum (fun x => coeff j (F (N, x))) N) = 0 from
      funext fun N => by simp [congrFun (h : _ = (0 : Labels m → ℚ)) (N, _), boxSum_zero]]
    exact degreeLT_zero _
  · exact ((DegreeLT.boxSum h).comp (φ := fun N : Fin m → ℤ => (N, N))
      (L := fun N => (N, N)) fun _ _ => rfl).mono (by omega)

/-- The closed state sum at `A = exp h` is the sum over the boxes of the labels at the
representatives. -/
theorem expSubst_braidValue {w : BraidWord m} (hc : c ∘ toPerm (ofWord w) = c)
    (hrep : ∀ i, c (rep i) = i) (hcycle : ∀ p, (toPerm (ofWord w)).SameCycle (rep (c p)) p)
    (n : Fin k → ℕ) :
    expSubst 1 (braidValue (LaurentPolynomial.isUnit_T (R := ℤ) 1).unit w c n) =
      ∑ a ∈ colourBox id n,
        closedSeries c rep (pivotOperator * wordOperator w) (fun i => (n i : ℤ), a) := by
  classical
  rw [map_braidValue, show Units.map (expSubst 1 : _ →* ℚ⟦X⟧)
      (LaurentPolynomial.isUnit_T (R := ℤ) 1).unit = expUnit 1 from Units.ext (by
        simp [expSubst_T]), braidValue,
    sum_congr rfl fun a ha => closedSeries_wordOperator_apply hc hrep hcycle n ha,
    sum_fiberwise_of_maps_to (t := colourBox id n) fun x hx => Fintype.mem_piFinset.2 fun i => by
      simpa [colourBox, hrep] using Fintype.mem_piFinset.1 hx (rep i)]
  refine sum_congr rfl fun x hx => ?_
  congr 1
  rw [pivotSeries]
  refine prod_congr rfl fun p _ => ?_
  rw [pivot, expUnit_one_pow_two, expUnit_zpow]
  simp [expUnit]
  ring_nf

theorem toPerm_ofWord_invWord : ∀ w : BraidWord m,
    toPerm (ofWord (invWord w)) = (toPerm (ofWord w))⁻¹
  | [] => by simp [invWord]
  | (i, pos) :: w => by
    rw [show invWord ((i, pos) :: w) = invWord w ++ [(i, !pos)] by simp [invWord]]
    cases pos <;> simp [toPerm_ofWord_invWord w]

theorem toPerm_ofWord_commutatorWord (g : BraidWord m) {u v : BraidWord m}
    (hu : toPerm (ofWord u) = 1) (hv : toPerm (ofWord v) = 1) :
    toPerm (ofWord (commutatorWord g u v)) = 1 := by
  simp [commutatorWord, hu, hv, toPerm_ofWord_invWord]

/-- A word with commutators of pure words inserted has the permutation of the word. -/
theorem toPerm_ofWord_append_insertions {d : ℕ} (β : BraidWord m) (g u v : Fin d → BraidWord m)
    (hu : ∀ i, toPerm (ofWord (u i)) = 1) (hv : ∀ i, toPerm (ofWord (v i)) = 1)
    (s : Fin d → Bool) :
    toPerm (ofWord (β ++ (List.ofFn fun i =>
      if s i then [] else commutatorWord (g i) (u i) (v i)).flatten)) = toPerm (ofWord β) := by
  rw [ofWord_append, map_mul]
  suffices ∀ L : List (BraidWord m), (∀ w ∈ L, toPerm (ofWord w) = 1) →
      toPerm (ofWord L.flatten) = 1 by
    rw [this _ fun w hw => ?_, mul_one]
    obtain ⟨i, rfl⟩ := List.mem_ofFn.1 hw
    split_ifs
    exacts [by simp, toPerm_ofWord_commutatorWord _ (hu i) (hv i)]
  intro L hL
  induction L with
  | nil => simp
  | cons w L ih =>
    rw [List.flatten_cons, ofWord_append, map_mul, hL w (by simp),
      ih fun x hx => hL x (by simp [hx]), one_mul]

/-- The alternating sum of the state sums over `d` inserted commutators of pure words has, at
`A = exp h`, coefficients that agree at the colours with functions of degree `2 j + k - d`, the
word having `k` components. -/
theorem exists_hasExcess_alternating_braidValue {d : ℕ} (β : BraidWord m)
    (g u v : Fin d → BraidWord m) (hu : ∀ i, toPerm (ofWord (u i)) = 1)
    (hv : ∀ i, toPerm (ofWord (v i)) = 1) (hc : c ∘ toPerm (ofWord β) = c)
    (hrep : ∀ i, c (rep i) = i)
    (hcycle : ∀ p, (toPerm (ofWord β)).SameCycle (rep (c p)) p) :
    ∃ F : (Fin k → ℤ) → ℚ⟦X⟧, HasExcess ((d : ℤ) - k) F ∧ ∀ n : Fin k → ℕ,
      F (fun i => (n i : ℤ)) = ∑ s : Fin d → Bool, (∏ i, if s i then (-1 : ℤ) else 1) •
        expSubst 1 (braidValue (LaurentPolynomial.isUnit_T (R := ℤ) 1).unit
          (β ++ (List.ofFn fun i => if s i then [] else commutatorWord (g i) (u i) (v i)).flatten)
          c n) := by
  set b := fun i => commutatorWord (g i) (u i) (v i)
  set T := pivotOperator * (wordOperator β * ∑ s : Fin d → Bool,
    (∏ i, if s i then (-1 : ℤ) else 1) •
      wordOperator (List.ofFn fun i => if s i then [] else b i).flatten)
  have hT : IsExcess d T := (isExcess_pivotOperator.mul ((isExcess_wordOperator β).mul
    (isExcess_alternating b fun i => isExcess_commutatorWord_sub_one _ (hu i) (hv i)))).mono
      (by simp)
  refine ⟨_, (hT.hasExcess_closedSeries c rep).sum_labels, fun n => PowerSeries.ext fun j => ?_⟩
  have hperm := toPerm_ofWord_append_insertions β g u v hu hv
  rw [sum_congr rfl fun s _ => by
    rw [expSubst_braidValue (rep := rep) (by rw [hperm s]; exact hc) hrep
      (fun p => by rw [hperm s]; exact hcycle p), smul_sum], sum_comm]
  simp only [coeff_mk, boxSum_natCast, map_sum, map_zsmul, closedSeries]
  refine sum_congr rfl fun a _ => ?_
  simp only [T, b, wordOperator_append, mul_sum, map_sum, Finset.sum_apply]
  let φ : OperatorSeries m →+ ℚ :=
    (Pi.evalAddMonoidHom _ ((fun i => (n i : ℤ)), a)).comp ((closedPart c rep).comp
      ((coeff (R := SkewMonoidAlgebra (Labels m → ℚ) (Labels m ≃ᵃ[ℤ] Labels m)) j).toAddMonoidHom))
  exact sum_congr rfl fun s _ => map_zsmul (φ.comp ((AddMonoidHom.mulLeft pivotOperator).comp
    (AddMonoidHom.mulLeft (wordOperator β)))) _ _

end Canon.Perturbative

end
