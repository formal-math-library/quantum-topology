import Canon.Other.Proofs.Lemmas.KnotPolynomial.MelvinMorton.Entry
import Canon.Other.Proofs.Lemmas.QuantumInvariant.Cyclotomic.BraidSum
import Canon.Other.Proofs.Lemmas.QuantumInvariant.Cyclotomic.BraidTermSplit
import Canon.Other.Proofs.Lemmas.QuantumInvariant.Cyclotomic.Path

/-!
# The cyclotomic expansion of the state sum of a closed braid

When all linking numbers and self-writhes of a closed braid vanish, the closed states with given
steps are a family with one free label for each component, and their terms are a unit times one
factor for each component. Summed over the label, a factor is the function of one component of
`Cyclotomic.Path`. So the state sum is an integral combination of products of the `s_p`.

## Main definitions

* `Canon.BraidWord.closedOffset`: the offsets of the closed states with given steps.
* `Canon.BraidWord.componentTerm`: the factor of one component, at an integral dimension.
* `Canon.BraidWord.expansionCoeff`: the coefficients of the state sum.

## Main results

* `Canon.BraidWord.braidValue_eq_sum_expansionCoeff`
-/

noncomputable section

open Finset LaurentPolynomial

namespace Canon.BraidWord

open BraidGroup Equiv

variable {m : ℕ} {C : Type*}

lemma eq_of_sameCycle_of_comp_eq {M : Type*} {ρ : Perm (Fin m)} {y : Fin m → M} (hy : y ∘ ρ = y)
    {p q : Fin m} (h : ρ.SameCycle p q) : y p = y q := by
  obtain ⟨i, rfl⟩ := h.exists_nat_pow_eq
  induction i with
  | zero => simp
  | succ i ih => rw [pow_succ', Perm.mul_apply, ← Function.comp_apply (f := y), hy, ih ⟨i, rfl⟩]

lemma comp_eq_of_sameCycle {w : BraidWord m} {c : Fin m → C}
    (hc : ∀ p q, c p = c q ↔ (toPerm (ofWord w)).SameCycle p q) : c ∘ toPerm (ofWord w) = c :=
  funext fun p => ((hc _ _).2 ⟨1, by simp⟩).symm

/-- The component of the upper strand of each crossing. -/
def stepComponent (w : BraidWord m) (c : Fin m → C) (i : Fin w.length) : C :=
  c (toPerm (ofWord (w.take i)) (upperPos (w.get i)))

open Classical in
/-- The offsets of the closed states with the steps `k`, zero at the base positions. -/
def closedOffset (w : BraidWord m) (b : C → Fin m) (k : Fin w.length → ℕ) : Fin m → ℤ :=
  if h : ∃ o, afterLabels w k o = o ∧ ∀ j, o (b j) = 0 then h.choose else 0

section ClosedStates

variable {w : BraidWord m} {c : Fin m → C} {b : C → Fin m}

lemma closedOffset_spec (hc : ∀ p q, c p = c q ↔ (toPerm (ofWord w)).SameCycle p q)
    (hb : ∀ j, c (b j) = j) {k : Fin w.length → ℕ} {x : Fin m → ℤ} (hx : afterLabels w k x = x) :
    afterLabels w k (closedOffset w b k) = closedOffset w b k ∧
      (∀ j, closedOffset w b k (b j) = 0) ∧ (fun j => x (b j)) ∘ c + closedOffset w b k = x := by
  set ρ := toPerm (ofWord w)
  have hex : ∃ o, afterLabels w k o = o ∧ ∀ j, o (b j) = 0 := by
    refine ⟨x + (fun j => -x (b j)) ∘ c, ?_, fun j => by simp [hb]⟩
    rw [afterLabels_add, hx, Function.comp_assoc, comp_eq_of_sameCycle hc]
  obtain ⟨h₁, h₂⟩ := hex.choose_spec
  rw [closedOffset, dif_pos hex]
  refine ⟨h₁, h₂, funext fun p => ?_⟩
  set y : Fin m → ℤ := x - hex.choose with hy
  have hyρ : y ∘ ρ = y := by
    have h := afterLabels_add w k hex.choose y
    rw [h₁, hy, add_sub_cancel, hx] at h
    exact (eq_sub_of_add_eq' h.symm).trans hy.symm
  have h := eq_of_sameCycle_of_comp_eq hyρ ((hc p (b (c p))).1 (hb _).symm)
  simp only [hy, Pi.sub_apply, h₂, sub_zero] at h
  simp only [Pi.add_apply, Function.comp_apply]
  linarith

end ClosedStates

variable [DecidableEq C]

/-- The falls of one component: the offset of the upper label and the step. -/
def falls (j : C) : (w : BraidWord m) → (Fin w.length → ℕ) → (Fin m → C) → (Fin m → ℤ) →
    Multiset (ℤ × ℕ)
  | [], _, _, _ => 0
  | l :: w, k, c, o =>
    (if c (upperPos l) = j then {(o (upperPos l), k 0)} else 0) +
      falls j w (fun i => k i.succ) (c ∘ letterSwap l) (stepLabels l (k 0) o)

lemma fallProd_eq {R : Type*} [CommRing R] (v : Rˣ) (j : C) (N : ℤ) (a : C → ℤ) :
    ∀ (w : BraidWord m) (k : Fin w.length → ℕ) (c : Fin m → C) (o : Fin m → ℤ),
      fallProd v j N w k c (a ∘ c + o) =
        ((falls j w k c o).map fun x => qChoose v (a j + x.1) x.2).prod *
          ((falls j w k c o).map fun x => qBraceProd v (N - 1 - a j - x.1 + x.2) x.2).prod
  | [], _, _, _ => by simp [fallProd, falls]
  | l :: w, k, c, o => by
    rw [fallProd, stepLabels_add_comp, fallProd_eq v j N a w]
    simp only [falls, Multiset.map_add, Multiset.prod_add]
    split_ifs with h
    · simp only [Multiset.map_singleton, Multiset.prod_singleton, fallFactor, Pi.add_apply,
        Function.comp_apply, h]
      rw [show N - 1 - (a j + o (upperPos l)) + (k 0 : ℤ) = N - 1 - a j - o (upperPos l) + k 0 by
        ring]
      ring
    · simp

lemma card_bind_stepLevels_falls (j : C) : ∀ (w : BraidWord m) (k : Fin w.length → ℕ)
    (c : Fin m → C) (o : Fin m → ℤ),
    ((falls j w k c o).bind stepLevels).card = fallTotal j w k c
  | [], _, _, _ => by simp [falls, fallTotal]
  | l :: w, k, c, o => by
    simp only [falls, fallTotal, Multiset.add_bind, Multiset.card_add,
      card_bind_stepLevels_falls j w]
    split_ifs with h <;> simp [stepLevels]

variable (w : BraidWord m) (c : Fin m → C) (b : C → Fin m)

/-- The exponent of the factor of one component, its strands weighted by the pivots. -/
def componentExp (j : C) (k : Fin w.length → ℕ) : ℤ :=
  -(linExp j w k c (closedOffset w b k) + ((univ.filter fun p => c p = j).card : ℕ))

/-- The factor of one component of dimension `N` with the base label `a`, with `e` extra powers of
the pivot at the base. -/
def componentTerm {R : Type*} [CommRing R] (v : Rˣ) (j : C) (k : Fin w.length → ℕ) (e : ℤ)
    (N a : ℤ) : R :=
  ((v ^ ((N - 1 - 2 * a) * (componentExp w c b j k + e)) : Rˣ) : R) *
    fallProd v j N w k c (fun p => a + closedOffset w b k p)

lemma componentTerm_eq {R : Type*} [CommRing R] (v : Rˣ) (j : C) (k : Fin w.length → ℕ) (e : ℤ)
    (N a : ℤ) : componentTerm w c b v j k e N a =
      ((v ^ ((N - 1 - 2 * a) * (componentExp w c b j k + e)) : Rˣ) : R) *
        (((falls j w k c (closedOffset w b k)).map fun x => qChoose v (a + x.1) x.2).prod *
        ((falls j w k c (closedOffset w b k)).map fun x =>
          qBraceProd v (N - 1 - a - x.1 + x.2) x.2).prod) :=
  congrArg _ (fallProd_eq v j N (fun _ => a) w k c (closedOffset w b k))

/-- Shifting the base label by the dimension negates the dimension. -/
lemma componentTerm_neg {R : Type*} [CommRing R] (v : Rˣ) (j : C) (k : Fin w.length → ℕ) (e : ℤ)
    (N a : ℤ) : componentTerm w c b v j k e (-N) a = componentTerm w c b v j k e N (a + N) := by
  have h := fallProd_eq v j N (fun i => if i = j then a + N else a) w k c (closedOffset w b k)
  simp only [if_true] at h
  rw [componentTerm, fallProd_neg, componentTerm_eq w c b v j k e N (a + N), ← h]
  refine congrArg₂ _ (by rw [show -N - 1 - 2 * a = N - 1 - 2 * (a + N) by ring])
    (congrArg (fallProd v j N w k c) (funext fun q => ?_))
  simp only [Pi.add_apply, Function.comp_apply]
  split_ifs <;> ring

/-- The factor of one component summed over its base labels, at the highest weight `n`. -/
def componentSum {R : Type*} [CommRing R] (v : Rˣ) (j : C) (k : Fin w.length → ℕ) (n : ℕ) : R :=
  walkSum v (componentExp w c b j k) (falls j w k c (closedOffset w b k))
    (falls j w k c (closedOffset w b k)) n

lemma componentSum_eq_sum {R : Type*} [CommRing R] (v : Rˣ) (j : C) (k : Fin w.length → ℕ)
    (n : ℕ) : componentSum w c b v j k n =
      ∑ a ∈ range (n + 1), componentTerm w c b v j k 0 ((n + 1 : ℕ) : ℤ) (a : ℤ) := by
  rw [componentSum, walkSum, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  refine sum_congr rfl fun a ha => ?_
  have := mem_range.1 ha
  simp only [walkWeight, componentTerm_eq, add_zero]
  rw [show ((n + 1 : ℕ) : ℤ) - 1 - 2 * (a : ℤ) = ((n - a : ℕ) : ℤ) - a by omega,
    show ((n + 1 : ℕ) : ℤ) - 1 - (a : ℤ) = ((n - a : ℕ) : ℤ) by omega, mul_assoc]

open Classical in
/-- The unit of the closed states with the steps `k`, zero when there are none. -/
def stepCoeff {R : Type*} [CommRing R] (v : Rˣ) (k : Fin w.length → ℕ) : R :=
  if afterLabels w k (closedOffset w b k) = closedOffset w b k then
    (-1) ^ negSteps w k *
      ((v ^ (constExp w k (closedOffset w b k) + 2 * ∑ p, closedOffset w b k p) : Rˣ) : R)
  else 0

section Sum

variable {w c b}

/-- A closed state with all falls nonzero whose base labels are in the boxes is in the box. -/
lemma mem_colourBox_of_fallProd_ne_zero {R : Type*} [CommRing R] {v : Rˣ}
    (hc : ∀ p q, c p = c q ↔ (toPerm (ofWord w)).SameCycle p q)
    (hb : ∀ j, c (b j) = j) {k : Fin w.length → ℕ} {j : C} {N : ℕ} {x : Fin m → ℤ}
    (hx : afterLabels w k x = x) (h : fallProd v j (N : ℤ) w k c x ≠ 0)
    (h0 : 0 ≤ x (b j)) (hN : x (b j) < N) {p : Fin m} (hp : c p = j) : 0 ≤ x p ∧ x p < N := by
  have hcc := comp_eq_of_sameCycle hc
  have hpj := (hc p (b j)).1 (by rw [hb, hp])
  have h₁ := le_iff_of_sameCycle (.inl rfl) h hx hcc hpj hp
  have h₂ := le_iff_of_sameCycle (.inr rfl) h hx hcc hpj hp
  omega

variable [Fintype C] {R : Type*} [CommRing R] (A : Rˣ)

/-- The term of a closed state with its pivots. -/
lemma pivot_mul_stateTerm (hlink : ∀ X, linkForm w c X = 0) (k : Fin w.length → ℕ)
    (n : C → ℕ) (a : C → ℤ)
    (ho : afterLabels w k (closedOffset w b k) = closedOffset w b k) :
    (∏ p, pivot A (n (c p)) ((a ∘ c + closedOffset w b k) p)) *
        stateTerm A w k (fun p => (n (c p) : ℤ)) (a ∘ c + closedOffset w b k) =
      stepCoeff w b (A ^ 2) k * ∏ j, componentTerm w c b (A ^ 2) j k 0 (n j) (a j) := by
  set o := closedOffset w b k
  set v := A ^ 2 with hv
  have hterm : stateTerm A w k (fun p => (n (c p) : ℤ)) (a ∘ c + o) =
      (-1) ^ negSteps w k *
        ((v ^ (constExp w k o - ∑ j, ((n j : ℤ) - 1 - 2 * a j) * linExp j w k c o) : Rˣ) : R) *
        ∏ j, fallProd v j (n j) w k c (a ∘ c + o) := by
    rw [show (fun p => (n (c p) : ℤ)) = (fun j => (n j : ℤ)) ∘ c from rfl, stateTerm_eq, hlink,
      zpow_zero, Units.val_one, mul_one]
  have hfall : ∀ j, fallProd v j (n j) w k c (a ∘ c + o) =
      fallProd v j (n j) w k c (fun p => a j + o p) := fun j => by
    rw [fallProd_eq, ← fallProd_eq v j _ (fun _ => a j)]
    rfl
  have hsum : ∑ p, ((n (c p) : ℤ) - 1 - 2 * (a (c p) + o p)) =
      ∑ j, ((n j : ℤ) - 1 - 2 * a j) * ((univ.filter fun p => c p = j).card : ℕ) -
        2 * ∑ p, o p := by
    rw [← sum_fiberwise univ c fun p => ((n (c p) : ℤ) - 1 - 2 * (a (c p) + o p)),
      ← sum_fiberwise univ c o, mul_sum, ← sum_sub_distrib]
    refine sum_congr rfl fun j _ => ?_
    rw [mul_sum, ← nsmul_eq_mul', ← sum_const, ← sum_sub_distrib]
    refine sum_congr rfl fun p hp => ?_
    rw [(mem_filter.1 hp).2]
    ring
  have hpiv : ∏ p, pivot A (n (c p)) ((a ∘ c + o) p) =
      ((v ^ (-∑ p, ((n (c p) : ℤ) - 1 - 2 * (a (c p) + o p))) : Rˣ) : R) := by
    simp only [pivot, Pi.add_apply, Function.comp_apply, ← hv, ← sum_neg_distrib,
      MelvinMorton.prod_val_zpow]
  rw [hterm, hpiv, stepCoeff, if_pos ho, prod_congr rfl fun j _ => hfall j]
  simp only [componentTerm, prod_mul_distrib, MelvinMorton.prod_val_zpow, componentExp, add_zero]
  rw [hsum]
  have hexp : ((v ^ (-(∑ j, ((n j : ℤ) - 1 - 2 * a j) * ((univ.filter fun p => c p = j).card : ℕ) -
        2 * ∑ p, o p)) : Rˣ) : R) *
      ((v ^ (constExp w k o - ∑ j, ((n j : ℤ) - 1 - 2 * a j) * linExp j w k c o) : Rˣ) : R) =
      ((v ^ (constExp w k o + 2 * ∑ p, o p) : Rˣ) : R) *
        ((v ^ ∑ j, ((n j : ℤ) - 1 - 2 * a j) *
          -(linExp j w k c o + ((univ.filter fun p => c p = j).card : ℕ)) : Rˣ) : R) := by
    rw [← Units.val_mul, ← Units.val_mul, ← zpow_add, ← zpow_add]
    simp only [mul_neg, mul_add, sum_neg_distrib, sum_add_distrib]
    ring_nf
  linear_combination ((-1 : R) ^ negSteps w k *
    ∏ j, fallProd v j (n j) w k c (fun p => a j + o p)) * hexp

/-- The closed states with the steps `k`, summed with their pivots and with weights `F` at the base
labels, factor over the components. -/
lemma sum_closed_mul_eq (hc : ∀ p q, c p = c q ↔ (toPerm (ofWord w)).SameCycle p q)
    (hb : ∀ j, c (b j) = j) (hlink : ∀ X, linkForm w c X = 0) (k : Fin w.length → ℕ)
    (n : C → ℕ) (F : C → ℤ → R) :
    ∑ x ∈ colourBox c (fun j => n j + 1), (∏ j, F j (x (b j))) *
        ((∏ p, pivot A (n (c p) + 1) (x p)) * (if afterLabels w k x = x then
          stateTerm A w k (fun p => ((n (c p) + 1 : ℕ) : ℤ)) x else 0)) =
      stepCoeff w b (A ^ 2) k * ∏ j, ∑ a ∈ range (n j + 1),
        F j a * componentTerm w c b (A ^ 2) j k 0 ((n j + 1 : ℕ) : ℤ) a := by
  classical
  set o := closedOffset w b k
  by_cases ho : afterLabels w k o = o
  swap
  · rw [stepCoeff, if_neg ho, zero_mul]
    refine sum_eq_zero fun x _ => ?_
    rw [if_neg fun hx => ho (closedOffset_spec hc hb hx).1, mul_zero, mul_zero]
  simp only [prod_univ_sum, prod_mul_distrib, mul_sum, mul_left_comm (stepCoeff w b (A ^ 2) k)]
  rw [sum_congr rfl fun (a : C → ℕ) _ => congrArg (_ * ·) (pivot_mul_stateTerm A hlink k
    (fun j => n j + 1) (fun j => (a j : ℤ)) ho).symm]
  have hb0 : ∀ j, o (b j) = 0 := (closedOffset_spec hc hb ho).2.1
  have hclosed : ∀ a : C → ℤ, afterLabels w k (a ∘ c + o) = a ∘ c + o := fun a => by
    rw [add_comm, afterLabels_add, ho, Function.comp_assoc, comp_eq_of_sameCycle hc]
  refine sum_bij_ne_zero (fun x _ _ j => (x (b j)).toNat) (fun x hx hne => ?_)
    (fun x hx hne y hy hne' h => ?_) (fun a ha hne => ?_) fun x hx hne => ?_
  · simp only [colourBox, Fintype.mem_piFinset, mem_Ico, mem_range] at hx ⊢
    intro j
    have := hx (b j)
    rw [hb] at this
    omega
  · have hxc : afterLabels w k x = x := by_contra fun h => hne (by simp [h])
    have hyc : afterLabels w k y = y := by_contra fun h => hne' (by simp [h])
    rw [← (closedOffset_spec hc hb hxc).2.2, ← (closedOffset_spec hc hb hyc).2.2]
    refine congrArg (fun f : C → ℤ => f ∘ c + o) (funext fun j => ?_)
    simp only [colourBox, Fintype.mem_piFinset, mem_Ico] at hx hy
    have := congrFun h j
    have := (hx (b j)).1
    have := (hy (b j)).1
    omega
  · refine ⟨(fun j => (a j : ℤ)) ∘ c + o, ?_, ?_, funext fun j => by simp [hb, hb0]⟩
    · simp only [colourBox, Fintype.mem_piFinset, mem_Ico]
      intro p
      have hf : fallProd (A ^ 2) (c p) ((n (c p) + 1 : ℕ) : ℤ) w k c
          ((fun j => (a j : ℤ)) ∘ c + o) ≠ 0 := by
        intro h0
        apply hne
        rw [show (fun p => ((n (c p) + 1 : ℕ) : ℤ)) = (fun j => ((n j + 1 : ℕ) : ℤ)) ∘ c from rfl,
          stateTerm_eq]
        exact mul_eq_zero_of_right _ (mul_eq_zero_of_right _
          (mul_eq_zero_of_right _ (prod_eq_zero (mem_univ (c p)) h0)))
      refine mem_colourBox_of_fallProd_ne_zero hc hb (hclosed _) hf ?_ ?_ rfl <;>
      · simp only [Fintype.mem_piFinset, mem_range] at ha
        have := ha (c p)
        simp [hb, hb0]
        try omega
    · rw [if_pos (hclosed _)]
      convert hne using 4 with j
      simp [hb, hb0]
  · have hxc : afterLabels w k x = x := by_contra fun h => hne (by simp [h])
    rw [if_pos hxc]
    have hx0 : ∀ j, ((x (b j)).toNat : ℤ) = x (b j) := fun j => by
      simp only [colourBox, Fintype.mem_piFinset, mem_Ico] at hx
      exact Int.toNat_of_nonneg (hx (b j)).1
    simp only [hx0, (closedOffset_spec hc hb hxc).2.2]

/-- The closed states with the steps `k`, summed with their pivots, factor over the components. -/
lemma sum_closed_eq (hc : ∀ p q, c p = c q ↔ (toPerm (ofWord w)).SameCycle p q)
    (hb : ∀ j, c (b j) = j) (hlink : ∀ X, linkForm w c X = 0) (k : Fin w.length → ℕ)
    (n : C → ℕ) :
    ∑ x ∈ colourBox c (fun j => n j + 1), (∏ p, pivot A (n (c p) + 1) (x p)) *
        (if afterLabels w k x = x then
          stateTerm A w k (fun p => ((n (c p) + 1 : ℕ) : ℤ)) x else 0) =
      stepCoeff w b (A ^ 2) k * ∏ j, componentSum w c b (A ^ 2) j k (n j) := by
  simpa [componentSum_eq_sum] using sum_closed_mul_eq A hc hb hlink k n fun _ _ => (1 : R)

omit [Fintype C] in
/-- A component sum vanishes below the steps of the component. -/
lemma componentSum_eq_zero (hc : ∀ p q, c p = c q ↔ (toPerm (ofWord w)).SameCycle p q)
    (hb : ∀ j, c (b j) = j) {k : Fin w.length → ℕ}
    (ho : afterLabels w k (closedOffset w b k) = closedOffset w b k) {j : C} {n : ℕ}
    {i : Fin w.length} (hi : stepComponent w c i = j) (hk : n < k i) (v : Rˣ) :
    componentSum w c b v j k n = 0 := by
  rw [componentSum_eq_sum]
  refine sum_eq_zero fun a ha => ?_
  have hclosed : afterLabels w k (fun p => (a : ℤ) + closedOffset w b k p) =
      fun p => (a : ℤ) + closedOffset w b k p := by
    have h := afterLabels_add w k (closedOffset w b k) fun _ => (a : ℤ)
    rw [ho] at h
    simp only [show (fun p => (a : ℤ) + closedOffset w b k p) =
      closedOffset w b k + fun _ => (a : ℤ) from funext fun p => add_comm _ _]
    exact h
  by_contra h
  have hf := right_ne_zero_of_mul h
  have hb0 : closedOffset w b k (b j) = 0 := (closedOffset_spec hc hb ho).2.1 j
  have hbox := fun q hq => mem_colourBox_of_fallProd_ne_zero (N := n + 1) hc hb hclosed hf
    (by simp [hb0]) (by have := mem_range.1 ha; simp [hb0]; omega) (p := q) hq
  have := lt_of_fallProd_ne_zero hf (fun q hq => (hbox q hq).1) (fun q hq => by
    rw [hclosed]
    refine (hbox q ?_).2
    rw [← hq]
    exact (congrFun (comp_eq_of_sameCycle hc) q).symm) i hi
  omega

end Sum

open Classical in
/-- The coefficients of the sum of one component in the `s_p`. -/
def componentCoeff (j : C) (k : Fin w.length → ℕ) : ℕ → ℤ[T;T⁻¹] :=
  if h : Odd (componentExp w c b j k +
      (((falls j w k c (closedOffset w b k)).bind stepLevels).card : ℕ)) then
    (exists_laurent_walkSum_eq_sum.{0} (componentExp w c b j k) _ _ rfl h).choose
  else 0

variable [Fintype C]

/-- The coefficient of `∏ s_(p j)` in the state sum. -/
def expansionCoeff {R : Type*} [CommRing R] (v : Rˣ) (p : C → ℕ) : R :=
  ∑ k ∈ Fintype.piFinset fun _ : Fin w.length => range (univ.sup p + 1),
    stepCoeff w b v k * ∏ j, eval₂ (Int.castRingHom R) v (componentCoeff w c b j k (p j))

section Expansion

variable {w c b}

omit [Fintype C] in
lemma odd_componentExp_add (hc : ∀ p q, c p = c q ↔ (toPerm (ofWord w)).SameCycle p q)
    (hb : ∀ j, c (b j) = j) (hlink : ∀ X, linkForm w c X = 0) {k : Fin w.length → ℕ}
    (ho : afterLabels w k (closedOffset w b k) = closedOffset w b k) (j : C) :
    Odd (componentExp w c b j k +
      (((falls j w k c (closedOffset w b k)).bind stepLevels).card : ℕ)) := by
  rw [card_bind_stepLevels_falls]
  obtain ⟨r, hr⟩ := even_linExp_add_fallTotal j (comp_eq_of_sameCycle hc) ho
  obtain ⟨s, hs⟩ := odd_card_component j hc ⟨b j, hb j⟩ (hlink _)
  refine ⟨(fallTotal j w k c : ℤ) - r - s - 1, ?_⟩
  rw [componentExp, hs]
  push_cast
  linarith

omit [Fintype C] in
lemma componentSum_eq_sum_coeff.{u} (hc : ∀ p q, c p = c q ↔ (toPerm (ofWord w)).SameCycle p q)
    (hb : ∀ j, c (b j) = j) (hlink : ∀ X, linkForm w c X = 0) {k : Fin w.length → ℕ}
    (ho : afterLabels w k (closedOffset w b k) = closedOffset w b k) (j : C)
    {R : Type u} [CommRing R] (v : Rˣ) (n : ℕ) :
    componentSum w c b v j k n = ∑ p ∈ range (n + 1),
      eval₂ (Int.castRingHom R) v (componentCoeff w c b j k p) * cyclotomicBasis v p n := by
  rw [componentCoeff, dif_pos (odd_componentExp_add hc hb hlink ho j)]
  have h := (exists_laurent_walkSum_eq_sum.{0} (componentExp w c b j k) _ _ rfl
    (odd_componentExp_add hc hb hlink ho j)).choose_spec (R := ℤ[T;T⁻¹])
    (isUnit_T (R := ℤ) 1).unit n
  set φ : ℤ[T;T⁻¹] →+* R := eval₂ (Int.castRingHom R) v
  have hφ : Units.map (φ : ℤ[T;T⁻¹] →* R) (isUnit_T (R := ℤ) 1).unit = v :=
    Units.ext ((eval₂_T _ _ _).trans (by rw [zpow_one]))
  have hid : ∀ f : ℤ[T;T⁻¹],
      eval₂ (Int.castRingHom ℤ[T;T⁻¹]) (isUnit_T (R := ℤ) 1).unit f = f := eval_unit_T
  have h' := congrArg φ h
  simp only [map_walkSum, map_sum, map_mul, map_cyclotomicBasis, hφ, hid] at h'
  exact h'

omit [Fintype C] in
lemma componentCoeff_eq_zero (hc : ∀ p q, c p = c q ↔ (toPerm (ofWord w)).SameCycle p q)
    (hb : ∀ j, c (b j) = j) (hlink : ∀ X, linkForm w c X = 0) {k : Fin w.length → ℕ}
    (ho : afterLabels w k (closedOffset w b k) = closedOffset w b k) {j : C} {p : ℕ}
    {i : Fin w.length} (hi : stepComponent w c i = j) (hp : p < k i) :
    componentCoeff w c b j k p = 0 := by
  refine eq_zero_of_sum_cyclotomicBasis_eq_zero _ qBrace_unit_T_ne_zero (k := k i) (fun n hn => ?_)
    p hp
  have h := componentSum_eq_sum_coeff hc hb hlink ho j (isUnit_T (R := ℤ) 1).unit n
  simp only [eval_unit_T] at h
  rw [← h, componentSum_eq_zero hc hb ho hi hn]

lemma stepCoeff_mul_prod_componentCoeff_eq_zero {R : Type*} [CommRing R] (v : Rˣ)
    (hc : ∀ p q, c p = c q ↔ (toPerm (ofWord w)).SameCycle p q)
    (hb : ∀ j, c (b j) = j) (hlink : ∀ X, linkForm w c X = 0) {k : Fin w.length → ℕ}
    {p : C → ℕ} (hk : k ∉ Fintype.piFinset fun _ => range (univ.sup p + 1)) :
    stepCoeff w b v k *
      ∏ j, eval₂ (Int.castRingHom R) v (componentCoeff w c b j k (p j)) = 0 := by
  by_cases ho : afterLabels w k (closedOffset w b k) = closedOffset w b k
  swap
  · rw [stepCoeff, if_neg ho, zero_mul]
  simp only [Fintype.mem_piFinset, mem_range, not_forall, not_lt] at hk
  obtain ⟨i, hi⟩ := hk
  have hp : p (stepComponent w c i) < k i :=
    lt_of_le_of_lt (le_sup (mem_univ _)) (Nat.lt_of_succ_le hi)
  rw [prod_eq_zero (mem_univ _)
    (by rw [componentCoeff_eq_zero hc hb hlink ho rfl hp, map_zero]), mul_zero]

/-- The steps below the dimensions, with the functions of the components, expand in the products
of the `s_p` with the coefficients `expansionCoeff`. -/
theorem sum_stepCoeff_mul_prod_componentSum {R : Type*} [CommRing R] (v : Rˣ)
    (hc : ∀ p q, c p = c q ↔ (toPerm (ofWord w)).SameCycle p q)
    (hb : ∀ j, c (b j) = j) (hlink : ∀ X, linkForm w c X = 0) (n : C → ℕ) :
    ∑ k ∈ Fintype.piFinset fun _ : Fin w.length => range (univ.sup fun j => n j + 1),
        stepCoeff w b v k * ∏ j, componentSum w c b v j k (n j) =
      ∑ p ∈ Fintype.piFinset fun j => range (n j + 1),
        expansionCoeff w c b v p * ∏ j, cyclotomicBasis v (p j) (n j) := by
  rw [sum_congr rfl fun k _ => show stepCoeff w b v k * ∏ j, componentSum w c b v j k (n j) =
      ∑ p ∈ Fintype.piFinset fun j => range (n j + 1), stepCoeff w b v k *
        ((∏ j, eval₂ (Int.castRingHom R) v (componentCoeff w c b j k (p j))) *
          ∏ j, cyclotomicBasis v (p j) (n j)) by
    by_cases ho : afterLabels w k (closedOffset w b k) = closedOffset w b k
    · simp only [componentSum_eq_sum_coeff hc hb hlink ho, prod_univ_sum, prod_mul_distrib,
        mul_sum]
    · simp [stepCoeff, ho]]
  rw [sum_comm]
  refine sum_congr rfl fun p hp => ?_
  simp only [expansionCoeff, ← mul_assoc, ← sum_mul]
  congr 1
  refine (sum_subset ?_ fun k _ hk =>
    stepCoeff_mul_prod_componentCoeff_eq_zero v hc hb hlink hk).symm
  refine Fintype.piFinset_subset _ _ fun i => range_subset_range.2 ?_
  have : Nonempty C := ⟨stepComponent w c i⟩
  obtain ⟨j, -, hj⟩ := exists_mem_eq_sup univ univ_nonempty p
  rw [hj]
  exact (Nat.succ_le_of_lt (mem_range.1 (Fintype.mem_piFinset.1 hp j))).trans
    (le_sup (f := fun j => n j + 1) (mem_univ j))

/-- The state sum of a closed braid with vanishing linking numbers and self-writhes is an integral
combination of products of the `s_p`. -/
theorem braidValue_eq_sum_expansionCoeff {R : Type*} [CommRing R] (A : Rˣ)
    (hc : ∀ p q, c p = c q ↔ (toPerm (ofWord w)).SameCycle p q)
    (hb : ∀ j, c (b j) = j) (hlink : ∀ X, linkForm w c X = 0) (n : C → ℕ) :
    braidValue A w c (fun j => n j + 1) = ∑ p ∈ Fintype.piFinset fun j => range (n j + 1),
      expansionCoeff w c b (A ^ 2) p * ∏ j, cyclotomicBasis (A ^ 2) (p j) (n j) := by
  simp only [braidValue, closedSum, mul_sum]
  rw [sum_comm, sum_congr rfl fun k _ => sum_closed_eq A hc hb hlink k n,
    sum_stepCoeff_mul_prod_componentSum (A ^ 2) hc hb hlink n]

end Expansion

end Canon.BraidWord

end
