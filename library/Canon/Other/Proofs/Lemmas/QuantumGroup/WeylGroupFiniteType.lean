import Canon.Other.Proofs.QuantumGroup.WeylGroup
import Mathlib.Data.Int.Interval
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination

/-!
# The Weyl group of a Cartan datum of finite type

For a Cartan datum of finite type the Weyl group is finite, every image of a simple root has
coefficients of one sign, and the identity is the only element that keeps all simple roots
positive.

The sign property is proved from positive definiteness alone: the coefficients `c k` of a root of
length squared `2 d` satisfy `d ∣ c k * d k`, so that both its positive and its negative part
would have length squared at least `2 d`.
-/

open Finsupp

namespace Canon.CartanDatum

variable {I : Type*} (D : CartanDatum I)

lemma form_single_one_left (i : I) (x : I →₀ ℤ) :
    D.form (single i 1) x = D.d i * D.rootLattice.coroot i x := by
  induction x using Finsupp.induction_linear with
  | zero => simp
  | add x y hx hy => simp [hx, hy, mul_add]
  | single j n => simp [rootLattice, dot, linearCombination_single]; ring

lemma rootLattice_coroot_single (i j : I) (n : ℤ) :
    D.rootLattice.coroot i (single j n) = n * D.a i j := by
  simp [rootLattice, linearCombination_single]

lemma simpleReflection_eq_sub_single (i : I) (x : I →₀ ℤ) :
    D.simpleReflection i x = x - single i (D.rootLattice.coroot i x) := by
  show x - D.rootLattice.coroot i x • single i (1 : ℤ) = _
  rw [smul_single, smul_eq_mul, mul_one]

lemma simpleReflection_single_self (i : I) :
    D.simpleReflection i (single i 1) = -single i 1 := by
  rw [simpleReflection_eq_sub_single, rootLattice_coroot_single, D.a_self, ← single_neg,
      ← single_sub]
  norm_num

lemma simpleReflection_mul_self (i : I) :
    D.simpleReflection i * D.simpleReflection i = 1 := by
  refine LinearEquiv.ext fun x => ?_
  show D.simpleReflection i (D.simpleReflection i x) = x
  exact D.rootLattice.reflection i |>.symm_apply_apply x

lemma form_simpleReflection (i : I) (x y : I →₀ ℤ) :
    D.form (D.simpleReflection i x) (D.simpleReflection i y) = D.form x y := by
  have h : ∀ c : ℤ, single i c = c • single i (1 : ℤ) := fun c => by simp
  rw [simpleReflection_eq_sub_single, simpleReflection_eq_sub_single, h,
    h (D.rootLattice.coroot i y)]
  simp only [map_sub, map_smul, LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul]
  rw [D.form_comm x (single i 1), form_single_one_left, form_single_one_left,
    form_single_one_left, rootLattice_coroot_single, D.a_self]
  ring

lemma form_of_mem_weylGroup {g : (I →₀ ℤ) ≃ₗ[ℤ] (I →₀ ℤ)} (hg : g ∈ D.weylGroup)
    (x y : I →₀ ℤ) : D.form (g x) (g y) = D.form x y := by
  induction hg using Subgroup.closure_induction generalizing x y with
  | mem g h => obtain ⟨i, rfl⟩ := h; exact D.form_simpleReflection i x y
  | one => rfl
  | mul a b _ _ ha hb => exact (ha _ _).trans (hb x y)
  | inv a _ ha =>
    rw [← ha (a⁻¹ x) (a⁻¹ y)]
    show D.form (a (a.symm x)) (a (a.symm y)) = _
    rw [a.apply_symm_apply, a.apply_symm_apply]

lemma simpleReflection_mem_weylGroup (i : I) : D.simpleReflection i ∈ D.weylGroup :=
  Subgroup.subset_closure ⟨i, rfl⟩

lemma wordProd_reverse_mul (u : List I) : D.wordProd u.reverse * D.wordProd u = 1 := by
  induction u with
  | nil => simp [wordProd]
  | cons i u ih =>
    simp only [wordProd, List.reverse_cons, List.map_append, List.map_cons, List.map_nil,
      List.prod_append, List.prod_cons, List.prod_nil, mul_one] at ih ⊢
    rw [mul_assoc, ← mul_assoc (D.simpleReflection i), simpleReflection_mul_self, one_mul, ih]

lemma exists_wordProd_eq {g : (I →₀ ℤ) ≃ₗ[ℤ] (I →₀ ℤ)} (hg : g ∈ D.weylGroup) :
    ∃ w, D.wordProd w = g := by
  induction hg using Subgroup.closure_induction with
  | mem g h => obtain ⟨i, rfl⟩ := h; exact ⟨[i], by simp [wordProd]⟩
  | one => exact ⟨[], rfl⟩
  | mul a b _ _ ha hb =>
    obtain ⟨u, rfl⟩ := ha
    obtain ⟨v, rfl⟩ := hb
    exact ⟨u ++ v, by simp [wordProd]⟩
  | inv a _ ha =>
    obtain ⟨u, rfl⟩ := ha
    exact ⟨u.reverse, eq_inv_of_mul_eq_one_left (D.wordProd_reverse_mul u)⟩

lemma wordProd_mem_weylGroup (w : List I) : D.wordProd w ∈ D.weylGroup := by
  induction w with
  | nil => exact one_mem _
  | cons i w ih => exact mul_mem (D.simpleReflection_mem_weylGroup i) ih

lemma dvd_apply_mul_of_mem_weylGroup {g : (I →₀ ℤ) ≃ₗ[ℤ] (I →₀ ℤ)} (hg : g ∈ D.weylGroup)
    (j k : I) : (D.d j : ℤ) ∣ g (single j 1) k * D.d k := by
  classical
  obtain ⟨w, rfl⟩ := D.exists_wordProd_eq hg
  induction w generalizing k with
  | nil =>
    show (D.d j : ℤ) ∣ single j 1 k * D.d k
    rcases eq_or_ne j k with rfl | h <;> simp [*]
  | cons i w ih =>
    replace ih := fun k => ih k (D.wordProd_mem_weylGroup w)
    show (D.d j : ℤ) ∣ D.simpleReflection i (D.wordProd w (single j 1)) k * D.d k
    rw [simpleReflection_eq_sub_single, Finsupp.sub_apply, sub_mul]
    refine (ih k).sub ?_
    rw [single_apply]
    split_ifs with h
    · subst h
      have : ∀ x : I →₀ ℤ, (∀ l, (D.d j : ℤ) ∣ x l * D.d l) →
          (D.d j : ℤ) ∣ D.form (single i 1) x := by
        intro x
        induction x using Finsupp.induction with
        | zero => simp
        | single_add l c f hl hc hf =>
          intro hx
          rw [map_add, form_single, one_mul, D.dot_comm i l, dot, ← mul_assoc]
          refine dvd_add (dvd_mul_of_dvd_left ?_ _) (hf fun m => ?_)
          · simpa [Finsupp.notMem_support_iff.1 hl] using hx l
          · rcases eq_or_ne l m with rfl | hm
            · simp [Finsupp.notMem_support_iff.1 hl]
            · simpa [hm, single_eq_of_ne (Ne.symm hm)] using hx m
      rw [mul_comm, ← form_single_one_left]
      exact this _ ih
    · simp

lemma two_mul_dvd_form_self (d : ℤ) (x : I →₀ ℤ) (hx : ∀ k, d ∣ x k * D.d k) :
    2 * d ∣ D.form x x := by
  classical
  induction x using Finsupp.induction with
  | zero => simp
  | single_add l c f hl hc hf =>
    have hfd : ∀ m, d ∣ f m * D.d m := fun m => by
      rcases eq_or_ne l m with rfl | hm
      · simp [Finsupp.notMem_support_iff.1 hl]
      · simpa [single_eq_of_ne (Ne.symm hm)] using hx m
    have hcl : d ∣ c * D.d l := by simpa [Finsupp.notMem_support_iff.1 hl] using hx l
    have e : D.form (single l c) f = c * D.d l * D.rootLattice.coroot l f := by
      rw [show single l c = c • single l (1 : ℤ) by simp, map_smul, LinearMap.smul_apply,
        form_single_one_left, smul_eq_mul]
      ring
    simp only [map_add, LinearMap.add_apply, form_single, dot_self, D.form_comm f (single l c), e]
    obtain ⟨a, ha⟩ := hcl
    obtain ⟨b, hb⟩ := hf hfd
    exact ⟨c * a + a * D.rootLattice.coroot l f + b, by
      linear_combination (2 * c + 2 * D.rootLattice.coroot l f) * ha + hb⟩

lemma form_nonpos_of_disjoint (x y : I →₀ ℤ) (hx : 0 ≤ x) (hy : 0 ≤ y)
    (h : ∀ k, x k = 0 ∨ y k = 0) : D.form x y ≤ 0 := by
  rw [← x.sum_single, ← y.sum_single]
  simp only [Finsupp.sum, map_sum, LinearMap.sum_apply, form_single]
  refine Finset.sum_nonpos fun k hk => Finset.sum_nonpos fun l hl => ?_
  rcases eq_or_ne k l with rfl | hne
  · rcases h k with h0 | h0 <;> simp [h0]
  · exact mul_nonpos_of_nonneg_of_nonpos (hx _) <| mul_nonpos_of_nonneg_of_nonpos (hy _) <|
      mul_nonpos_of_nonneg_of_nonpos (by positivity) (D.a_nonpos hne.symm)

variable {D} in
/-- In finite type every image of a simple root under the Weyl group is positive or negative. -/
lemma IsFiniteType.nonneg_or_nonpos (h : D.IsFiniteType)
    {g : (I →₀ ℤ) ≃ₗ[ℤ] (I →₀ ℤ)} (hg : g ∈ D.weylGroup) (j : I) :
    0 ≤ g (single j 1) ∨ g (single j 1) ≤ 0 := by
  classical
  set β := g (single j 1) with hβ
  set P := β.filter (fun k => 0 ≤ β k) with hP
  set N := -β.filter (fun k => ¬ 0 ≤ β k) with hN
  have hPN : β = P - N := by
    rw [hP, hN, sub_neg_eq_add, Finsupp.filter_add_filter_not]
  have hP0 : 0 ≤ P := fun k => by
    rw [hP, Finsupp.filter_apply]
    split_ifs with hk
    · exact hk
    · exact le_rfl
  have hN0 : 0 ≤ N := fun k => by
    rw [hN, Finsupp.neg_apply, Finsupp.filter_apply]
    split_ifs with hk
    · simp
    · simp only [Pi.zero_apply, Finsupp.coe_zero, neg_nonneg]
      omega
  by_contra hc
  rw [not_or] at hc
  have hNne : N ≠ 0 := fun e => hc.1 (by rw [hPN, e, sub_zero]; exact hP0)
  have hPne : P ≠ 0 := fun e => hc.2 (by
    intro k
    have := hN0 k
    rw [hPN, e]
    simpa using this)
  have hdvd := fun k => D.dvd_apply_mul_of_mem_weylGroup hg j k
  have two_le : ∀ (x : I →₀ ℤ), x ≠ 0 → (∀ k, (D.d j : ℤ) ∣ x k * D.d k) →
      2 * (D.d j : ℤ) ≤ D.form x x :=
    fun x hx hd => Int.le_of_dvd (h.2 x hx) (D.two_mul_dvd_form_self _ x hd)
  have h1 := two_le P hPne fun k => by
    rw [hP, Finsupp.filter_apply]; split_ifs <;> simp [hdvd k, hβ]
  have h2 := two_le N hNne fun k => by
    rw [hN, Finsupp.neg_apply, Finsupp.filter_apply]; split_ifs <;> simp [hdvd k, hβ]
  have h3 := D.form_nonpos_of_disjoint P N hP0 hN0 fun k => by
    rw [hP, hN, Finsupp.neg_apply, Finsupp.filter_apply, Finsupp.filter_apply]
    split_ifs <;> simp
  have h4 : D.form β β = 2 * D.d j := by
    rw [hβ, D.form_of_mem_weylGroup hg, form_single, one_mul, one_mul, dot_self]
  rw [hPN] at h4
  simp only [map_sub, LinearMap.sub_apply, D.form_comm N P] at h4
  have := D.d_pos j
  omega

variable {D} in
/-- If a simple reflection makes a positive root negative, the root is that simple root. -/
lemma IsFiniteType.eq_single_of_reflection_nonpos (_h : D.IsFiniteType)
    {g : (I →₀ ℤ) ≃ₗ[ℤ] (I →₀ ℤ)} (hg : g ∈ D.weylGroup) {j r : I}
    (h0 : 0 ≤ g (single j 1)) (h1 : D.simpleReflection r (g (single j 1)) ≤ 0) :
    g (single j 1) = single r 1 := by
  classical
  set β := g (single j 1) with hβ
  have hsupp : β = single r (β r) := by
    ext k
    rcases eq_or_ne r k with rfl | hk
    · simp
    · have h' := h1 k
      rw [simpleReflection_eq_sub_single, Finsupp.sub_apply, single_eq_of_ne (Ne.symm hk),
          sub_zero] at h'
      rw [single_eq_of_ne (Ne.symm hk)]
      exact le_antisymm h' (h0 k)
  have hlen : D.form β β = 2 * D.d j := by
    rw [hβ, D.form_of_mem_weylGroup hg, form_single, one_mul, one_mul, dot_self]
  have hd := D.dvd_apply_mul_of_mem_weylGroup hg j r
  rw [← hβ] at hd
  have hc0 : 0 ≤ β r := h0 r
  rw [hsupp, form_single, dot_self] at hlen
  generalize hc : β r = c at hlen hd hc0 hsupp
  obtain ⟨t, ht⟩ := hd
  have hd' : (0 : ℤ) < D.d j := by exact_mod_cast D.d_pos j
  have hlen' : c * c * (D.d r : ℤ) = D.d j := by linarith
  have h1' : c * t = 1 := mul_right_cancel₀ hd'.ne' (by linear_combination hlen' - c * ht)
  rcases Int.eq_one_or_neg_one_of_mul_eq_one h1' with rfl | rfl
  · exact hsupp
  · omega

lemma conj_simpleReflection {g : (I →₀ ℤ) ≃ₗ[ℤ] (I →₀ ℤ)} (hg : g ∈ D.weylGroup) {i r : I}
    (h : g (single i 1) = single r 1) :
    g * D.simpleReflection i = D.simpleReflection r * g := by
  refine LinearEquiv.ext fun x => ?_
  show g (D.simpleReflection i x) = D.simpleReflection r (g x)
  have hd : (D.d i : ℤ) = D.d r := by
    have := D.form_of_mem_weylGroup hg (single i 1) (single i 1)
    rw [h, form_single, form_single, dot_self, dot_self] at this
    omega
  have he := D.form_of_mem_weylGroup hg (single i 1) x
  rw [h, form_single_one_left, form_single_one_left, hd] at he
  have hco := mul_left_cancel₀ (by exact_mod_cast (D.d_pos r).ne') he
  rw [simpleReflection_eq_sub_single, simpleReflection_eq_sub_single, map_sub, hco,
    ← mul_one (D.rootLattice.coroot i x), ← smul_eq_mul (D.rootLattice.coroot i x) (1 : ℤ),
    ← smul_single, map_smul, h]
  simp

variable {D} in
/-- Exchange: a word whose product makes `α i` negative has a letter that can be removed in
exchange for a final `i`. -/
lemma IsFiniteType.exists_exchange (h : D.IsFiniteType) (i : I) :
    ∀ v : List I, D.wordProd v (single i 1) ≤ 0 →
      ∃ v', v'.length + 1 = v.length ∧ D.wordProd v = D.wordProd v' * D.simpleReflection i
  | [], hv => absurd (hv i) (by simp [wordProd])
  | r :: v, hv => by
    have hmem := D.wordProd_mem_weylGroup v
    rcases h.nonneg_or_nonpos hmem i with hpos | hneg
    · refine ⟨v, rfl, ?_⟩
      have he := h.eq_single_of_reflection_nonpos hmem hpos (r := r) hv
      rw [D.conj_simpleReflection hmem he]
      simp [wordProd]
    · obtain ⟨v', hlen, he⟩ := h.exists_exchange i v hneg
      refine ⟨r :: v', by simp [hlen], ?_⟩
      simp only [wordProd, List.map_cons, List.prod_cons] at he ⊢
      rw [he, mul_assoc]

variable {D} in
/-- The identity is the only element of the Weyl group that keeps all simple roots positive. -/
lemma IsFiniteType.eq_one_of_forall_nonneg (h : D.IsFiniteType)
    {g : (I →₀ ℤ) ≃ₗ[ℤ] (I →₀ ℤ)} (hg : g ∈ D.weylGroup) (hpos : ∀ i, 0 ≤ g (single i 1)) :
    g = 1 := by
  obtain ⟨w, rfl⟩ := D.exists_wordProd_eq hg
  induction hn : w.length using Nat.strong_induction_on generalizing w with
  | _ n ih =>
    subst hn
    rcases w.eq_nil_or_concat with rfl | ⟨v, i, rfl⟩
    · rfl
    have he : D.wordProd (v ++ [i]) = D.wordProd v * D.simpleReflection i := by simp [wordProd]
    rw [List.concat_eq_append] at hpos ⊢
    have hneg : D.wordProd v (single i 1) ≤ 0 := by
      have h' := hpos i
      rw [he] at h'
      change 0 ≤ D.wordProd v (D.simpleReflection i (single i 1)) at h'
      rw [simpleReflection_single_self, map_neg] at h'
      intro k
      simpa using h' k
    obtain ⟨v', hlen, hv'⟩ := h.exists_exchange i v hneg
    have hw : D.wordProd (v ++ [i]) = D.wordProd v' := by
      rw [he, hv', mul_assoc, simpleReflection_mul_self, mul_one]
    rw [hw] at hpos ⊢
    exact ih v'.length (by simp; omega) v' (D.wordProd_mem_weylGroup v') hpos rfl

lemma finite_setOf_form_self_le (h : D.IsFiniteType) (C : ℤ) :
    {x : I →₀ ℤ | D.form x x ≤ C}.Finite := by
  classical
  have := h.1
  cases nonempty_fintype I
  set A : Matrix I I ℤ := Matrix.of fun i j => D.dot i j with hA
  have hmul : ∀ x : I →₀ ℤ, ∀ i, (A.mulVec (⇑x)) i = D.form (single i 1) x := fun x i => by
    induction x using Finsupp.induction_linear with
    | zero => simp [Matrix.mulVec, dotProduct]
    | add y z hy hz => rw [Finsupp.coe_add, Matrix.mulVec_add, Pi.add_apply, hy, hz, map_add]
    | single j n =>
      rw [form_single, one_mul, Finsupp.single_eq_pi_single, Matrix.mulVec_single]
      simp [hA, mul_comm]
  have hdet : A.det ≠ 0 := fun hd => by
    obtain ⟨v, hv, hv0⟩ := Matrix.exists_mulVec_eq_zero_iff.2 hd
    set x := Finsupp.equivFunOnFinite.symm v with hx
    have hxv : ⇑x = v := Finsupp.equivFunOnFinite.apply_symm_apply v
    have hx0 : x ≠ 0 := fun e => hv (by rw [← hxv, e]; rfl)
    have : D.form x x = 0 := by
      conv_lhs => arg 1; arg 2; rw [← x.sum_single]
      simp only [Finsupp.sum, map_sum, LinearMap.sum_apply]
      refine Finset.sum_eq_zero fun i _ => ?_
      rw [show single i (x i) = x i • single i (1 : ℤ) by simp, map_smul, LinearMap.smul_apply,
        ← hmul, hxv, hv0]
      simp
    exact (h.2 x hx0).ne' this
  let y : I → (I →₀ ℤ) := fun k => Finsupp.equivFunOnFinite.symm fun i => A.adjugate k i
  have hy : ∀ x k, D.form x (y k) = A.det * x k := fun x k => by
    have e : (A.adjugate.mulVec (A.mulVec ⇑x)) k = A.det * x k := by
      rw [Matrix.mulVec_mulVec, Matrix.adjugate_mul, Matrix.smul_mulVec, Matrix.one_mulVec]
      simp
    rw [← e, D.form_comm]
    conv_lhs => rw [← Finsupp.univ_sum_single (y k)]
    simp only [map_sum, LinearMap.sum_apply, Matrix.mulVec, dotProduct]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [show single i (y k i) = y k i • single i (1 : ℤ) by simp, map_smul, LinearMap.smul_apply,
      ← hmul, smul_eq_mul]
    simp [y, Matrix.mulVec, dotProduct]
  have hcs : ∀ x z : I →₀ ℤ, D.form x z ^ 2 ≤ D.form x x * D.form z z := fun x z => by
    rcases eq_or_ne z 0 with rfl | hz
    · simp
    have hzz := h.2 z hz
    have h0 : 0 ≤ D.form (D.form z z • x - D.form x z • z) (D.form z z • x - D.form x z • z) := by
      rcases eq_or_ne (D.form z z • x - D.form x z • z) 0 with e | e
      · simp [e]
      · exact (h.2 _ e).le
    simp only [map_sub, map_smul, LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul,
      D.form_comm z x] at h0
    nlinarith
  refine (((Set.Finite.pi' fun k => Set.finite_Icc (-(C * D.form (y k) (y k)))
    (C * D.form (y k) (y k))).preimage DFunLike.coe_injective.injOn).insert 0).subset
    fun x (hx : D.form x x ≤ C) => ?_
  rcases eq_or_ne x 0 with rfl | hx0
  · exact Set.mem_insert _ _
  refine Set.mem_insert_of_mem _ fun k => ⟨?_, ?_⟩ <;>
  · have hb := hcs x (y k)
    rw [hy] at hb
    have h2 : (0 : ℤ) ≤ D.form (y k) (y k) := by
      rcases eq_or_ne (y k) 0 with e | e
      · simp [e]
      · exact (h.2 _ e).le
    have h3 : (1 : ℤ) ≤ A.det ^ 2 := by
      have : 0 < A.det ^ 2 := by positivity
      omega
    have h4 : (x k) ^ 2 ≤ C * D.form (y k) (y k) := by
      calc (x k) ^ 2 ≤ A.det ^ 2 * (x k) ^ 2 := le_mul_of_one_le_left (sq_nonneg _) h3
        _ = (A.det * x k) ^ 2 := by ring
        _ ≤ _ := hb.trans (mul_le_mul_of_nonneg_right hx h2)
    have h5 := Int.le_self_sq (x k)
    have h6 := Int.le_self_sq (-(x k))
    simp only [neg_sq] at h6
    linarith

lemma finite_weylGroup (h : D.IsFiniteType) : Finite D.weylGroup := by
  have := h.1
  have hfin : ∀ i, Finite {x : I →₀ ℤ | D.form x x ≤ 2 * D.d i} :=
    fun i => (D.finite_setOf_form_self_le h _).to_subtype
  refine Finite.of_injective (fun (g : D.weylGroup) i =>
    (⟨g.1 (single i 1), ?_⟩ : {x : I →₀ ℤ | D.form x x ≤ 2 * D.d i})) fun g g' e => ?_
  · show D.form _ _ ≤ _
    rw [D.form_of_mem_weylGroup g.2, form_single]
    simp
  · apply Subtype.ext
    refine LinearEquiv.toLinearMap_injective (Finsupp.lhom_ext' fun i => LinearMap.ext_ring ?_)
    exact congrArg Subtype.val (congrFun e i)

end Canon.CartanDatum
