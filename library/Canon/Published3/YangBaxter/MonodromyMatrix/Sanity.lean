/-
Tests for the monodromy matrix of a vertex model.
-/
import Canon.Lemmas.Links3.YangBaxter.MonodromyMatrix
import Canon.Published3.YangBaxter.MonodromyMatrix
import Mathlib.Tactic.Module

/-!
# Tests for the monodromy matrix of a vertex model

* `eq_prod`: the monodromy matrix is the ordered product of the L-operators on the auxiliary space
  and the spaces of the sites, the L-operator of the site `0` acting first.
* `one_site`, `two_sites`, `order`: rows with one and two sites.
* `shift`, `transferMatrix_permutation`: with the permutation operator at every site the states are
  shifted by one place, and the transfer matrix, the trace over the auxiliary space, is the cyclic
  shift.
* `exchangeRelation`, `transfer_comm`: the exchange relation of the L-operators of two models gives
  that of the monodromy matrices, and then the transfer matrices commute.
* `spin_chain`: the example of the Heisenberg chain, with the L-operators `u + P`.
-/

namespace Published3.MonodromyMatrixSanity

open Finset

variable {α β R : Type*} [Fintype α] [DecidableEq α] [CommRing R] {k : ℕ}

/-- The L-operator of the site `i`, on the auxiliary space and the spaces of all sites. -/
def siteOperator [DecidableEq β] (w : Fin k → Matrix (α × β) (α × β) R) (i : Fin k) :
    Matrix (α × (Fin k → β)) (α × (Fin k → β)) R :=
  .of fun p p' => if ∀ j, j ≠ i → p.2 j = p'.2 j then w i (p.1, p.2 i) (p'.1, p'.2 i) else 0

/-- An operator on the auxiliary space and `k` sites, with a new site `0` that it does not touch. -/
def addSite [DecidableEq β] (M : Matrix (α × (Fin k → β)) (α × (Fin k → β)) R) :
    Matrix (α × (Fin (k + 1) → β)) (α × (Fin (k + 1) → β)) R :=
  .of fun p p' => if p.2 0 = p'.2 0 then M (p.1, Fin.tail p.2) (p'.1, Fin.tail p'.2) else 0

omit [Fintype α] in
/-- A new site next to the identity. -/
theorem addSite_one [DecidableEq β] :
    addSite (1 : Matrix (α × (Fin k → β)) (α × (Fin k → β)) R) = 1 := by
  ext ⟨a, x⟩ ⟨b, y⟩
  simp only [addSite, Matrix.of_apply, Matrix.one_apply, Prod.mk.injEq]
  rw [← ite_and]
  refine if_congr ?_ rfl rfl
  constructor
  · rintro ⟨h, rfl, h'⟩
    exact ⟨rfl, by rw [← Fin.cons_self_tail x, h, h', Fin.cons_self_tail]⟩
  · rintro ⟨rfl, rfl⟩
    exact ⟨rfl, rfl, rfl⟩

omit [DecidableEq α] in
/-- A new site next to a product. -/
theorem addSite_mul [Fintype β] [DecidableEq β]
    (M N : Matrix (α × (Fin k → β)) (α × (Fin k → β)) R) :
    addSite (M * N) = addSite M * addSite N := by
  ext ⟨a, x⟩ ⟨b, y⟩
  simp only [addSite, Matrix.of_apply, Matrix.mul_apply, Fintype.sum_prod_type, ite_mul, zero_mul,
    mul_ite, mul_zero]
  split_ifs with h
  · refine sum_congr rfl fun c _ => ?_
    rw [← (Fin.consEquiv fun _ => β).sum_comp, Fintype.sum_prod_type_right]
    refine sum_congr rfl fun z _ => ?_
    rw [sum_eq_single (y 0)]
    · simp only [Fin.consEquiv_apply, Fin.cons_zero, h, if_true]
      rfl
    · intro t _ ht
      simp [Fin.consEquiv_apply, ht]
    · simp
  · refine (sum_eq_zero fun c _ => sum_eq_zero fun z _ => ?_).symm
    split_ifs with h1 h2
    · exact absurd (h2.trans h1) h
    · rfl
    · rfl

/-- The monodromy matrix is the product of the L-operators, the site `0` acting first. -/
theorem eq_prod [Fintype β] [DecidableEq β] :
    ∀ {k : ℕ} (w : Fin k → Matrix (α × β) (α × β) R),
      monodromyMatrix w = (List.ofFn (siteOperator w)).reverse.prod
  | 0, w => by
    ext ⟨a, x⟩ ⟨b, y⟩
    simp [monodromyMatrix_zero, Matrix.one_apply, Subsingleton.elim x y]
  | k + 1, w => by
    have hsucc : ∀ i : Fin k, siteOperator w i.succ = addSite (siteOperator (Fin.tail w) i) := by
      intro i
      ext ⟨a, x⟩ ⟨b, y⟩
      simp only [siteOperator, addSite, Matrix.of_apply, Fin.forall_fin_succ, ← ite_and]
      refine if_congr ?_ rfl rfl
      simp [Fin.tail, Fin.succ_ne_zero i, eq_comm]
    have hprod : ∀ l : List (Matrix (α × (Fin k → β)) (α × (Fin k → β)) R),
        addSite l.prod = (l.map addSite).prod := by
      intro l
      induction l with
      | nil => exact addSite_one
      | cons M l ih => rw [List.prod_cons, addSite_mul, ih, List.map_cons, List.prod_cons]
    rw [List.ofFn_succ, List.reverse_cons, List.prod_append, List.prod_singleton]
    simp only [hsucc]
    rw [show (List.ofFn fun i => addSite (siteOperator (Fin.tail w) i)) =
      (List.ofFn (siteOperator (Fin.tail w))).map addSite by rw [List.map_ofFn]; rfl,
      ← List.map_reverse, ← hprod, ← eq_prod]
    ext ⟨a, x⟩ ⟨b, y⟩
    rw [monodromyMatrix_succ, Matrix.mul_apply, Fintype.sum_prod_type]
    refine sum_congr rfl fun c _ => ?_
    rw [sum_eq_single (Fin.cons (x 0) (Fin.tail y))]
    · simp [addSite, siteOperator, Fin.forall_fin_succ, Fin.tail]
    · intro z _ hz
      simp only [addSite, siteOperator, Matrix.of_apply]
      split_ifs with h h'
      · refine absurd ?_ hz
        rw [← Fin.cons_self_tail z, h]
        exact congrArg _ (funext fun i => h' i.succ (Fin.succ_ne_zero i))
      all_goals simp
    · simp

/-- A row with one site. -/
theorem one_site (w : Fin 1 → Matrix (α × β) (α × β) R) (a a' : α) (y y' : β) :
    monodromyMatrix w (a', fun _ => y') (a, fun _ => y) = w 0 (a', y') (a, y) := by
  simp [monodromyMatrix_succ, monodromyMatrix_zero]

/-- A row with two sites: the auxiliary line crosses the site `0` first. -/
theorem two_sites (w : Fin 2 → Matrix (α × β) (α × β) R) (a a' : α) (x x' y y' : β) :
    monodromyMatrix w (a', ![x', y']) (a, ![x, y]) =
      ∑ b, w 1 (a', y') (b, y) * w 0 (b, x') (a, x) := by
  simp [monodromyMatrix_succ, monodromyMatrix_zero, Fin.tail]

/-- The permutation operator of the auxiliary space and a site. -/
def permutation [DecidableEq β] : Matrix (β × β) (β × β) R :=
  .of fun p p' => if p = p'.swap then 1 else 0

/-- With the permutation operator at every site the states are shifted by one place: the state in
which the auxiliary line enters stays at the site `0`, and the line leaves in the state of the last
site. -/
theorem shift [Fintype β] [DecidableEq β] : ∀ {k : ℕ} (a a' : β) (x x' : Fin k → β),
    monodromyMatrix (fun _ => permutation (R := R)) (a', x') (a, x) =
      if (Fin.snoc x' a' : Fin (k + 1) → β) = Fin.cons a x then 1 else 0
  | 0, a, a', x, x' => by
    rw [monodromyMatrix_zero]
    refine if_congr ?_ rfl rfl
    simp [funext_iff, Fin.forall_fin_one, Fin.snoc]
  | k + 1, a, a', x, x' => by
    rw [monodromyMatrix_succ]
    change ∑ b, monodromyMatrix (fun _ => permutation (R := R)) _ _ * _ = _
    simp only [shift]
    rw [sum_eq_single (x 0)]
    · have h : (Fin.snoc x' a' : Fin (k + 2) → β) = Fin.cons a x ↔
          x' 0 = a ∧ (Fin.snoc (Fin.tail x') a' : Fin (k + 1) → β) = x := by
        conv_lhs => rw [← Fin.cons_self_tail x', ← Fin.cons_snoc_eq_snoc_cons, Fin.cons_inj]
      simp only [permutation, Matrix.of_apply, Prod.swap_prod_mk, Prod.mk.injEq, true_and,
        Fin.cons_self_tail, h, ite_and, mul_ite, mul_one, mul_zero]
    · intro b _ hb
      simp [permutation, hb]
    · simp

/-- The transfer matrix: the trace of the monodromy matrix over the auxiliary space. -/
def transferMatrix (w : Fin k → Matrix (α × β) (α × β) R) : Matrix (Fin k → β) (Fin k → β) R :=
  .of fun x' x => ∑ a, monodromyMatrix w (a, x') (a, x)

/-- With the permutation operator at every site the transfer matrix is the cyclic shift. -/
theorem transferMatrix_permutation [Fintype β] [DecidableEq β] (x x' : Fin (k + 1) → β) :
    transferMatrix (fun _ : Fin (k + 1) => permutation (R := R)) x' x =
      if ∀ i, x' (i + 1) = x i then 1 else 0 := by
  have h : ∀ a, (Fin.snoc x' a : Fin (k + 2) → β) = Fin.cons a x ↔
      a = x' 0 ∧ ∀ i, x' (i + 1) = x i := by
    intro a
    rw [funext_iff, Fin.forall_fin_succ, Fin.forall_fin_succ' (P := fun i => x' (i + 1) = x i),
      Fin.forall_fin_succ']
    simp only [Fin.cons_zero, Fin.succ_last, Fin.snoc_last, Fin.last_add_one,
      Fin.succ_castSucc, Fin.snoc_castSucc, Fin.coeSucc_eq_succ]
    rw [← Fin.castSucc_zero, Fin.snoc_castSucc]
    constructor
    · rintro ⟨h0, h1, h2⟩
      exact ⟨h0.symm, h1, h0.trans h2⟩
    · rintro ⟨h0, h1, h2⟩
      exact ⟨h0.symm, h1, h0.trans h2⟩
  simp only [transferMatrix, Matrix.of_apply, shift, h, ite_and, sum_ite_eq', mem_univ, if_true]

/-- The relation `R₁₂ L₁ L'₂ = L'₂ L₁ R₁₂` of the L-operators `L` and `L'` of two models with the
R-matrix `S`, on two auxiliary spaces and the space of the sites. -/
def ExchangeRelation [Fintype β] (S : Matrix (α × α) (α × α) R)
    (L L' : Matrix (α × β) (α × β) R) : Prop :=
  ∀ a b a' b' y y', ∑ c, ∑ d, S (a', b') (c, d) * ∑ m, L (c, y') (a, m) * L' (d, m) (b, y) =
    ∑ c, ∑ d, (∑ m, L' (b', y') (d, m) * L (a', m) (c, y)) * S (c, d) (a, b)

/-- The relation for the L-operators of all sites gives it for the monodromy matrices. -/
theorem exchangeRelation [Fintype β] (S : Matrix (α × α) (α × α) R)
    (w w' : Fin k → Matrix (α × β) (α × β) R) (h : ∀ i, ExchangeRelation S (w i) (w' i)) :
    ExchangeRelation S (monodromyMatrix w) (monodromyMatrix w') := by
  intro a b a' b' x x'
  have key := sum_mul_monodromyMatrix (S.submatrix id Prod.swap)
    (fun i => MonodromyMatrix.stack (w' i) (w i))
    (fun i => MonodromyMatrix.stack (w i) (w' i)) (fun i q p y y' => by
      rw [Fintype.sum_prod_type_right, Fintype.sum_prod_type]
      exact h i q.2 q.1 p.1 p.2 y y') (b, a) (a', b') x x'
  rw [Fintype.sum_prod_type_right, Fintype.sum_prod_type] at key
  simp only [monodromyMatrix_stack] at key
  exact key

/-- If the R-matrix is invertible, the transfer matrices of the two models commute. -/
theorem transfer_comm [Fintype β] (S : (Matrix (α × α) (α × α) R)ˣ)
    (w w' : Fin k → Matrix (α × β) (α × β) R)
    (h : ∀ i, ExchangeRelation (S : Matrix (α × α) (α × α) R) (w i) (w' i)) :
    transferMatrix w * transferMatrix w' = transferMatrix w' * transferMatrix w := by
  ext x' x
  let A : Matrix (α × α) (α × α) R := .of fun p p' =>
    ∑ m, monodromyMatrix w (p.1, x') (p'.1, m) * monodromyMatrix w' (p.2, m) (p'.2, x)
  let B : Matrix (α × α) (α × α) R := .of fun p p' =>
    ∑ m, monodromyMatrix w' (p.2, x') (p'.2, m) * monodromyMatrix w (p.1, m) (p'.1, x)
  have hAB : (S : Matrix (α × α) (α × α) R) * A = B * S := by
    ext ⟨a', b'⟩ ⟨a, b⟩
    simp only [Matrix.mul_apply, Fintype.sum_prod_type]
    exact exchangeRelation S w w' h a b a' b' x x'
  have htr : A.trace = B.trace := by
    rw [← S.inv_mul_cancel_left A, hAB, Matrix.trace_mul_comm, S.mul_inv_cancel_right]
  simp only [Matrix.trace, Matrix.diag, A, B, Matrix.of_apply, Fintype.sum_prod_type] at htr
  simp only [Matrix.mul_apply, transferMatrix, Matrix.of_apply, sum_mul_sum]
  refine (sum_comm.trans (sum_congr rfl fun a _ => sum_comm)).trans (htr.trans ?_)
  refine (sum_congr rfl fun a _ => sum_comm).trans (sum_comm.trans (sum_congr rfl fun m _ => ?_))
  exact sum_comm

/-- The L-operator `u + P` of the Heisenberg chain of spins one half, with the spectral parameter
`u`; it is also the R-matrix of the chain. -/
def heisenberg (u : R) : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) R := u • 1 + permutation

/-- The L-operators of the Heisenberg chain satisfy the exchange relation, whose R-matrix depends on
the difference of the spectral parameters. -/
theorem exchangeRelation_heisenberg (u v : R) :
    ExchangeRelation (heisenberg (u - v)) (heisenberg u) (heisenberg v) := by
  intro a b a' b' y y'
  fin_cases a <;> fin_cases b <;> fin_cases a' <;> fin_cases b' <;> fin_cases y <;>
    fin_cases y' <;> simp [heisenberg, permutation, Fin.sum_univ_two, Matrix.one_apply] <;> ring

/-- The product of two R-matrices of the Heisenberg chain with opposite parameters. -/
theorem heisenberg_mul_neg (u : R) : heisenberg u * heisenberg (-u) = (1 - u ^ 2) • 1 := by
  have h : (permutation * permutation : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) R) = 1 := by
    ext p p'
    simp only [permutation, Matrix.mul_apply, Matrix.of_apply, Matrix.one_apply, ite_mul, one_mul,
      zero_mul]
    rw [sum_eq_single p.swap (fun c _ hc => if_neg fun h => hc (by rw [h, Prod.swap_swap]))
      (by simp)]
    simp
  simp only [heisenberg, add_mul, mul_add, smul_mul_assoc, mul_smul_comm, one_mul, mul_one, h]
  module

/-- The transfer matrices of the Heisenberg chain commute. -/
theorem spin_chain (u v : R) (h : IsUnit (1 - (u - v) ^ 2)) :
    transferMatrix (fun _ : Fin k => heisenberg u) * transferMatrix (fun _ => heisenberg v) =
      transferMatrix (fun _ => heisenberg v) * transferMatrix (fun _ => heisenberg u) := by
  obtain ⟨d, hd⟩ := h
  let S : (Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) R)ˣ :=
    ⟨heisenberg (u - v), ((d⁻¹ : Rˣ) : R) • heisenberg (-(u - v)), by
      rw [mul_smul_comm, heisenberg_mul_neg, ← hd, smul_smul, Units.inv_mul, one_smul], by
      have := heisenberg_mul_neg (-(u - v))
      rw [neg_neg, neg_sq, ← hd] at this
      rw [smul_mul_assoc, this, smul_smul, Units.inv_mul, one_smul]⟩
  exact transfer_comm S _ _ fun _ => exchangeRelation_heisenberg u v

/-- The L-operators of a row of two sites without states: the auxiliary line can go from `0` to `1`
at the site `0`, with the weight `2`, and from `1` to `2` at the site `1`, with the weight `3`. -/
def ladder (i : Fin 2) : Matrix (Fin 3 × Unit) (Fin 3 × Unit) ℤ :=
  .of fun p p' => if p'.1 = i.castSucc ∧ p.1 = i.succ then i + 2 else 0

/-- The line goes from `0` to `2`, and not back. -/
theorem order : monodromyMatrix ladder (2, fun _ => ()) (0, fun _ => ()) = 6 ∧
    monodromyMatrix ladder (0, fun _ => ()) (2, fun _ => ()) = 0 := by
  decide

end Published3.MonodromyMatrixSanity
