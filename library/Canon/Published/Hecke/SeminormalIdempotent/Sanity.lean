import Canon.Hecke.MarkovTrace
import Canon.Published.Hecke.JucysMurphy.Sanity
import Canon.Published.Hecke.QuantumInteger.Sanity
import Canon.Published.Hecke.SeminormalIdempotent
import Canon.Published.Hecke.SeminormalRepresentation.Sanity
import Canon.Published.Young.TableauOfSize.Sanity
import Mathlib

/-!
# Tests for the seminormal idempotents

* On one strand the idempotent is `1`. On two strands the idempotents of the row and of the column
  are `(T_0 + 1) / (q + 1)` and `(q - T_0) / (1 + q)`, the projections to the two eigenspaces of the
  generator.
* A standard Young tableau is determined by the contents of its cells.
* In the seminormal representations of all shapes the idempotent of a tableau `t` is the projection to
  the basis vector of `t`.
-/

namespace Published.Hecke

namespace SeminormalIdempotentSanity

open HeckeAlgebraB JucysMurphySanity Hecke.Sanity Young Young.TableauOfSizeSanity

variable {K : Type*} [Field K] (q : K) [Invertible q] {n : ℕ}

/-- Value. The projection of the first strand to the content `0` is `1`. -/
theorem contentProjection_zero_zero : contentProjection q (0 : Fin (n + 1)) 0 = 1 := by
  simp [contentProjection]

/-- The quantum integer of `-1`. -/
theorem quantumInteger_neg_one : quantumInteger q (-1) = -q⁻¹ := by
  rw [quantumInteger_neg (Invertible.ne_zero q), (quantumInteger_small q).2.1, zpow_neg_one, mul_one]

/-- Value. The projection of the second strand to the content `1` is `(T_0 + 1) / (q + 1)`. -/
theorem contentProjection_one_one (hq : q + 1 ≠ 0) :
    contentProjection q (1 : Fin (n + 2)) 1 =
      (q + 1)⁻¹ • (T (q - 1) q (n := n + 2) (0 : Fin (n + 1)) + 1) := by
  have hs : (Finset.Icc (-((1 : Fin (n + 2)) : ℤ)) (1 : Fin (n + 2))).erase 1 = {-1, 0} := rfl
  have h0 := Invertible.ne_zero q
  have h1 : 1 - -q⁻¹ = (q + 1) / q := by field_simp; ring
  have hx := T_mul_self (n := n + 2) (q - 1) q (0 : Fin (n + 1))
  rw [Algebra.algebraMap_eq_smul_one] at hx
  rw [contentProjection, Lagrange.basis, hs, Finset.prod_pair (by decide)]
  simp only [Lagrange.basisDivisor, quantumInteger_neg_one, (quantumInteger_small q).1,
    (quantumInteger_small q).2.1, map_mul, map_sub, Polynomial.aeval_C, h1,
    Polynomial.aeval_X, jucysMurphy_one, Algebra.algebraMap_eq_smul_one, invOf_eq_inv,
    smul_mul_assoc, one_mul, sub_zero, inv_one, one_smul, zero_smul, sub_mul, mul_smul_comm, hx]
  match_scalars
  all_goals field_simp
  all_goals ring

/-- Value. The projection of the second strand to the content `-1` is the idempotent generator
`(q - T_0) / (1 + q)`. -/
theorem contentProjection_one_neg_one (hq : q + 1 ≠ 0) :
    contentProjection q (1 : Fin (n + 2)) (-1) = idem q (n := n + 2) (0 : Fin (n + 1)) := by
  have hs : (Finset.Icc (-((1 : Fin (n + 2)) : ℤ)) (1 : Fin (n + 2))).erase (-1) = {0, 1} := rfl
  have h0 := Invertible.ne_zero q
  have h1 : -q⁻¹ - 1 = -(q + 1) / q := by field_simp; ring
  have h2 : 1 + q ≠ 0 := by rwa [add_comm]
  have hx := T_mul_self (n := n + 2) (q - 1) q (0 : Fin (n + 1))
  rw [Algebra.algebraMap_eq_smul_one] at hx
  rw [contentProjection, Lagrange.basis, hs, Finset.prod_pair (by decide), idem]
  simp only [Lagrange.basisDivisor, quantumInteger_neg_one, (quantumInteger_small q).1,
    (quantumInteger_small q).2.1, map_mul, map_sub, Polynomial.aeval_C, h1,
    Polynomial.aeval_X, jucysMurphy_one, Algebra.algebraMap_eq_smul_one, invOf_eq_inv,
    smul_mul_assoc, one_mul, one_smul, sub_zero, zero_smul, smul_zero, mul_sub, mul_smul_comm, hx,
    mul_one]
  match_scalars <;> field_simp <;> ring

/-- The cell with the number `0` is the corner of the diagram. -/
theorem cell_zero (t : TableauOfSize (n + 1)) : cell t 0 = (0, 0) := by
  have h : IsPath (cell t) := range_cell.subset ⟨t, rfl⟩
  exact Prod.ext (Nat.le_zero.1 (h.le 0).1) (Nat.le_zero.1 (h.le 0).2)

/-- The idempotent of the tableau with two cells in one row is `(T_0 + 1) / (q + 1)`. -/
theorem seminormalIdempotent_row (hq : q + 1 ≠ 0) (t : TableauOfSize 2) (ht : cell t 1 = (0, 1)) :
    seminormalIdempotent q t = (q + 1)⁻¹ • (T (q - 1) q (n := 2) (0 : Fin 1) + 1) := by
  have h0 : (t.filling.1.symm 0).1 = (0, 0) := cell_zero t
  have h1 : (t.filling.1.symm 1).1 = (0, 1) := ht
  rw [seminormalIdempotent, List.ofFn_succ, List.ofFn_succ, List.ofFn_zero]
  simp only [List.prod_cons, List.prod_nil, mul_one, Fin.succ_zero_eq_one, h0, h1]
  rw [show content (0, 0) = 0 from rfl, contentProjection_zero_zero, one_mul]
  exact contentProjection_one_one q hq

/-- Value. The idempotent of the tableau with two cells in one column is the idempotent generator
`(q - T_0) / (1 + q)`. -/
theorem seminormalIdempotent_column (hq : q + 1 ≠ 0) (t : TableauOfSize 2)
    (ht : cell t 1 = (1, 0)) : seminormalIdempotent q t = idem q (n := 2) (0 : Fin 1) := by
  have h0 : (t.filling.1.symm 0).1 = (0, 0) := cell_zero t
  have h1 : (t.filling.1.symm 1).1 = (1, 0) := ht
  rw [seminormalIdempotent, List.ofFn_succ, List.ofFn_succ, List.ofFn_zero]
  simp only [List.prod_cons, List.prod_nil, mul_one, Fin.succ_zero_eq_one, h0, h1]
  rw [show content (0, 0) = 0 from rfl, contentProjection_zero_zero, one_mul]
  exact contentProjection_one_neg_one q hq

/-- Value. The idempotent of the tableau with one cell is `1`. -/
theorem seminormalIdempotent_one (t : TableauOfSize 1) : seminormalIdempotent q t = 1 := by
  have h0 : (t.filling.1.symm 0).1 = (0, 0) := cell_zero t
  rw [seminormalIdempotent, List.ofFn_succ, List.ofFn_zero, List.prod_singleton, h0]
  exact contentProjection_zero_zero q

/-- Value. For `q = 2` the two projections of the second strand act as `0` and `1` where the
generator acts as `-1`. -/
theorem map_contentProjection_two_strands [Invertible (2 : ℚ)]
    (f : HeckeAlgebraB ℚ (2 - 1) 2 2 →ₐ[ℚ] ℚ) (hf : f (T (2 - 1) 2 (0 : Fin 1)) = -1) :
    f (contentProjection 2 1 1) = 0 ∧ f (contentProjection 2 1 (-1)) = 1 := by
  constructor
  · have h := congrArg f (contentProjection_one_one (n := 0) (2 : ℚ) (by norm_num))
    rw [map_smul, map_add, hf, map_one] at h
    exact h.trans (by norm_num)
  · have h := congrArg f (contentProjection_one_neg_one (n := 0) (2 : ℚ) (by norm_num))
    rw [idem, map_smul, map_sub, map_smul, hf, map_one] at h
    exact h.trans (by norm_num)

/-- Value. For `q = 2` the idempotent of the tableau with two cells in one row acts as `0` where the
generator acts as `-1`. -/
theorem map_seminormalIdempotent_two_strands [Invertible (2 : ℚ)]
    (f : HeckeAlgebraB ℚ (2 - 1) 2 2 →ₐ[ℚ] ℚ) (hf : f (T (2 - 1) 2 (0 : Fin 1)) = -1)
    (t : TableauOfSize 2) (ht : (t.filling.1.symm 1).1 = (0, 1)) :
    f (seminormalIdempotent 2 t) = 0 := by
  have h := congrArg f (seminormalIdempotent_row (2 : ℚ) (by norm_num) t ht)
  rw [map_smul, map_add, hf, map_one] at h
  exact h.trans (by norm_num)

/-- A standard Young tableau is determined by the list of the contents of its cells. -/
theorem content_cell_injective :
    Function.Injective fun (t : TableauOfSize n) k => content (cell t k) := by
  intro t u h
  refine cell_injective (funext fun k => ?_)
  have key (t u : TableauOfSize n) (k : Fin n) (h : content (cell t k) = content (cell u k))
      (ih : ∀ j < k, cell t j = cell u j) (hlt : (cell t k).1 < (cell u k).1) : False := by
    have ht : IsPath (cell t) := range_cell.subset ⟨t, rfl⟩
    have hu : IsPath (cell u) := range_cell.subset ⟨u, rfl⟩
    obtain ⟨j, hj, e⟩ := hu.2 k (cell t k) ⟨hlt.le, by simp only [content] at h; omega⟩
    have hjk : j < k := hj.lt_of_ne fun hjk => hlt.ne (by rw [← e, hjk])
    exact hjk.ne (ht.1 ((ih j hjk).trans e))
  induction k using WellFoundedLT.induction with
  | _ k ih =>
    have hk := congrFun h k
    rcases lt_trichotomy (cell t k).1 (cell u k).1 with hlt | he | hlt
    · exact (key t u k hk ih hlt).elim
    · exact Prod.ext he (by simp only [content] at hk; omega)
    · exact (key u t k hk.symm (fun j hj => (ih j hj).symm) hlt).elim

/-! ### The action on the seminormal representations -/

/-- The Jucys–Murphy element `L_k` multiplies the vector of a standard Young tableau, in the
seminormal representation of its shape, by the quantum integer of the content of the cell with the
number `k`. -/
theorem seminormalRepresentation_jucysMurphy (hq : IsGeneric q) (u : TableauOfSize n) (k : Fin n) :
    seminormalRepresentation (s := 1) hq (by simp) (by simp) u.shape.cells
        u.shape.isLowerSet.ordConnected n (jucysMurphy (q - 1) q k) (Finsupp.single u.filling 1) =
      quantumInteger q (content (cell u k)) • Finsupp.single u.filling 1 := by
  have h := SeminormalSanity.jucysMurphy_eigenvalue (m := n) hq u.shape
    (fun k => if hk : k < n then jucysMurphy (q - 1) q ⟨k, hk⟩ else 0) ?_ ?_ u.filling k
  · simp only [k.2, dite_true] at h
    exact h
  · cases n with
    | zero => rfl
    | succ n => exact jucysMurphy_zero (q - 1) q
  · intro i
    cases n with
    | zero => exact i.elim0
    | succ n =>
      have := jucysMurphy_succ (q - 1) q (show Fin n from i)
      have h1 : i.1 + 1 < n + 1 := Nat.succ_lt_succ i.2
      simp only [h1, (Nat.lt_succ_self _).trans h1, dite_true]
      rw [← invOf_eq_inv]
      exact this

omit [Invertible q] in
/-- The quantum integers for a generic parameter are distinct. -/
theorem quantumInteger_injective (hq : IsGeneric q) : Function.Injective (quantumInteger q) := by
  intro c d h
  by_contra hne
  have := quantumInteger_add hq.1 d (c - d)
  rw [add_sub_cancel, h, left_eq_add, mul_eq_zero] at this
  exact this.elim (zpow_ne_zero _ hq.1) (hq.2 _ (sub_ne_zero.2 hne))

/-- The content of the cell with the number `k` is at most `k` in absolute value. -/
theorem content_cell_mem (u : TableauOfSize n) (k : Fin n) :
    content (cell u k) ∈ Finset.Icc (-k : ℤ) k := by
  have h : IsPath (cell u) := range_cell.subset ⟨u, rfl⟩
  have := h.le k
  simp only [content, Finset.mem_Icc]
  omega

/-- The projection to the eigenspace of `L_k` for the quantum integer `[c]_q` fixes the vector of a
standard Young tableau if the cell with the number `k` has the content `c`, and annihilates it
otherwise. -/
theorem seminormalRepresentation_contentProjection (hq : IsGeneric q) (u : TableauOfSize n)
    (k : Fin n) {c : ℤ} (hc : c ∈ Finset.Icc (-k : ℤ) k) :
    seminormalRepresentation (s := 1) hq (by simp) (by simp) u.shape.cells
        u.shape.isLowerSet.ordConnected n (contentProjection q k c) (Finsupp.single u.filling 1) =
      (if c = content (cell u k) then (1 : K) else 0) • Finsupp.single u.filling 1 := by
  rw [contentProjection, ← Polynomial.aeval_algHom_apply, Module.End.aeval_apply_of_hasEigenvector
    (Module.End.hasEigenvector_iff.2 ⟨Module.End.mem_eigenspace_iff.2
      (seminormalRepresentation_jucysMurphy q hq u k), by simp⟩)]
  congr 1
  split_ifs with h
  · rw [← h]
    exact Lagrange.eval_basis_self (quantumInteger_injective q hq).injOn hc
  · exact Lagrange.eval_basis_of_ne h (content_cell_mem u k)

/-- The seminormal idempotent of a standard Young tableau `t` is the projection to the vector of
`t`: it fixes this vector, and annihilates the vectors of all other tableaux of all shapes. -/
theorem seminormalRepresentation_seminormalIdempotent (hq : IsGeneric q) (t u : TableauOfSize n)
    [Decidable (t = u)] :
    seminormalRepresentation (s := 1) hq (by simp) (by simp) u.shape.cells
        u.shape.isLowerSet.ordConnected n (seminormalIdempotent q t) (Finsupp.single u.filling 1) =
      if t = u then Finsupp.single u.filling 1 else 0 := by
  have key (l : List (Fin n)) : seminormalRepresentation (s := 1) hq (by simp) (by simp)
      u.shape.cells u.shape.isLowerSet.ordConnected n
        (l.map fun k => contentProjection q k (content (cell t k))).prod
          (Finsupp.single u.filling 1) =
      (if ∀ k ∈ l, content (cell t k) = content (cell u k) then (1 : K) else 0) •
        Finsupp.single u.filling 1 := by
    induction l with
    | nil => simp
    | cons k l ih =>
      rw [List.map_cons, List.prod_cons, map_mul, Module.End.mul_apply, ih, map_smul,
        seminormalRepresentation_contentProjection q hq u k (content_cell_mem t k), smul_smul]
      congr 1
      simp only [List.forall_mem_cons, ← ite_and, mul_ite, mul_one, mul_zero]
  have h := key (List.finRange n)
  rw [← List.ofFn_eq_map] at h
  refine h.trans ?_
  have : (∀ k ∈ List.finRange n, content (cell t k) = content (cell u k)) ↔ t = u := by
    simpa [funext_iff] using content_cell_injective.eq_iff (a := t) (b := u)
  simp only [this, ite_smul, one_smul, zero_smul]

end SeminormalIdempotentSanity

end Published.Hecke
