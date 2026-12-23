import Canon.RingTheory.NilHecke.Schubert.Calculus

noncomputable section

open Equiv MvPolynomial

namespace MvPolynomial.Schubert

variable (R : Type*) [CommRing R] [IsDomain R] (n : ℕ)

/-- The word `[k - 1, …, 1, 0]` (letters `≥ n` dropped, so it is `[k - 1, …, 0]` for `k ≤ n`). -/
def downWord : ℕ → List (Fin n)
  | 0 => []
  | k + 1 => if h : k < n then ⟨k, h⟩ :: downWord k else downWord k

/-- The word `down 1 ++ down 2 ++ ⋯ ++ down k`; at `k = n` a word of `Fin.revPerm`. -/
def topWord : ℕ → List (Fin n)
  | 0 => []
  | k + 1 => topWord k ++ downWord n (k + 1)

/-- `down (k + 1) = k :: down k` for `k < n`. -/
theorem downWord_succ (k : ℕ) (h : k < n) : downWord n (k + 1) = ⟨k, h⟩ :: downWord n k := by
  rw [downWord, dif_pos h]

/-- The product of `down k`: the cycle `0 ↦ k`, `j ↦ j - 1` for `1 ≤ j ≤ k`, identity above. -/
theorem downWord_prod_apply (k : ℕ) (hk : k ≤ n) (j : Fin (n + 1)) :
    ((((downWord n k).map (Perm.coxeterGen n)).prod j : Fin (n + 1)) : ℕ) =
      if (j : ℕ) = 0 then k else if (j : ℕ) ≤ k then j - 1 else j := by
  induction k with
  | zero =>
    rw [downWord, List.map_nil, List.prod_nil, Perm.one_apply]
    split_ifs with h0 h1 <;> omega
  | succ k ih =>
    rw [downWord_succ n k (by omega), List.map_cons, List.prod_cons, Perm.mul_apply]
    have ih' := ih (by omega)
    rw [Perm.coxeterGen, swap_apply_def]
    split_ifs at ih' ⊢ <;>
      simp only [Fin.ext_iff, Fin.val_castSucc, Fin.val_succ] at * <;> omega

/-- The product of `topWord k`: the reversal of `0, …, k`, identity above `k`. -/
theorem topWord_prod_apply (k : ℕ) (hk : k ≤ n) (j : Fin (n + 1)) :
    ((((topWord n k).map (Perm.coxeterGen n)).prod j : Fin (n + 1)) : ℕ) =
      if (j : ℕ) ≤ k then k - j else j := by
  induction k generalizing j with
  | zero =>
    rw [topWord, List.map_nil, List.prod_nil, Perm.one_apply]
    split_ifs with h0 <;> omega
  | succ k ih =>
    rw [topWord, List.map_append, List.prod_append, Perm.mul_apply, ih (by omega)]
    have hd := downWord_prod_apply n (k + 1) hk j
    split_ifs at hd ⊢ <;> omega

/-- The word `topWord n n` has product `Fin.revPerm`. -/
theorem topWord_prod : ((topWord n n).map (Perm.coxeterGen n)).prod = Fin.revPerm := by
  refine Equiv.ext fun j => Fin.ext ?_
  rw [topWord_prod_apply n n le_rfl j, Fin.revPerm_apply, Fin.val_rev, if_pos (by omega)]
  omega

/-- `∂ᵢ(Xᵢ^(m+1) X_{i+1}^m g) = Xᵢ^m X_{i+1}^m g` for `g` fixed by `sᵢ`. -/
theorem divDiff_pow_mul (i : Fin n) (m : ℕ) (g : MvPolynomial (Fin (n + 1)) R)
    (hg : rename (Perm.coxeterGen n i) g = g) :
    divDiff R i (X i.castSucc ^ (m + 1) * X i.succ ^ m * g) =
      X i.castSucc ^ m * X i.succ ^ m * g := by
  refine divDiff_eq R n i _ _ ?_
  rw [map_mul, map_mul, map_pow, map_pow, rename_X, rename_X, hg, Perm.coxeterGen,
    swap_apply_left, swap_apply_right]
  ring

omit [IsDomain R] in
/-- A monomial split at two distinct variables `a`, `b`. -/
theorem prod_X_pow_split (a b : Fin (n + 1)) (hab : a ≠ b) (e : Fin (n + 1) → ℕ) :
    ∏ j, (X j : MvPolynomial (Fin (n + 1)) R) ^ e j =
      X a ^ e a * X b ^ e b * ∏ j, X j ^ (if j = a ∨ j = b then 0 else e j) := by
  have hb : b ∈ Finset.univ.erase a := Finset.mem_erase.2 ⟨hab.symm, Finset.mem_univ b⟩
  have hb' : ∀ f : Fin (n + 1) → MvPolynomial (Fin (n + 1)) R,
      ∏ j, f j = f a * (f b * ∏ j ∈ (Finset.univ.erase a).erase b, f j) := fun f => by
    rw [Finset.mul_prod_erase _ f hb, Finset.mul_prod_erase _ f (Finset.mem_univ a)]
  rw [hb' (fun j => X j ^ e j), hb' (fun j => X j ^ (if j = a ∨ j = b then 0 else e j)),
    if_pos (Or.inl rfl), if_pos (Or.inr rfl), pow_zero, pow_zero, one_mul, one_mul, mul_assoc]
  congr 2
  refine Finset.prod_congr rfl fun j hj => ?_
  obtain ⟨hjb, hj'⟩ := Finset.mem_erase.1 hj
  rw [if_neg (not_or.2 ⟨(Finset.mem_erase.1 hj').1, hjb⟩)]

omit [IsDomain R] in
/-- The part of a monomial off the variables `i`, `i + 1` is fixed by `sᵢ`. -/
theorem rename_prod_X_pow_off (i : Fin n) (e : Fin (n + 1) → ℕ) :
    rename (Perm.coxeterGen n i) (∏ j, (X j : MvPolynomial (Fin (n + 1)) R) ^
        (if j = i.castSucc ∨ j = i.succ then 0 else e j)) =
      ∏ j, X j ^ (if j = i.castSucc ∨ j = i.succ then 0 else e j) := by
  rw [map_prod]
  refine Finset.prod_congr rfl fun j _ => ?_
  rw [map_pow, rename_X]
  by_cases h : j = i.castSucc ∨ j = i.succ
  · rw [if_pos h, pow_zero, pow_zero]
  · rw [if_neg h, Perm.coxeterGen, swap_apply_of_ne_of_ne (not_or.1 h).1 (not_or.1 h).2]

/-- `∂ᵢ` on a monomial whose exponent at `i` is one more than at `i + 1`: that exponent drops
by one. -/
theorem divDiff_prod_X_pow (i : Fin n) (e e' : Fin (n + 1) → ℕ)
    (h1 : e i.castSucc = e i.succ + 1) (h2 : e' i.castSucc = e i.succ)
    (h3 : e' i.succ = e i.succ) (h4 : ∀ j, j ≠ i.castSucc → j ≠ i.succ → e' j = e j) :
    divDiff R i (∏ j, (X j : MvPolynomial (Fin (n + 1)) R) ^ e j) = ∏ j, X j ^ e' j := by
  have hab : i.castSucc ≠ i.succ :=
    Fin.ne_of_val_ne (by rw [Fin.val_castSucc, Fin.val_succ]; omega)
  have hg : (∏ j, (X j : MvPolynomial (Fin (n + 1)) R) ^
      (if j = i.castSucc ∨ j = i.succ then 0 else e' j)) =
      ∏ j, X j ^ (if j = i.castSucc ∨ j = i.succ then 0 else e j) := by
    refine Finset.prod_congr rfl fun j _ => ?_
    by_cases h : j = i.castSucc ∨ j = i.succ
    · rw [if_pos h, if_pos h]
    · rw [if_neg h, if_neg h, h4 j (not_or.1 h).1 (not_or.1 h).2]
  rw [prod_X_pow_split R n _ _ hab e, prod_X_pow_split R n _ _ hab e', hg, h1, h2, h3]
  exact divDiff_pow_mul R n i _ _ (rename_prod_X_pow_off R n i e)

/-- The monomial `∏ⱼ Xⱼ^(k - j - [j < i])`: `x^δ` at `k = n`, `i = 0`; the state after the
first `i` letters of `down k`. -/
def stairMono (k i : ℕ) : MvPolynomial (Fin (n + 1)) R :=
  ∏ j : Fin (n + 1), X j ^ (k - (j : ℕ) - if (j : ℕ) < i then 1 else 0)

/-- One letter of `down k`: `∂ᵢ` carries `stairMono k i` to `stairMono k (i + 1)` (`i < k`). -/
theorem divDiff_stairMono (k : ℕ) (i : Fin n) (hk : (i : ℕ) < k) :
    divDiff R i (stairMono R n k i) = stairMono R n k (i + 1) := by
  refine divDiff_prod_X_pow R n i _ _ ?_ ?_ ?_ ?_
  · simp only [Fin.val_castSucc, Fin.val_succ]
    split_ifs <;> omega
  · simp only [Fin.val_castSucc, Fin.val_succ]
    split_ifs <;> omega
  · simp only [Fin.val_succ]
    split_ifs <;> omega
  · intro j h1 h2
    have h1' : (j : ℕ) ≠ i := fun h => h1 (Fin.ext (by rw [h, Fin.val_castSucc]))
    have h2' : (j : ℕ) ≠ i + 1 := fun h => h2 (Fin.ext (by rw [h, Fin.val_succ]))
    split_ifs <;> omega

/-- The whole of `down k`: `stairMono k 0 ↦ stairMono k i` after its last `i` letters. -/
theorem downWord_stairMono (k i : ℕ) (hi : i ≤ k) (hk : k ≤ n) :
    ((downWord n i).map (divDiff R)).prod (stairMono R n k 0) = stairMono R n k i := by
  induction i with
  | zero => rw [downWord, List.map_nil, List.prod_nil, Module.End.one_apply]
  | succ i ih =>
    rw [downWord_succ n i (by omega), List.map_cons, List.prod_cons, Module.End.mul_apply,
      ih (by omega)]
    exact divDiff_stairMono R n k ⟨i, by omega⟩ hi

omit [IsDomain R] in
/-- `stairMono (k + 1) (k + 1) = stairMono k 0`. -/
theorem stairMono_succ (k : ℕ) : stairMono R n (k + 1) (k + 1) = stairMono R n k 0 := by
  refine Finset.prod_congr rfl fun j _ => ?_
  congr 1
  split_ifs <;> omega

omit [IsDomain R] in
/-- `stairMono 0 0 = 1`. -/
theorem stairMono_zero : stairMono R n 0 0 = 1 := by
  refine Finset.prod_eq_one fun j _ => ?_
  rw [Nat.zero_sub, Nat.zero_sub, pow_zero]

omit [IsDomain R] in
/-- `stairMono n 0 = x^δ`. -/
theorem stairMono_stair : stairMono R n n 0 = stair R n := by
  refine Finset.prod_congr rfl fun j _ => ?_
  rw [if_neg (Nat.not_lt_zero _), Nat.sub_zero]

/-- The `∂`-product of `topWord k` sends `stairMono k 0` to `1`. -/
theorem topWord_stairMono (k : ℕ) (hk : k ≤ n) :
    ((topWord n k).map (divDiff R)).prod (stairMono R n k 0) = 1 := by
  induction k with
  | zero => rw [topWord, List.map_nil, List.prod_nil, Module.End.one_apply, stairMono_zero]
  | succ k ih =>
    rw [topWord, List.map_append, List.prod_append, Module.End.mul_apply,
      downWord_stairMono R n (k + 1) (k + 1) le_rfl hk, stairMono_succ]
    exact ih (by omega)

/-- The `∂`-product of `topWord n n` sends `x^δ` to `1`. -/
theorem topWord_stair : ((topWord n n).map (divDiff R)).prod (stair R n) = 1 := by
  rw [← stairMono_stair]
  exact topWord_stairMono R n n le_rfl

/-- B2 (`HTop`) from B0 (`HWord`) and A3 (`HLongest`; only `w₀ = revPerm` is used). -/
theorem hTop (hW : HWord R n) (hL : HLongest n) : HTop R n := by
  have h := topWord_stair R n
  rw [hW, topWord_prod] at h
  split_ifs at h
  · rw [HTop, hL.1]
    exact h
  · exact absurd h.symm one_ne_zero

/-- The field `top` of `Leaves` from the fields `genMul`, `longest`, `desc2`,
`desc3`, `stepWord` (with `hWordSpec`, proved). -/
theorem hTop_of_fields (hG : HGenMul n) (hL : HLongest n) (h2 : HDesc2 n) (h3 : HDesc3 n)
    (hS : StepWord R n) : HTop R n :=
  hTop R n (hS (hWordSpec n) hG h2 h3) hL

end MvPolynomial.Schubert
