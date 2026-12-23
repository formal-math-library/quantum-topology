/-
Tests of the types of standard subsets with invariant -2 and -1.
-/
import Canon.Published3.Lisca.DualStrings.Sanity
import Canon.Published3.Lisca.StandardTypes
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.IntervalCases

/-!
# The standard subsets with invariant `-2` and `-1`, tested

Each of the five types has a member for the parameters `s = 1` and `t = 2`, and the number of
vectors and the invariant `I(S)` are as stated.  The two types with `I(S) = -2` agree for `s = 0`,
and so do the first two types with `I(S) = -1`.  The two types with `I(S) = -2` are not all: dual
strings give further standard subsets, the smallest with a new string having six vectors.
-/

namespace Published3.Lisca.StandardTypesSanity

variable {n : ℕ}

/-- A subset of the first type with `I(S) = -2`, with the string `(2, 2, 3, 3, 4, 3, 2)`. -/
theorem isMinusTwoType_first : IsMinusTwoType 0 1 2
    ![![1, 1, 0, 0, 0, 0, 0], ![-1, 0, 1, 0, 0, 0, 0], ![0, 0, -1, 1, 1, 0, 0],
      ![0, 0, 0, -1, 0, 1, 1], ![1, -1, 1, 1, 0, 0, 0], ![0, 0, 0, -1, 1, -1, 0],
      ![0, 0, 0, 0, 0, 1, -1]] :=
  ⟨⟨by decide, by decide, by decide⟩, by decide⟩

/-- A subset of the second type with `I(S) = -2`, with the string `(2, 2, 4, 2, 4, 3, 2)`. -/
theorem isMinusTwoType_second : IsMinusTwoType 1 1 2
    ![![1, 1, 0, 0, 0, 0, 0], ![-1, 0, 1, 0, 0, 0, 0], ![0, 0, -1, 1, 1, 1, 0],
      ![0, 0, 0, -1, 0, 0, 1], ![1, -1, 1, 1, 0, 0, 0], ![0, 0, 0, -1, 0, 1, -1],
      ![0, 0, 0, 0, 1, -1, 0]] :=
  ⟨⟨by decide, by decide, by decide⟩, by decide⟩

/-- A subset of the first type with `I(S) = -1`, with the string `(4, 3, 3, 2, 2, 4, 2)`. -/
theorem isMinusOneType_first : IsMinusOneType 0 1 2
    ![![1, 1, 1, 1, 0, 0, 0], ![-1, 0, 0, 0, 1, 1, 0], ![1, -1, 0, 0, 0, 0, 1],
      ![0, 1, -1, 0, 0, 0, 0], ![0, 0, 1, -1, 0, 0, 0], ![-1, 0, 0, 1, -1, 0, 1],
      ![0, 0, 0, 0, 1, -1, 0]] :=
  ⟨⟨by decide, by decide, by decide⟩, by decide⟩

/-- A subset of the second type with `I(S) = -1`, with the string `(4, 2, 4, 2, 2, 4, 2)`. -/
theorem isMinusOneType_second : IsMinusOneType 1 1 2
    ![![1, 1, 1, 1, 0, 0, 0], ![-1, 0, 0, 0, 1, 0, 0], ![1, -1, 0, 0, 0, 1, 1],
      ![0, 1, -1, 0, 0, 0, 0], ![0, 0, 1, -1, 0, 0, 0], ![-1, 0, 0, 1, -1, 0, 1],
      ![0, 0, 0, 0, 0, 1, -1]] :=
  ⟨⟨by decide, by decide, by decide⟩, by decide⟩

/-- A subset of the third type with `I(S) = -1`, with the string `(5, 2, 4, 3, 2, 2, 3, 2)`. -/
theorem isMinusOneType_third : IsMinusOneType 2 1 2
    ![![1, 1, 1, 1, 1, 0, 0, 0], ![-1, 0, 0, 0, 0, 1, 0, 0], ![1, -1, 0, 0, 0, 0, 1, 1],
      ![-1, 0, 0, 0, 1, -1, 0, 0], ![0, 0, 0, 1, -1, 0, 0, 0], ![0, 0, 1, -1, 0, 0, 0, 0],
      ![0, 1, -1, 0, 0, 0, 0, 1], ![0, 0, 0, 0, 0, 0, 1, -1]] :=
  ⟨⟨by decide, by decide, by decide⟩, by decide⟩

/-- In the standard subset `e₁ - e₂`, `e₂ - e₃`, `-e₂ - e₁` of `𝐃³` the basis vector `e₁` occurs in
the first and third vector, `e₂` in all of them and `e₃` in the second. -/
theorem support_three : support ![![1, -1, 0], ![0, 1, -1], ![-1, -1, 0]] 0 = {1, 3} ∧
    support ![![1, -1, 0], ![0, 1, -1], ![-1, -1, 0]] 1 = {1, 2, 3} ∧
    support ![![1, -1, 0], ![0, 1, -1], ![-1, -1, 0]] 2 = {2} := by
  decide

/-- In the subset of the first type with `I(S) = -2` above three basis vectors occur in exactly two
vectors: in the first and fifth, the third and sixth, and the fourth and seventh. -/
theorem support_first : ((Finset.univ.image (support
    ![![1, 1, 0, 0, 0, 0, 0], ![-1, 0, 1, 0, 0, 0, 0], ![0, 0, -1, 1, 1, 0, 0],
      ![0, 0, 0, -1, 0, 1, 1], ![1, -1, 1, 1, 0, 0, 0], ![0, 0, 0, -1, 1, -1, 0],
      ![0, 0, 0, 0, 0, 1, -1]])).filter fun E => E.card = 2) =
    {{1, 5}, {3, 6}, {4, 7}} := by
  decide

/-- The invariant `I(S)` can be read off the string. -/
theorem excess_eq_sum_string (v : Fin n → Fin n → ℤ) : excess v = (string v).sum - 3 * n := by
  rw [excess, string, List.sum_ofFn, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul, mul_comm]

/-- A subset of one of the first two types consists of `s + t + 4` vectors, and its invariant is
`-2`. -/
theorem excess_of_isMinusTwoType {k : Fin 2} {s t : ℕ} {v : Fin n → Fin n → ℤ}
    (h : IsMinusTwoType k s t v) : n = s + t + 4 ∧ excess v = -2 := by
  obtain ⟨-, h1⟩ := h
  have hn := congrArg List.length h1
  rw [string, List.length_ofFn] at hn
  rw [excess_eq_sum_string, h1]
  fin_cases k <;> simp at hn ⊢ <;> omega

/-- A subset of one of the last three types consists of `s + t + 4` vectors, or of `s + t + 5` for
the third type, and its invariant is `-1`. -/
theorem excess_of_isMinusOneType {k : Fin 3} {s t : ℕ} {v : Fin n → Fin n → ℤ}
    (h : IsMinusOneType k s t v) : n = s + t + ![4, 4, 5] k ∧ excess v = -1 := by
  obtain ⟨-, h1⟩ := h
  have hn := congrArg List.length h1
  rw [string, List.length_ofFn] at hn
  rw [excess_eq_sum_string, h1]
  fin_cases k <;> simp at hn ⊢ <;> omega

/-- The standard subset `e₁ - e₂`, `e₂ - e₃`, `-e₂ - e₁` of `𝐃³` is of none of these types. -/
theorem not_isType : (∀ k s t, ¬ IsMinusTwoType k s t ![![1, -1, 0], ![0, 1, -1], ![-1, -1, 0]]) ∧
    ∀ k s t, ¬ IsMinusOneType k s t ![![1, -1, 0], ![0, 1, -1], ![-1, -1, 0]] :=
  ⟨fun _ _ _ h => absurd (excess_of_isMinusTwoType h).2 (by decide),
    fun _ _ _ h => absurd (excess_of_isMinusOneType h).2 (by decide)⟩

/-- For `s = 0` the two types with `I(S) = -2` agree, and so do the first two with `I(S) = -1`. -/
theorem isType_zero_iff (t : ℕ) (v : Fin n → Fin n → ℤ) :
    (IsMinusTwoType 0 0 t v ↔ IsMinusTwoType 1 0 t v) ∧
      (IsMinusOneType 0 0 t v ↔ IsMinusOneType 1 0 t v) := by
  simp [IsMinusTwoType, IsMinusOneType]

/-- **A standard subset with `I(S) = -2` that is of neither type**, also in the opposite order. -/
theorem exists_not_isMinusTwoType : ∃ v : Fin 6 → Fin 6 → ℤ, IsStandardSubset v ∧
    excess v = -2 ∧ string v = [2, 4, 2, 2, 3, 3] ∧
      ∀ k s t, ¬ IsMinusTwoType k s t v ∧ ¬ IsMinusTwoType k s t fun i => v i.rev := by
  refine ⟨![![1, 1, 0, 0, 0, 0], ![-1, 0, 1, 1, 1, 0], ![0, 0, -1, 0, 0, 1], ![0, 0, 1, -1, 0, 0],
    ![0, 0, -1, 0, 1, -1], ![-1, 1, 0, 0, -1, 0]], ⟨by decide, by decide, by decide⟩, by decide,
      by decide, fun k s t => ⟨fun h => ?_, fun h => ?_⟩⟩
  all_goals
    have hn := (excess_of_isMinusTwoType h).1
    obtain rfl : t = 2 - s := by omega
    have hs : s ≤ 2 := by omega
    interval_cases s <;> fin_cases k <;> exact absurd h.2 (by decide)

/-- The integers `s` are the string of a standard subset in which some basis vector occurs in the
first and the last vector alone, with the coefficients `±1`. -/
def IsGrowable (s : List ℤ) : Prop :=
  ∃ (n : ℕ) (v : Fin (n + 2) → Fin (n + 2) → ℤ) (l : Fin (n + 2)), IsStandardSubset v ∧
    string v = s ∧ v 0 l ^ 2 = 1 ∧ v (Fin.last _) l ^ 2 = 1 ∧
      ∀ i, i ≠ 0 → i ≠ Fin.last _ → v i l = 0

/-- A standard subset in the opposite order. -/
theorem IsGrowable.reverse {s : List ℤ} (h : IsGrowable s) : IsGrowable s.reverse := by
  obtain ⟨n, v, l, hv, rfl, h1, h2, h3⟩ := h
  refine ⟨n, fun i => v i.rev, l, ⟨fun i => hv.1 _, fun i j h => ?_, fun i j h => ?_⟩, ?_, ?_, ?_,
    fun i hi hj => h3 _ (fun h => hj ?_) fun h => hi ?_⟩
  · rw [dotProduct_comm]
    exact hv.2 _ _ (by simp only [Fin.val_rev]; omega)
  · rw [dotProduct_comm]
    exact hv.3 _ _ (by simp only [Fin.val_rev]; omega)
  · refine List.ext_getElem (by simp [string]) fun i h1 h2 => ?_
    simp only [string, List.getElem_ofFn, List.getElem_reverse, List.length_ofFn]
    congr 2 <;> ext <;> simp
  · simpa using h2
  · simpa using h1
  · rw [← Fin.rev_rev i, h, Fin.rev_zero]
  · rw [← Fin.rev_rev i, h, Fin.rev_last]

/-- The product of two vectors with one more coefficient. -/
theorem snoc_dotProduct_snoc (v w : Fin n → ℤ) (a b : ℤ) :
    (Fin.snoc v a : Fin (n + 1) → ℤ) ⬝ᵥ (Fin.snoc w b : Fin (n + 1) → ℤ) = v ⬝ᵥ w + a * b := by
  simp [dotProduct, Fin.sum_univ_castSucc]

/-- A vector of square `-2` is added at the end, and one is taken off the square of the first
vector. -/
theorem IsGrowable.grow {x : ℤ} {s : List ℤ} (h : IsGrowable (x :: s)) :
    IsGrowable ((x + 1) :: s ++ [2]) := by
  obtain ⟨n, v, l, hv, hs, h1, h2, h3⟩ := h
  have h0 : (0 : Fin (n + 2)) ≠ Fin.last _ := by simp [Fin.ext_iff]
  obtain ⟨a, ha⟩ : ∃ a, v 0 l = a := ⟨_, rfl⟩
  obtain ⟨b, hb⟩ : ∃ b, v (Fin.last _) l = b := ⟨_, rfl⟩
  rw [ha] at h1
  rw [hb] at h2
  let c (i : Fin (n + 2)) : ℤ := if i = 0 then a * b else 0
  let w : Fin (n + 3) → Fin (n + 3) → ℤ :=
    Fin.snoc (α := fun _ => Fin (n + 3) → ℤ) (fun i => Fin.snoc (α := fun _ => ℤ) (v i) (c i))
      (Fin.snoc (α := fun _ => ℤ) (Pi.single l (-b)) 1)
  have hc (i : Fin (n + 2)) : w i.castSucc = Fin.snoc (α := fun _ => ℤ) (v i) (c i) :=
    Fin.snoc_castSucc ..
  have hl : w (Fin.last _) = Fin.snoc (α := fun _ => ℤ) (Pi.single l (-b)) 1 := Fin.snoc_last ..
  have hcc (i j : Fin (n + 2)) : w i.castSucc ⬝ᵥ w j.castSucc = v i ⬝ᵥ v j + c i * c j := by
    rw [hc, hc, snoc_dotProduct_snoc]
  have hcl (i : Fin (n + 2)) : w i.castSucc ⬝ᵥ w (Fin.last _) =
      if i = Fin.last _ then -1 else 0 := by
    rw [hc, hl, snoc_dotProduct_snoc, dotProduct_single, mul_one]
    rcases eq_or_ne i 0 with rfl | hi
    · rw [if_neg h0, ha]
      simp [c]
    rcases eq_or_ne i (Fin.last _) with rfl | hl
    · rw [if_pos rfl, hb]
      simp only [c, if_neg hi]
      linear_combination -h2
    · simp only [c, if_neg hi, if_neg hl, h3 i hi hl, zero_mul, add_zero]
  have hll : w (Fin.last _) ⬝ᵥ w (Fin.last _) = 2 := by
    rw [hl, snoc_dotProduct_snoc, dotProduct_single, Pi.single_eq_same]
    linear_combination h2
  refine ⟨n + 1, w, Fin.last _, ⟨fun i => ?_, fun i j h => ?_, fun i j h => ?_⟩, ?_, ?_, ?_, ?_⟩
  · induction i using Fin.lastCases with
    | last => rw [hll]
    | cast i =>
      rw [hcc]
      have := hv.1 i
      nlinarith [mul_self_nonneg (c i)]
  · induction j using Fin.lastCases with
    | last =>
      obtain rfl : i = (Fin.last (n + 1)).castSucc := by ext; simp at h ⊢; omega
      rw [hcl, if_pos rfl, neg_neg]
    | cast j =>
      obtain ⟨i, rfl⟩ : ∃ k : Fin (n + 2), k.castSucc = i := ⟨⟨i, by simp at h; omega⟩, rfl⟩
      have hj : c j = 0 := if_neg (by rintro rfl; simp at h)
      rw [hcc, hj, mul_zero, add_zero]
      exact hv.2 i j h
  · induction j using Fin.lastCases with
    | last =>
      obtain ⟨i, rfl⟩ : ∃ k : Fin (n + 2), k.castSucc = i := ⟨⟨i, by simp at h; omega⟩, rfl⟩
      rw [hcl, if_neg (by rintro rfl; simp at h), neg_zero]
    | cast j =>
      obtain ⟨i, rfl⟩ : ∃ k : Fin (n + 2), k.castSucc = i := ⟨⟨i, by simp at h; omega⟩, rfl⟩
      have hj : c j = 0 := if_neg (by rintro rfl; simp at h)
      rw [hcc, hj, mul_zero, add_zero]
      exact hv.3 i j h
  · rw [string, List.ofFn_succ, List.cons.injEq] at hs
    rw [string, List.ofFn_succ', List.concat_eq_append, List.ofFn_succ, hll]
    simp only [hcc]
    congr 2
    · rw [hs.1]
      simp only [c, if_pos rfl]
      linear_combination b ^ 2 * h1 + h2
    · rw [← hs.2]
      simp [c]
  · rw [← Fin.castSucc_zero', hc, Fin.snoc_last]
    simp only [c, if_pos rfl]
    linear_combination b ^ 2 * h1 + h2
  · rw [hl, Fin.snoc_last, one_pow]
  · intro i hi hj
    obtain ⟨i, rfl⟩ : ∃ k : Fin (n + 2), k.castSucc = i := ⟨i.castPred hj, by simp⟩
    rw [hc, Fin.snoc_last]
    exact if_neg (by rintro rfl; exact hi rfl)

/-- **The strings that Lisca's list leaves out**: for dual strings `b₁, …, bₖ` and `c₁, …, cₗ` some
standard subset with `I(S) = -2` has the string `(b₁, …, bₖ + 1, 2, 2, cₗ + 1, …, c₁)`. -/
theorem exists_isStandardSubset_of_isDualPair {b c : List ℤ} {x y : ℤ}
    (h : IsDualPair (b ++ [x]) (c ++ [y])) :
    ∃ (n : ℕ) (v : Fin n → Fin n → ℤ), IsStandardSubset v ∧ excess v = -2 ∧
      string v = b ++ [x + 1, 2, 2, y + 1] ++ c.reverse := by
  let R (a d : List ℤ) : Prop := ∃ b x c y, a = b ++ [x] ∧ d = c ++ [y] ∧
    IsGrowable (b ++ [x + 1, 2, 2, y + 1] ++ c.reverse)
  have symm {a d : List ℤ} : R a d → R d a := fun ⟨b, x, c, y, h1, h2, h3⟩ =>
    ⟨c, y, b, x, h2, h1, by simpa using h3.reverse⟩
  have grow {z : ℤ} {a d : List ℤ} : R (z :: a) d → R ((z + 1) :: a) (2 :: d) := by
    rintro ⟨b, x, c, y, h1, rfl, h3⟩
    cases b with
    | nil =>
      obtain ⟨rfl, rfl⟩ : z = x ∧ a = [] := by simpa using h1
      exact ⟨[], z + 1, 2 :: c, y, rfl, rfl, by simpa using h3.grow⟩
    | cons w b =>
      obtain ⟨rfl, rfl⟩ : z = w ∧ a = b ++ [x] := by simpa using h1
      exact ⟨(z + 1) :: b, x, 2 :: c, y, rfl, rfl, by simpa using h3.grow⟩
  have base : R [2] [2] := ⟨[], 2, [], 2, rfl, rfl, 2,
    ![![1, 1, 1, 0], ![0, 0, -1, 1], ![0, -1, 1, 0], ![1, 0, -1, -1]], 0,
    ⟨by decide, by decide, by decide⟩, by decide, by decide, by decide, by decide⟩
  obtain ⟨b', x', c', y', h1, h2, n, v, -, hv, hs, -⟩ := DualStringsSanity.induction (R := R) base
    (fun _ _ _ => grow) (fun _ _ _ h => symm (grow (symm h))) h
  obtain ⟨rfl, hx⟩ := List.append_inj' h1 rfl
  obtain ⟨rfl, hy⟩ := List.append_inj' h2 rfl
  cases hx
  cases hy
  refine ⟨_, v, hv, ?_, hs⟩
  have h3 := DualStringsSanity.stringExcess_add h
  rw [← DualStringsSanity.stringExcess_ofFn, ← string, hs]
  simp only [stringExcess, List.map_append, List.sum_append, List.map_reverse, List.sum_reverse,
    List.map_cons, List.sum_cons, List.map_nil, List.sum_nil] at h3 ⊢
  omega

end Published3.Lisca.StandardTypesSanity
