/-
Tests for sequences of seed mutations.
-/
import Canon.Cluster.FieldSeedMutationAt.Sanity
import Canon.Cluster.LogCanonical
import Canon.Published2.Cluster.SeedRun

/-!
# Tests for sequences of seed mutations

* The first mutation of the list is made first, and the reversed sequence leads a seed back.
* The pairs obtained by sequences are those reachable in the sense of
  `Cluster.SkewSymmetrizableSeed.LabelledReachable`.
* In type `A₂` five mutations at alternating labels exchange the two elements of a seed, such as
  that of the two indeterminates of a field of rational functions.  In type `A₃` the second mutation
  is made with the matrix that the first one gives.
-/

namespace Published2.SeedRun.Tests

open Cluster.SkewSymmetrizableSeed

variable {F : Type*} [Field F] {m : ℕ} {ex : Finset (Fin m)}

/-- Property: sequences are composed in the order of the list. -/
theorem mutateAlong_append (ks ls : List ex) (S : (Fin m → F) × Matrix (Fin m) ex ℤ) :
    mutateAlong (ks ++ ls) S = mutateAlong ls (mutateAlong ks S) :=
  List.foldl_append

/-- Property: a pair is reachable from another one by mutations exactly when a sequence leads
to it. -/
theorem labelledReachable_iff {S T : (Fin m → F) × Matrix (Fin m) ex ℤ} :
    LabelledReachable S T ↔ ∃ ks, mutateAlong ks S = T := by
  constructor
  · intro h
    induction h with
    | refl => exact ⟨[], rfl⟩
    | tail _ h ih =>
      obtain ⟨ks, rfl⟩ := ih
      obtain ⟨k, rfl⟩ := h
      exact ⟨ks ++ [k], mutateAlong_append ks [k] S⟩
  · rintro ⟨ks, rfl⟩
    induction ks using List.reverseRecOn with
    | nil => exact .refl
    | append_singleton ks k ih => exact .tail ih ⟨k, mutateAlong_append ks [k] S⟩

/-- Property: a sequence of mutations leads from a seed to a seed, and the reversed sequence leads
back. -/
theorem mutateAlong_reverse [Algebra ℚ F] {n : ℕ} (ks : List ex) :
    ∀ {S : (Fin m → F) × Matrix (Fin m) ex ℤ}, IsLabelling n S.1 ex S.2 →
      IsLabelling n (mutateAlong ks S).1 ex (mutateAlong ks S).2 ∧
        mutateAlong ks.reverse (mutateAlong ks S) = S := by
  induction ks with
  | nil => exact fun h => ⟨h, rfl⟩
  | cons k ks ih =>
    intro S h
    obtain ⟨h1, h2⟩ := ih (isLabelling_mutationAt h k)
    refine ⟨h1, ?_⟩
    rw [List.reverse_cons, mutateAlong_append]
    exact (congrArg (mutateAlong [k]) h2).trans (mutationAt_mutationAt h k)

/-- Property: the elements at the labels that are not exchangeable stay. -/
theorem mutateAlong_fst_apply_of_notMem (ks : List ex) (S : (Fin m → F) × Matrix (Fin m) ex ℤ)
    {i : Fin m} (hi : i ∉ ex) : (mutateAlong ks S).1 i = S.1 i := by
  induction ks generalizing S with
  | nil => rfl
  | cons k ks ih => exact (ih _).trans (Function.update_of_ne (fun e : i = k => hi (e ▸ k.2)) _ _)

/-- Value: a mutation in type `A₂`, where all labels are exchangeable, for either orientation. -/
theorem mutationAt_a2 (k : (Finset.univ : Finset (Fin 2))) (x : Fin 2 → F)
    {A B : Matrix (Fin 2) (Finset.univ : Finset (Fin 2)) ℤ}
    (hA : A = !![0, 1; -1, 0].submatrix id Subtype.val) (hB : B = A ∨ B = -A) :
    mutationAt k x B = (Function.update x k ((1 + x (1 - k)) / x k), -B) := by
  subst hA
  obtain ⟨k, hk⟩ := k
  have h : -B = Cluster.matrixMutation (fun j : (Finset.univ : Finset (Fin 2)) => (j : Fin 2)) B
      ⟨k, hk⟩ := by
    rcases hB with rfl | rfl <;> revert hk k <;> decide
  rw [mutationAt, ← h]
  congr 3
  rcases hB with rfl | rfl <;> fin_cases k <;> simp [Fin.prod_univ_two, add_comm]

/-- Value: from a seed `(x₀, x₁)` of type `A₂` the mutations at the first and then at the second
label lead over `((1 + x₁) / x₀, x₁)` to `((1 + x₁) / x₀, (x₀ + x₁ + 1) / (x₀ x₁))`, and five
mutations at alternating labels exchange its elements.  The matrix becomes the opposite one, which
is the matrix with the labels exchanged: the seed has come back. -/
theorem mutateAlong_a2 [Algebra ℚ F] {x : Fin 2 → F} (h : IsLabelling 2 x Finset.univ a2) :
    mutateAlong [⟨0, Finset.mem_univ _⟩, ⟨1, Finset.mem_univ _⟩] (x, a2) =
        (![(1 + x 1) / x 0, (x 0 + x 1 + 1) / (x 0 * x 1)], a2) ∧
      mutateAlong [⟨0, Finset.mem_univ _⟩, ⟨1, Finset.mem_univ _⟩, ⟨0, Finset.mem_univ _⟩,
        ⟨1, Finset.mem_univ _⟩, ⟨0, Finset.mem_univ _⟩] (x, a2) = (![x 1, x 0], -a2) := by
  obtain ⟨h₁, h₂, h₃, -⟩ := isMutation_pentagon h
  have e0 : x 0 ≠ 0 := h.1.1.ne_zero 0
  have e1 : x 1 ≠ 0 := h.1.1.ne_zero 1
  have e2 : 1 + x 1 ≠ 0 := (div_ne_zero_iff.1 (h₁.1.1.ne_zero 0)).1
  have e3 : x 0 + x 1 + 1 ≠ 0 := (div_ne_zero_iff.1 (h₂.1.1.ne_zero 1)).1
  have e4 : x 0 + 1 ≠ 0 := (div_ne_zero_iff.1 (h₃.1.1.ne_zero 0)).1
  have hA : a2 = !![0, 1; -1, 0].submatrix id Subtype.val := rfl
  have h2 : mutateAlong [⟨0, Finset.mem_univ _⟩, ⟨1, Finset.mem_univ _⟩] (x, a2) =
      (![(1 + x 1) / x 0, (x 0 + x 1 + 1) / (x 0 * x 1)], a2) := by
    simp only [mutateAlong, List.foldl_cons, List.foldl_nil]
    rw [mutationAt_a2 _ _ hA (.inl rfl), mutationAt_a2 _ _ hA (.inr rfl), neg_neg]
    refine Prod.ext (funext fun i => ?_) rfl
    fin_cases i
    · simp [Function.update]
    · simp [Function.update]
      field_simp
      ring
  refine ⟨h2, (mutateAlong_append [_, _] _ _).trans ?_⟩
  rw [h2]
  simp only [mutateAlong, List.foldl_cons, List.foldl_nil]
  rw [mutationAt_a2 _ _ hA (.inl rfl), mutationAt_a2 _ _ hA (.inr rfl), neg_neg,
    mutationAt_a2 _ _ hA (.inl rfl)]
  have f1 : (1 + (x 0 + x 1 + 1) / (x 0 * x 1)) / ((1 + x 1) / x 0) = (x 0 + 1) / x 1 := by
    field_simp
    ring
  have f2 : (1 + (x 0 + 1) / x 1) / ((x 0 + x 1 + 1) / (x 0 * x 1)) = x 0 := by
    field_simp
    ring
  have f3 : (1 + x 0) / ((x 0 + 1) / x 1) = x 1 := by
    field_simp
    ring
  refine Prod.ext (funext fun i => ?_) rfl
  fin_cases i <;> simp [Function.update, f1, f2, f3]

/-- Example: the two indeterminates of a field of rational functions make such a seed. -/
theorem mutateAlong_indeterminates :
    mutateAlong [⟨0, Finset.mem_univ _⟩, ⟨1, Finset.mem_univ _⟩, ⟨0, Finset.mem_univ _⟩,
      ⟨1, Finset.mem_univ _⟩, ⟨0, Finset.mem_univ _⟩] (indeterminates 2, a2) =
        (![indeterminates 2 1, indeterminates 2 0], -a2) :=
  (mutateAlong_a2 isLabelling_a2_indeterminates).2

/-- Value: in type `A₂` the mutations at the first and then at the second label lead from `(1, 3)`
over `(4, 3)` to `(4, 5 / 3)`. -/
theorem mutateAlong_a2_two {A : Matrix (Fin 2) (Finset.univ : Finset (Fin 2)) ℤ}
    (hA : A = !![0, 1; -1, 0].submatrix id Subtype.val) :
    mutateAlong [⟨0, Finset.mem_univ _⟩, ⟨1, Finset.mem_univ _⟩] (![(1 : ℚ), 3], A) =
      (![4, 5 / 3], A) := by
  simp only [mutateAlong, List.foldl_cons, List.foldl_nil]
  rw [mutationAt_a2 _ _ hA (.inl rfl), mutationAt_a2 _ _ hA (.inr rfl), neg_neg]
  refine Prod.ext (funext fun i => ?_) rfl
  fin_cases i <;> norm_num [Function.update]

/-- Value: in the other order the two mutations lead from `(1, 3)` over `(1, 2 / 3)` to
`(5 / 3, 2 / 3)`. -/
theorem mutateAlong_a2_swap {A : Matrix (Fin 2) (Finset.univ : Finset (Fin 2)) ℤ}
    (hA : A = !![0, 1; -1, 0].submatrix id Subtype.val) :
    mutateAlong [⟨1, Finset.mem_univ _⟩, ⟨0, Finset.mem_univ _⟩] (![(1 : ℚ), 3], A) =
      (![5 / 3, 2 / 3], A) := by
  simp only [mutateAlong, List.foldl_cons, List.foldl_nil]
  rw [mutationAt_a2 _ _ hA (.inl rfl), mutationAt_a2 _ _ hA (.inr rfl), neg_neg]
  refine Prod.ext (funext fun i => ?_) rfl
  fin_cases i <;> norm_num [Function.update]

/-- Value: in type `A₃`, with the column of `0` a single `-1` at the label `1`, the mutation at `1`
keeps the family `(1, 2, 3)`, as `2 * 2 = 1 + 3`, and adds the label `2` to the column of `0`.  So
the mutation at `0` which follows it gives `5 = 2 + 3` and not `3 = 1 + 2`. -/
theorem mutateAlong_a3_two :
    mutateAlong (ex := Finset.univ) [⟨1, Finset.mem_univ _⟩, ⟨0, Finset.mem_univ _⟩]
        (![(1 : ℚ), 2, 3], !![0, 1, 0; -1, 0, 1; 0, -1, 0].submatrix id Subtype.val) =
      (![5, 2, 3], !![0, 1, -1; -1, 0, 0; 1, 0, 0].submatrix id Subtype.val) := by
  have h : Cluster.matrixMutation (fun j : (Finset.univ : Finset (Fin 3)) => (j : Fin 3))
      (!![0, 1, 0; -1, 0, 1; 0, -1, 0].submatrix id Subtype.val) ⟨1, Finset.mem_univ _⟩ =
        !![0, -1, 1; 1, 0, -1; -1, 1, 0].submatrix id Subtype.val := by decide
  have h' : Cluster.matrixMutation (fun j : (Finset.univ : Finset (Fin 3)) => (j : Fin 3))
      (!![0, -1, 1; 1, 0, -1; -1, 1, 0].submatrix id Subtype.val) ⟨0, Finset.mem_univ _⟩ =
        !![0, 1, -1; -1, 0, 0; 1, 0, 0].submatrix id Subtype.val := by decide
  simp only [mutateAlong, List.foldl_cons, List.foldl_nil, mutationAt, h, h']
  refine Prod.ext (funext fun i => ?_) rfl
  fin_cases i <;> simp [Function.update, Fin.prod_univ_three] <;> norm_num

end Published2.SeedRun.Tests
