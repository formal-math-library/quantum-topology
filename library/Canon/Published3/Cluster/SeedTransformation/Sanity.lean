/-
Tests of `Published3.IsSeedTransformation`.

* Examples: the quiver `A₂` comes back after one mutation and the exchange of its two vertices, not
  without the exchange; on a path of three vertices with frozen ends the mutation at the middle
  creates an arrow between the ends, which does not count, and the mutations at the ends are not
  allowed.
* First properties: the empty sequence is a transformation, transformations compose and have
  inverses, and a relabelling can be moved past a mutation.
* Without frozen vertices, two matrices are related by a transformation exactly when they have the
  same exchange type.
-/
import Canon.Published3.Cluster.SeedTransformation
import Canon.Lemmas.Cluster.ExchangeType
import Mathlib.Data.Fintype.Basic
import Mathlib.LinearAlgebra.Matrix.Notation

namespace Published3.SeedTransformationSanity

open Cluster

variable {I J K : Type*} [DecidableEq I] [DecidableEq J] [DecidableEq K]

/-! ### Examples -/

/-- The two quivers of type `A₂` are the mutations of each other. -/
theorem matrixMutation_A₂ :
    matrixMutation id (!![0, 1; -1, 0] : Matrix (Fin 2) (Fin 2) ℤ) 0 = !![0, -1; 1, 0] := by
  decide

/-- Example and non-example.  The mutation of the quiver `0 → 1` at `0` is the quiver `1 → 0`.
With the exchange of the two vertices it is a cluster transformation of the quiver to itself, and
without it is not. -/
theorem isSeedTransformation_A₂ :
    IsSeedTransformation Set.univ (!![0, 1; -1, 0] : Matrix (Fin 2) (Fin 2) ℤ) Set.univ
        !![0, 1; -1, 0] [0] (Equiv.swap 0 1) ∧
      ¬ IsSeedTransformation Set.univ (!![0, 1; -1, 0] : Matrix (Fin 2) (Fin 2) ℤ) Set.univ
        !![0, 1; -1, 0] [0] (Equiv.refl _) := by
  constructor
  · refine ⟨fun _ _ => Set.mem_univ _, fun _ => by simp, fun i j _ => ?_⟩
    rw [List.foldl_cons, List.foldl_nil, matrixMutation_A₂]
    fin_cases i <;> fin_cases j <;> simp
  · intro h
    have h1 := h.2.2 0 1 (Or.inl (Set.mem_univ _))
    rw [List.foldl_cons, List.foldl_nil, matrixMutation_A₂] at h1
    simp at h1

/-- The mutation of the path `0 → 1 → 2` at its middle. -/
theorem matrixMutation_path :
    matrixMutation id (!![0, 1, 0; -1, 0, 1; 0, -1, 0] : Matrix (Fin 3) (Fin 3) ℤ) 1 =
      !![0, -1, 1; 1, 0, -1; -1, 1, 0] := by
  decide

/-- Example and non-examples.  On the path `0 → 1 → 2` with frozen ends the mutation at the middle
is a cluster transformation to the path `2 → 1 → 0`: the new arrow between the frozen vertices does
not count.  With all vertices exchangeable it does, and the mutation is none.  The arrows between a
frozen vertex and an exchangeable one count: it is none from the path `0 → 1 → 2` to itself. -/
theorem isSeedTransformation_path :
    IsSeedTransformation {1} (!![0, 1, 0; -1, 0, 1; 0, -1, 0] : Matrix (Fin 3) (Fin 3) ℤ) {1}
        !![0, -1, 0; 1, 0, -1; 0, 1, 0] [1] (Equiv.refl _) ∧
      ¬ IsSeedTransformation Set.univ
        (!![0, 1, 0; -1, 0, 1; 0, -1, 0] : Matrix (Fin 3) (Fin 3) ℤ) Set.univ
        !![0, -1, 0; 1, 0, -1; 0, 1, 0] [1] (Equiv.refl _) ∧
      ¬ IsSeedTransformation {1} (!![0, 1, 0; -1, 0, 1; 0, -1, 0] : Matrix (Fin 3) (Fin 3) ℤ) {1}
        !![0, 1, 0; -1, 0, 1; 0, -1, 0] [1] (Equiv.refl _) := by
  refine ⟨⟨by simp, fun _ => by simp, fun i j h => ?_⟩, fun h => ?_, fun h => ?_⟩
  · rw [List.foldl_cons, List.foldl_nil, matrixMutation_path]
    fin_cases i <;> fin_cases j <;> simp at h ⊢
  · have h1 := h.2.2 0 2 (Or.inl (Set.mem_univ _))
    rw [List.foldl_cons, List.foldl_nil, matrixMutation_path] at h1
    simp at h1
  · have h1 := h.2.2 0 1 (Or.inr rfl)
    rw [List.foldl_cons, List.foldl_nil, matrixMutation_path] at h1
    simp at h1

/-- Example.  The mutations of the path `0 → 1 → 2` at `0` and then at `1` lead to the quiver with
the arrows `0 → 1` and `2 → 1`.  In the opposite order they lead to another one, in which `0` is
joined to `1` and to `2`. -/
theorem isSeedTransformation_order :
    IsSeedTransformation Set.univ (!![0, 1, 0; -1, 0, 1; 0, -1, 0] : Matrix (Fin 3) (Fin 3) ℤ)
        Set.univ !![0, 1, 0; -1, 0, -1; 0, 1, 0] [0, 1] (Equiv.refl _) ∧
      IsSeedTransformation Set.univ (!![0, 1, 0; -1, 0, 1; 0, -1, 0] : Matrix (Fin 3) (Fin 3) ℤ)
        Set.univ !![0, 1, -1; -1, 0, 0; 1, 0, 0] [1, 0] (Equiv.refl _) := by
  have h : ∀ (A B : Matrix (Fin 3) (Fin 3) ℤ) (ks : List (Fin 3)),
      ks.foldl (matrixMutation id) A = B →
        IsSeedTransformation Set.univ A Set.univ B ks (Equiv.refl _) := by
    rintro A _ ks rfl
    exact ⟨fun _ _ => Set.mem_univ _, fun _ => Iff.rfl, fun _ _ _ => rfl⟩
  exact ⟨h _ _ _ (by decide), h _ _ _ (by decide)⟩

/-- Non-example.  Mutations at frozen vertices are not allowed, even if they change nothing. -/
theorem not_isSeedTransformation_frozen :
    ¬ IsSeedTransformation {1} (0 : Matrix (Fin 2) (Fin 2) ℤ) {1} 0 [0] (Equiv.refl _) := by
  intro h
  simpa using h.1 0 (by simp)

/-- Non-example.  A bijection that exchanges a frozen vertex and an exchangeable one is no
isomorphism of seeds, even if there are no arrows. -/
theorem not_isSeedTransformation_swap :
    ¬ IsSeedTransformation {1} (0 : Matrix (Fin 2) (Fin 2) ℤ) {1} 0 [] (Equiv.swap 0 1) := by
  intro h
  simpa using h.2.1 0

/-! ### First properties -/

/-- Two matrices that agree at all pairs of vertices that are not both frozen still do after
mutations at exchangeable vertices. -/
theorem foldl_congr {ex : Set I} {A B : Matrix I I ℤ} (h : ∀ i j, i ∈ ex ∨ j ∈ ex → A i j = B i j)
    {ks : List I} (hks : ∀ k ∈ ks, k ∈ ex) {i j : I} (hij : i ∈ ex ∨ j ∈ ex) :
    ks.foldl (matrixMutation id) A i j = ks.foldl (matrixMutation id) B i j := by
  induction ks generalizing A B with
  | nil => exact h i j hij
  | cons k ks ih =>
    refine ih (fun a b hab => ?_) fun l hl => hks l (List.mem_cons_of_mem _ hl)
    have hk := hks k List.mem_cons_self
    simp only [matrixMutation, Matrix.of_apply, id, h a b hab, h a k (Or.inr hk),
      h k b (Or.inl hk)]

/-- Mutations commute with relabelling: the mutated matrix of the relabelled matrix. -/
theorem foldl_map (σ : I ≃ J) (A : Matrix I I ℤ) (B : Matrix J J ℤ)
    (h : ∀ i j, B (σ i) (σ j) = A i j) (ks : List I) (i j : I) :
    (ks.map σ).foldl (matrixMutation id) B (σ i) (σ j) = ks.foldl (matrixMutation id) A i j := by
  induction ks generalizing A B with
  | nil => exact h i j
  | cons k ks ih =>
    refine ih _ _ fun a b => ?_
    simp only [matrixMutation, Matrix.of_apply, id, h, σ.apply_eq_iff_eq]

/-- Property.  No mutation at all and the identity form a cluster transformation. -/
theorem isSeedTransformation_refl (ex : Set I) (ε : Matrix I I ℤ) :
    IsSeedTransformation ex ε ex ε [] (Equiv.refl I) :=
  ⟨by simp, fun _ => Iff.rfl, fun _ _ _ => rfl⟩

omit [DecidableEq K] in
/-- Property.  Cluster transformations compose: the mutations of the second one are made at the
vertices that the first relabelling sends to theirs. -/
theorem isSeedTransformation_trans {ex : Set I} {ε : Matrix I I ℤ} {ex' : Set J} {ε' : Matrix J J ℤ}
    {ex'' : Set K} {ε'' : Matrix K K ℤ} {ks : List I} {σ : I ≃ J} {ls : List J} {τ : J ≃ K}
    (h : IsSeedTransformation ex ε ex' ε' ks σ) (h' : IsSeedTransformation ex' ε' ex'' ε'' ls τ) :
    IsSeedTransformation ex ε ex'' ε'' (ks ++ ls.map σ.symm) (σ.trans τ) := by
  have hls : ∀ l ∈ ls.map σ.symm, l ∈ ex := by
    intro l hl
    obtain ⟨j, hj, rfl⟩ := List.mem_map.1 hl
    rw [← h.2.1, σ.apply_symm_apply]
    exact h'.1 j hj
  refine ⟨fun k hk => (List.mem_append.1 hk).elim (h.1 k) (hls k),
    fun i => (h'.2.1 _).trans (h.2.1 i), fun i j hij => ?_⟩
  have h1 := h'.2.2 (σ i) (σ j) (by rwa [h.2.1, h.2.1])
  have h2 := foldl_map σ (ε'.submatrix σ σ) ε' (fun _ _ => rfl) (ls.map σ.symm) i j
  rw [List.map_map, σ.self_comp_symm, List.map_id] at h2
  rw [List.foldl_append, Equiv.trans_apply, Equiv.trans_apply, h1, h2]
  exact foldl_congr h.2.2 hls hij

/-- Property.  Cluster transformations have inverses: the same mutations in the opposite order. -/
theorem isSeedTransformation_symm {ex : Set I} {ε : Matrix I I ℤ} {ex' : Set J} {ε' : Matrix J J ℤ}
    {ks : List I} {σ : I ≃ J} (h : IsSeedTransformation ex ε ex' ε' ks σ) :
    IsSeedTransformation ex' ε' ex ε (ks.reverse.map σ) σ.symm := by
  have hinv : ∀ (ls : List I) (A : Matrix I I ℤ),
      ls.reverse.foldl (matrixMutation id) (ls.foldl (matrixMutation id) A) = A := by
    intro ls
    induction ls with
    | nil => exact fun _ => rfl
    | cons l ls ih =>
      intro A
      rw [List.foldl_cons, List.reverse_cons, List.foldl_append, ih, List.foldl_cons,
        List.foldl_nil, matrixMutation_matrixMutation]
  refine ⟨fun k hk => ?_, fun j => ?_, fun i j hij => ?_⟩
  · obtain ⟨i, hi, rfl⟩ := List.mem_map.1 hk
    exact (h.2.1 i).2 (h.1 i (List.mem_reverse.1 hi))
  · rw [← h.2.1, σ.apply_symm_apply]
  · have h1 := foldl_map σ (ε'.submatrix σ σ) ε' (fun _ _ => rfl) ks.reverse (σ.symm i) (σ.symm j)
    rw [σ.apply_symm_apply, σ.apply_symm_apply] at h1
    have h2 : σ.symm i ∈ ex ∨ σ.symm j ∈ ex := by
      rwa [← h.2.1, ← h.2.1, σ.apply_symm_apply, σ.apply_symm_apply]
    refine Eq.symm (h1.trans ((foldl_congr h.2.2
      (fun k hk => h.1 k (List.mem_reverse.1 hk)) h2).trans ?_))
    rw [hinv]

/-- A chain of mutations is the sequence of its vertices. -/
theorem reflTransGen_iff (A B : Matrix I I ℤ) :
    Relation.ReflTransGen (fun X Y : Matrix I I ℤ => ∃ i, Y = matrixMutation id X i) A B ↔
      ∃ ks : List I, B = ks.foldl (matrixMutation id) A := by
  constructor
  · intro h
    induction h with
    | refl => exact ⟨[], rfl⟩
    | tail _ hstep ih =>
      obtain ⟨ks, rfl⟩ := ih
      obtain ⟨i, rfl⟩ := hstep
      exact ⟨ks ++ [i], by simp⟩
  · rintro ⟨ks, rfl⟩
    induction ks generalizing A with
    | nil => exact Relation.ReflTransGen.refl
    | cons k ks ih => exact Relation.ReflTransGen.head ⟨k, rfl⟩ (ih _)

/-- Property.  Without frozen vertices two matrices are related by a cluster transformation exactly
when they have the same exchange type. -/
theorem exists_isSeedTransformation_univ_iff (A : Matrix I I ℤ) (B : Matrix J J ℤ) :
    (∃ ks σ, IsSeedTransformation Set.univ A Set.univ B ks σ) ↔ SameExchangeType A B := by
  constructor
  · rintro ⟨ks, σ, -, -, h⟩
    refine ⟨σ, (reflTransGen_iff _ _).2 ⟨ks.map σ, ?_⟩⟩
    ext i j
    have h1 := foldl_map σ A (Matrix.reindex σ σ A) (fun _ _ => by simp) ks (σ.symm i) (σ.symm j)
    have h2 := h (σ.symm i) (σ.symm j) (Or.inl (Set.mem_univ _))
    rw [σ.apply_symm_apply, σ.apply_symm_apply] at h1 h2
    exact h2.trans h1.symm
  · rintro ⟨σ, h⟩
    obtain ⟨ls, rfl⟩ := (reflTransGen_iff _ _).1 h
    refine ⟨ls.map σ.symm, σ, fun _ _ => Set.mem_univ _, fun _ => by simp, fun i j _ => ?_⟩
    have h1 := foldl_map σ A (Matrix.reindex σ σ A) (fun _ _ => by simp) (ls.map σ.symm) i j
    rwa [List.map_map, σ.self_comp_symm, List.map_id] at h1

end Published3.SeedTransformationSanity
