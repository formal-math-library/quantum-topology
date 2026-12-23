import Canon.Published2.Triangulation.KuhnComplex
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Sort
import Mathlib.Data.Fintype.Pi

/-!
# Tests for the Kuhn triangulation of a set of cubes

* The faces are the chains of vertices of the cubes.  The complex of all cubes is the Kuhn
  triangulation of the space.  The simplices of the permutations are faces.  Only one diagonal of a
  square is an edge.
* The simplex on the other side of a face contains the vertices of the face and not the opposite
  vertex.  The neighbours of a triangle and of a tetrahedron.
-/

namespace Published2.Kuhn.ComplexSanity

open Equiv Published3

variable {N n : ℕ}

/-! ### The complex -/

/-- A nonempty finite set of lattice points is a face when any two of its points are comparable in
the coordinatewise order and all of them are vertices of one of the cubes. -/
theorem mem_complex_iff {C : Set (Fin N → ℤ)} {s : Finset (Fin N → ℤ)} : s ∈ complex C ↔
    s.Nonempty ∧ (∀ v ∈ s, ∀ w ∈ s, v ≤ w ∨ w ≤ v) ∧ ∃ c ∈ C, ∀ v ∈ s, v ∈ Set.Icc c (c + 1) := by
  constructor
  · rintro ⟨⟨hne, h⟩, hc⟩
    exact ⟨hne, fun v hv w hw => (h v hv w hw).1, hc⟩
  · rintro ⟨hne, h, c, hc, hsc⟩
    refine ⟨⟨hne, fun v hv w hw => ⟨h v hv w hw, fun i => abs_le.2 ?_⟩⟩, c, hc, hsc⟩
    have h₁ : c i ≤ v i ∧ v i ≤ c i + 1 := ⟨(hsc v hv).1 i, (hsc v hv).2 i⟩
    have h₂ : c i ≤ w i ∧ w i ≤ c i + 1 := ⟨(hsc w hw).1 i, (hsc w hw).2 i⟩
    omega

/-- The complex of all cubes is the Kuhn triangulation of the space. -/
theorem complex_univ :
    complex Set.univ = (kuhnTriangulation (Fin N)).toPreAbstractSimplicialComplex := by
  refine PreAbstractSimplicialComplex.ext (Set.ext fun s => ⟨fun h => h.1, fun h => ⟨h, ?_⟩⟩)
  choose u hu hu' using fun i => s.exists_min_image (fun v => v i) h.1
  refine ⟨fun i => u i i, trivial, fun v hv => ⟨fun i => hu' i v hv, fun i => ?_⟩⟩
  have := (abs_le.1 ((h.2 v hv _ (hu i)).2 i)).2
  simp only [Pi.add_apply, Pi.one_apply]
  omega

theorem monotone_kuhnVertex (σ : Perm (Fin N)) : Monotone (kuhnVertex σ) := fun a b hab i => by
  unfold kuhnVertex
  split_ifs with h₁ h₂
  · rfl
  · exact absurd (h₁.trans_le hab) h₂
  · exact zero_le_one
  · rfl

/-- The simplices into which the cubes are cut are faces. -/
theorem simplex_mem_complex {C : Set (Fin N → ℤ)} {c : Fin N → ℤ} (hc : c ∈ C)
    (σ : Perm (Fin N)) : Finset.univ.image (fun k => c + kuhnVertex σ k) ∈ complex C := by
  refine mem_complex_iff.2 ⟨Finset.univ_nonempty.image _, ?_, c, hc, ?_⟩ <;>
    simp only [Finset.mem_image, Finset.mem_univ, true_and]
  · rintro _ ⟨a, rfl⟩ _ ⟨b, rfl⟩
    exact (le_total a b).imp (fun h => add_le_add_right (monotone_kuhnVertex σ h) c)
      fun h => add_le_add_right (monotone_kuhnVertex σ h) c
  · rintro _ ⟨k, rfl⟩
    refine ⟨le_add_of_nonneg_right fun i => ?_, add_le_add_right (fun i => ?_) c⟩ <;>
      unfold kuhnVertex <;> split_ifs <;> simp

/-- One diagonal of a square is an edge of its triangulation, and the other is not. -/
theorem diagonal_mem_complex : {![0, 0], ![1, 1]} ∈ complex {(0 : Fin 2 → ℤ)} ∧
    {![1, 0], ![0, 1]} ∉ complex {(0 : Fin 2 → ℤ)} := by
  simp only [mem_complex_iff]
  refine ⟨⟨Finset.insert_nonempty _ _, ?_, 0, rfl, ?_⟩, fun ⟨_, h, _⟩ => ?_⟩
  · simp [Pi.le_def, Fin.forall_fin_two]
  · simp [Pi.le_def, Fin.forall_fin_two]
  · simp [Pi.le_def, Fin.forall_fin_two] at h

/-- An edge between two vertices of different cubes is no face. -/
theorem gap_notMem_complex : {![1], ![2]} ∉ complex {![0], (![2] : Fin 1 → ℤ)} := by
  rintro ⟨-, c, rfl | rfl, h⟩
  · have := (h ![2] (by simp)).2 0
    simp at this
  · have := (h ![1] (by simp)).1 0
    simp at this

/-! ### The pivoting rule -/

theorem pivot_zero (c : Fin (n + 1) → ℤ) (σ : Perm (Fin (n + 1))) :
    pivot c σ 0 = (c + Pi.single (σ 0) 1, σ * finRotate (n + 1)) :=
  rfl

theorem pivot_last (c : Fin (n + 1) → ℤ) (σ : Perm (Fin (n + 1))) :
    pivot c σ (Fin.last n).succ =
      (c - Pi.single (σ (Fin.last n)) 1, σ * (finRotate (n + 1))⁻¹) := by
  rw [pivot, Fin.cases_succ, Fin.lastCases_last]

theorem pivot_succ (c : Fin (n + 1) → ℤ) (σ : Perm (Fin (n + 1))) (k : Fin n) :
    pivot c σ k.castSucc.succ = (c, σ * swap k.castSucc k.succ) := by
  rw [pivot, Fin.cases_succ, Fin.lastCases_castSucc]

theorem kuhnVertex_mul_inv_apply (σ τ : Perm (Fin N)) (k : Fin (N + 1)) (t : Fin N) :
    kuhnVertex (σ * τ⁻¹) k (σ t) = if (τ t).castSucc < k then 1 else 0 := by
  simp [kuhnVertex, Perm.mul_def, Perm.inv_def]

theorem kuhnVertex_apply (σ : Perm (Fin N)) (k : Fin (N + 1)) (t : Fin N) :
    kuhnVertex σ k (σ t) = if t.castSucc < k then 1 else 0 := by
  simp [kuhnVertex]

/-- The simplex on the other side of a face contains the vertices of the face. -/
theorem vertex_mem_pivot (c : Fin (n + 1) → ℤ) (σ : Perm (Fin (n + 1))) {k j : Fin (n + 2)}
    (h : j ≠ k) : ∃ i, (pivot c σ k).1 + kuhnVertex (pivot c σ k).2 i = c + kuhnVertex σ j := by
  induction k using Fin.cases with
  | zero =>
    obtain ⟨j, rfl⟩ := Fin.exists_succ_eq.2 h
    refine ⟨j.castSucc, funext fun i => ?_⟩
    obtain ⟨t, rfl⟩ := ((finRotate (n + 1)).trans σ).surjective i
    have ht := kuhnVertex_apply (σ * finRotate (n + 1)) j.castSucc t
    rw [pivot_zero]
    simp only [Pi.add_apply, Equiv.trans_apply, Perm.mul_apply, kuhnVertex_apply, Pi.single_apply,
      σ.injective.eq_iff, add_assoc] at ht ⊢
    rw [ht]
    congr 1
    induction t using Fin.lastCases with
    | last => simp [Fin.le_last]
    | cast s => simp [Fin.succ_ne_zero]
  | succ k =>
    induction k using Fin.lastCases with
    | last =>
      obtain ⟨j, rfl⟩ := Fin.exists_castSucc_eq.2 h
      refine ⟨j.succ, funext fun i => ?_⟩
      obtain ⟨t, rfl⟩ := σ.surjective i
      rw [pivot_last]
      simp only [Pi.add_apply, Pi.sub_apply, kuhnVertex_mul_inv_apply, kuhnVertex_apply,
        Pi.single_apply, σ.injective.eq_iff]
      induction t using Fin.lastCases with
      | last => simp [Fin.le_last]
      | cast s => simp [Fin.castSucc_ne_last]
    | cast k =>
      refine ⟨j, funext fun i => ?_⟩
      obtain ⟨t, rfl⟩ := σ.surjective i
      rw [pivot_succ, ← swap_inv]
      simp only [Pi.add_apply, kuhnVertex_mul_inv_apply, kuhnVertex_apply]
      refine congrArg _ (if_congr ?_ rfl rfl)
      have hj := Fin.val_ne_of_ne h
      rw [swap_apply_def]
      simp only [Fin.lt_def, Fin.val_castSucc, Fin.val_succ] at hj ⊢
      split_ifs with h1 h2
      · subst h1
        simp only [Fin.val_castSucc, Fin.val_succ]
        omega
      · subst h2
        simp only [Fin.val_castSucc, Fin.val_succ]
        omega
      · rfl

/-- The simplex on the other side of a face does not contain the opposite vertex. -/
theorem vertex_notMem_pivot (c : Fin (n + 1) → ℤ) (σ : Perm (Fin (n + 1))) (k i : Fin (n + 2)) :
    (pivot c σ k).1 + kuhnVertex (pivot c σ k).2 i ≠ c + kuhnVertex σ k := by
  intro h
  induction k using Fin.cases with
  | zero =>
    have h0 := congrFun h (σ 0)
    rw [pivot_zero] at h0
    simp only [Pi.add_apply, kuhnVertex, Pi.single_eq_same, Fin.not_lt_zero, if_false] at h0
    split_ifs at h0 <;> omega
  | succ k =>
    induction k using Fin.lastCases with
    | last =>
      have h0 := congrFun h (σ (Fin.last n))
      rw [pivot_last] at h0
      simp only [Pi.add_apply, Pi.sub_apply, kuhnVertex_apply, kuhnVertex_mul_inv_apply,
        Pi.single_eq_same] at h0
      simp at h0
      split_ifs at h0 <;> omega
    | cast k =>
      have h0 := congrFun h (σ k.castSucc)
      have h1 := congrFun h (σ k.succ)
      rw [pivot_succ, ← swap_inv] at h0 h1
      simp only [Pi.add_apply, kuhnVertex_apply, kuhnVertex_mul_inv_apply, swap_apply_left,
        swap_apply_right, Fin.lt_def, Fin.val_castSucc, Fin.val_succ] at h0 h1
      split_ifs at h0 h1 <;> omega

/-- The neighbours of the triangle with the vertices `(0, 0)`, `(1, 0)`, `(1, 1)`: the triangle
`(1, 0)`, `(1, 1)`, `(2, 1)`, the other triangle of the same square, and the triangle `(0, -1)`,
`(0, 0)`, `(1, 0)`. -/
theorem pivot_triangle : pivot (0 : Fin 2 → ℤ) 1 =
    ![(![1, 0], swap 0 1), (0, swap 0 1), (![0, -1], swap 0 1)] := by
  decide

/-- The neighbours of the tetrahedron with the vertices `(0, 0, 0)`, `(0, 1, 0)`, `(0, 1, 1)`,
`(1, 1, 1)`. -/
theorem pivot_tetrahedron : pivot (0 : Fin 3 → ℤ) (finRotate 3) =
    ![(![0, 1, 0], finRotate 3 * finRotate 3), (0, finRotate 3 * swap 0 1),
      (0, finRotate 3 * swap 1 2), (![-1, 0, 0], 1)] := by
  decide

end Published2.Kuhn.ComplexSanity
