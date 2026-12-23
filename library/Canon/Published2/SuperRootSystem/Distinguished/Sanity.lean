/-
Tests for the distinguished simple roots of the basic classical Lie superalgebras.
-/
import Canon.Published2.LieSuper.Chevalley
import Canon.Published2.SuperRootSystem.Distinguished
import Mathlib.LinearAlgebra.BilinearForm.Basic
import Mathlib.LinearAlgebra.Matrix.Cartan

/-!
# Tests for the distinguished simple roots and their Gram matrices

The Gram matrices of small Lie superalgebras are computed.  They are symmetrisations of the Cartan
matrices in Kac's table.  Without odd roots they are the Cartan matrices of types `A` and `D`.
-/

namespace Published2.SuperRootSystem.DistinguishedSanity

open ClassicalRoots LieSuper

/-- **Value.** The Gram matrix of `sl(2|1)`. -/
theorem gramSl_one_zero : gramSl 1 0 = !![2, -1; -1, 0] := by
  decide

/-- **Value.** The Gram matrix of `sl(2|2)`: the odd root has square length `0`, and the even roots
before and after it have square lengths of opposite signs. -/
theorem gramSl_one_one : gramSl 1 1 = !![2, -1, 0; -1, 0, 1; 0, 1, -2] := by
  decide

/-- **Value.** The Gram matrix of `osp(2|2)`. -/
theorem gramOspTwo_one : gramOspTwo 1 = !![0, 2; 2, -4] := by
  decide

/-- **Value.** The Gram matrix of `osp(2|4)`. -/
theorem gramOspTwo_two : gramOspTwo 2 = !![0, 1, 0; 1, -2, 2; 0, 2, -4] := by
  decide

/-- **Value.** The Gram matrix of `osp(4|2)`: the odd root is joined to two even roots, which are
orthogonal to each other. -/
theorem gramOspEven_two_one : gramOspEven 2 1 = !![0, -1, -1; -1, 2, 0; -1, 0, 2] := by
  decide

/-- **Link.** Without odd roots the Gram matrix of the simple roots of type `D` is the Cartan
matrix. -/
theorem gramOspEven_four_zero : gramOspEven 4 0 = CartanMatrix.D 4 := by
  decide

/-- **Link.** In a frame of vectors of square length `1` the Gram matrix of the simple roots of type
`A` is the Cartan matrix. -/
theorem gram_simpleRootA :
    gram (fun _ => 1) (simpleRootA fun k : Fin 5 => Pi.single k 1) = CartanMatrix.A 4 := by
  decide

/-- **Property.** A Gram matrix is symmetric. -/
theorem gram_isSymm {ι : Type*} {n : ℕ} (s : Fin n → ℤ) (α : ι → Fin n → ℤ) :
    (gram s α).IsSymm := by
  ext i j
  change ∑ k, s k * α j k * α i k = ∑ k, s k * α i k * α j k
  exact Finset.sum_congr rfl fun k _ => mul_right_comm _ _ _

/-- **Property.** The simple roots of type `A` are roots of type `A`. -/
theorem simpleRootA_mem {M : Type*} [AddCommGroup M] {r : ℕ} (w : Fin (r + 1) → M) (i : Fin r) :
    simpleRootA w i ∈ typeA w :=
  ⟨i.castSucc, i.succ, i.castSucc_lt_succ.ne, rfl⟩

/-- **Property.** The simple roots of type `D` in a frame of at least two vectors are roots of type
`D`. -/
theorem simpleRootD_mem {M : Type*} [AddCommGroup M] {n : ℕ} (w : Fin (n + 2) → M)
    (i : Fin (n + 2)) :
    simpleRootD w i ∈ typeD w := by
  rw [simpleRootD]
  split_ifs with h
  · exact ⟨i, ⟨i + 1, h⟩, fun h' => by simpa using congrArg Fin.val h', 1, -1,
      by simp [sub_eq_add_neg]⟩
  · exact ⟨⟨i - 1, by omega⟩, i, fun h' => by
      have := congrArg Fin.val h'
      simp at this
      omega, 1, 1, by simp⟩

/-- **Value.** For vectors `ε_1`, `ε_2`, `ε_3`, `δ` with the scalar products of the root system
`G(3)` the Gram matrix of `δ + ε_1`, `ε_2`, `ε_3 - ε_2` is the one of `G(3)`. -/
theorem gramGThree_eq {V : Type*} [AddCommGroup V] (B : LinearMap.BilinForm ℤ V)
    (ε : Fin 3 → V) (δ : V) (h : ∀ i j, B (ε i) (ε j) = 1 - if i = j then 3 else 0) (hδ : B δ δ = 2)
    (h0 : ∀ i, B (ε i) δ = 0 ∧ B δ (ε i) = 0) (i j : Fin 3) :
    B (![δ + ε 0, ε 1, ε 2 - ε 1] i) (![δ + ε 0, ε 1, ε 2 - ε 1] j) = gramGThree i j := by
  fin_cases i <;> fin_cases j <;> simp [gramGThree, h, hδ, h0]

/-- **Link.** The Gram matrix of `G(3)` is a symmetrisation of the Cartan matrix in Kac's table. -/
theorem isSymmetrization_gramGThree :
    IsSymmetrization !![(0 : ℚ), 1, 0; -1, 2, -3; 0, -1, 2] (gramGThree.map (↑)) := by
  refine ⟨?_, ![1, -1, -1 / 3], ?_, ?_⟩
  · ext i j
    fin_cases i <;> fin_cases j <;> simp [gramGThree]
  · intro i
    fin_cases i <;> norm_num
  · intro i j
    fin_cases i <;> fin_cases j <;> norm_num [gramGThree]

/-- **Link.** The Gram matrix of `osp(2|4)` is a symmetrisation of the Cartan matrix in Kac's
table. -/
theorem isSymmetrization_gramOspTwo :
    IsSymmetrization !![(0 : ℚ), 1, 0; -1, 2, -2; 0, -1, 2] ((gramOspTwo 2).map (↑)) := by
  rw [gramOspTwo_two]
  refine ⟨?_, ![1, -1, -1 / 2], ?_, ?_⟩
  · ext i j
    fin_cases i <;> fin_cases j <;> simp
  · intro i
    fin_cases i <;> norm_num
  · intro i j
    fin_cases i <;> fin_cases j <;> norm_num

end Published2.SuperRootSystem.DistinguishedSanity
