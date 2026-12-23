import Canon.RingTheory.ClusterAlgebra.MatrixType.Sanity

open Matrix ClusterAlgebra ClusterAlgebra.ExchangePattern CartanMatrix.RankTwo
open ClusterAlgebra.MatrixTypeSanity
namespace ClusterAlgebra.MatrixTypeSanity

/-- FST's simply-laced clause (types `A_n`, `D_n`, `E₆`, `E₇`, `E₈`): the Cartan matrix of a label
is simply laced exactly for the labels `A`, `D`, `E`; the
labels `B`, `C`, `F₄`, `G₂` are not simply laced.
Catalogue: qt-def-cluster-type-cartan-killing-type-of-a-cluster-algebra. -/
theorem clusterDynkinType_isSimplyLaced_iff (T : CartanMatrix.ClusterDynkinType) :
    T.cartanMatrix.2.IsSimplyLaced ↔
      (∃ n h, T = .A n h) ∨ (∃ n h, T = .D n h) ∨ T = .E₆ ∨ T = .E₇ ∨ T = .E₈ := by
  cases T with
  | A n h => exact iff_of_true (CartanMatrix.isSimplyLaced_A n) (Or.inl ⟨n, h, rfl⟩)
  | B n h =>
    refine iff_of_false (fun hs => ?_) (by simp)
    replace hs : (CartanMatrix.C n).IsSimplyLaced := hs
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by omega⟩
    have key := hs (show (⟨m + 1, by omega⟩ : Fin (m + 2)) ≠ ⟨m, by omega⟩ by simp)
    simp [CartanMatrix.C] at key
    split_ifs at key <;> simp_all <;> omega
  | C n h =>
    refine iff_of_false (fun hs => ?_) (by simp)
    replace hs : (CartanMatrix.B n).IsSimplyLaced := hs
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 3 := ⟨n - 3, by omega⟩
    have key := hs (show (⟨m + 1, by omega⟩ : Fin (m + 3)) ≠ ⟨m + 2, by omega⟩ by simp)
    simp [CartanMatrix.B] at key
  | D n h => exact iff_of_true (CartanMatrix.isSimplyLaced_D n) (Or.inr (Or.inl ⟨n, h, rfl⟩))
  | E₆ => simpa [CartanMatrix.ClusterDynkinType.cartanMatrix] using CartanMatrix.isSimplyLaced_E₆
  | E₇ => simpa [CartanMatrix.ClusterDynkinType.cartanMatrix] using CartanMatrix.isSimplyLaced_E₇
  | E₈ => simpa [CartanMatrix.ClusterDynkinType.cartanMatrix] using CartanMatrix.isSimplyLaced_E₈
  | F₄ =>
    simpa [CartanMatrix.ClusterDynkinType.cartanMatrix] using CartanMatrix.not_isSimplyLaced_F₄
  | G₂ =>
    simpa [CartanMatrix.ClusterDynkinType.cartanMatrix] using CartanMatrix.not_isSimplyLaced_G₂

/-- Values of `cycleExchangeMatrix` on and below FST's `n ≥ 3`: at `n = 3`,
`s = (1, 1, 1)`, it is `B(Γ)` of the cyclically oriented triangle
`0 → 1 → 2 → 0`; below `3` it still returns a matrix: at `n = 2` the Kronecker double edge for
`s = (1, -1)` and `0` for `s = (1, 1)` (the two edges cancel); at `n = 1` the zero matrix for
every `s`.
Catalogue: qt-def-cluster-algebra-of-affine-type-tilde-a-n1-n2. -/
theorem cycleExchangeMatrix_values :
    cycleExchangeMatrix ![1, 1, 1] = !![0, 1, -1; -1, 0, 1; 1, -1, 0] ∧
      cycleExchangeMatrix ![1, -1] = !![0, 2; -2, 0] ∧
      cycleExchangeMatrix ![1, 1] = (0 : Matrix (Fin 2) (Fin 2) ℤ) ∧
      ∀ s : Fin 1 → ℤ, cycleExchangeMatrix s = 0 := by
  refine ⟨by decide, by decide, by decide, fun s => ?_⟩
  ext i j
  fin_cases i
  fin_cases j
  simp [cycleExchangeMatrix]

end ClusterAlgebra.MatrixTypeSanity
