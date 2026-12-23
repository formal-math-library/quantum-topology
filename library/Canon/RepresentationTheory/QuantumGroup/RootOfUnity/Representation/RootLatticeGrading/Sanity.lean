import Canon.RepresentationTheory.QuantumGroup.RootOfUnity.Representation.RootLatticeGrading
import Canon.Models.DrinfeldJimboSl2
import Canon.Models.LusztigSl2
import Canon.Models.FrobeniusQuotientSl2

noncomputable section

namespace RootLatticeGradingSanity

open QuantumGroup QuantumGroup.DrinfeldJimbo

section General

variable (k : Type*) [Field k] {ι : Type*} [Fintype ι] [DecidableEq ι] (A P C : Matrix ι ι ℤ)

omit [Fintype ι] in
/-- In the free algebra, `E_i F_i - F_i E_i` has degree `0` (a reading with `|F_i| = α_i` would
give `2α_i`), and `E_i K_μ F_j` has degree `α_i - α_j`: the free pieces multiply. -/
theorem freeGradedPiece_examples (i j : ι) (μ : ι → ℤ) :
    ((FreeAlgebra.ι (RatFunc _) (.E i : Generator _ _)) *
        (FreeAlgebra.ι (RatFunc _) (.F i : Generator _ _)) -
        (FreeAlgebra.ι (RatFunc _) (.F i : Generator _ _)) *
        (FreeAlgebra.ι (RatFunc _) (.E i : Generator _ _)) :
        FreeAlgebra (RatFunc k) (Generator ι ι)) ∈
        freeGradedPiece k 0 ∧
      ((FreeAlgebra.ι (RatFunc _) (.E i : Generator _ _)) *
          (FreeAlgebra.ι (RatFunc _) (.K μ : Generator _ _)) *
          (FreeAlgebra.ι (RatFunc _) (.F j : Generator _ _)) :
          FreeAlgebra (RatFunc k) (Generator ι ι)) ∈
        freeGradedPiece k (Pi.single i 1 - Pi.single j 1) := by
  obtain ⟨hEi, hFi, hK⟩ := generators_mem_freeGradedPiece (k := k) i μ
  obtain ⟨-, hFj, -⟩ := generators_mem_freeGradedPiece (k := k) j μ
  refine ⟨Submodule.sub_mem _ ?_ ?_, ?_⟩
  · exact mem_freeGradedPiece_of_eq (SetLike.mul_mem_graded hEi hFi) (add_neg_cancel _)
  · exact mem_freeGradedPiece_of_eq (SetLike.mul_mem_graded hFi hEi) (neg_add_cancel _)
  · exact mem_freeGradedPiece_of_eq (SetLike.mul_mem_graded (SetLike.mul_mem_graded hEi hK) hFj)
      (by rw [add_zero, sub_eq_add_neg])

end General

section Sl2

open RootDatumSl2 DrinfeldJimboSl2

/-- The simple root `α = e_()` of `SL₂` in simple-root coordinates. -/
abbrev alphaSl2 : Unit → ℤ := Pi.single () 1

/-- At `SL₂` the relation `[E, F] = (v - v⁻¹)⁻¹ (K_α - K_α⁻¹)` is homogeneous: both sides lie in
one free piece, and that piece is of degree `0` (the left side is `E F - F E`, of degree
`α - α`). -/
theorem sl2_rel_E_F_homogeneous :
    ∃ μ, ((FreeAlgebra.ι (RatFunc _) (.E () : Generator _ _)) *
        (FreeAlgebra.ι (RatFunc _) (.F () : Generator _ _)) -
        (FreeAlgebra.ι (RatFunc _) (.F () : Generator _ _)) *
        (FreeAlgebra.ι (RatFunc _) (.E () : Generator _ _)) :
        FreeAlgebra (RatFunc ℚ) (Generator Unit Unit)) ∈ freeGradedPiece ℚ μ ∧
      ((((RatFunc.X : RatFunc ℚ) - RatFunc.X⁻¹)⁻¹ •
          ((FreeAlgebra.ι (RatFunc _) (.K ((1 : Matrix Unit Unit ℤ) ()) : Generator _ _)) -
              (FreeAlgebra.ι (RatFunc _) (.K (-(1 : Matrix Unit Unit ℤ) ()) : Generator _ _)))) :
        FreeAlgebra (RatFunc ℚ) (Generator Unit Unit)) ∈ freeGradedPiece ℚ μ := by
  obtain ⟨μ, hx, hy⟩ := rel_mem_freeGradedPiece gramSl2 gramSl2 (1 : Matrix Unit Unit ℤ)
    (Rel.E_F (k := ℚ) (A := gramSl2) (P := gramSl2) (C := 1) () ())
  refine ⟨μ, hx, ?_⟩
  have hA : gramSl2 () () / 2 = 1 := rfl
  simp only [if_true, hA, zpow_one, zpow_neg, Units.val_inv_eq_inv_val] at hy
  exact hy

end Sl2

section Sl3

/-- The Gram matrix of `SL₃`, `((2, -1), (-1, 2))`. -/
abbrev gramSl3 : Matrix (Fin 2) (Fin 2) ℤ := !![2, -1; -1, 2]

/-- At `SL₃`, `a_01 = -1`, so the Serre exponent is `1 - a_01 = 2` and the Serre element
`∑_r (-1)^r [2, r] E_0^{2-r} E_1 E_0^r` lies in the free piece of degree `2α_0 + α_1` (a reading
that cut the exponent at `1` would give `α_0 + α_1`). -/
theorem sl3_serre_mem :
    serre ℚ gramSl3 (fun i => FreeAlgebra.ι (RatFunc _) (.E i : Generator _ _)) 0 1 ∈
      freeGradedPiece ℚ (2 • Pi.single (0 : Fin 2) 1 + Pi.single 1 1) := by
  have h := serre_mem_freeGradedPiece (k := ℚ) gramSl3
    (fun i => (generators_mem_freeGradedPiece (k := ℚ) i 0).1) 0 1
  have hn : (1 - 2 * gramSl3 0 1 / gramSl3 0 0).toNat = 2 := by decide
  rwa [hn] at h

end Sl3

section Counit

variable (k : Type*) [Field k] {ι : Type*} [Fintype ι] [DecidableEq ι] (A P C : Matrix ι ι ℤ)

/-- `ε(E_i F_j + K_μ - F_i) = 1` and `ε(v² K_μ) = v²`: the counit computed on a sum and on a
scalar multiple (a reading with `ε(K_μ) = v^{μ}` or `ε` linear over `k` only would fail). -/
theorem counitChar_examples (i j : ι) (μ : ι → ℤ) :
    counitChar k A P C (E i * F j + K μ - F i) = 1 ∧
      counitChar k A P C ((RatFunc.X ^ 2 : RatFunc k) • K μ) = RatFunc.X ^ 2 := by
  obtain ⟨hE, -, hK⟩ := counitChar_generators k A P C i μ
  obtain ⟨-, hFj, -⟩ := counitChar_generators k A P C j μ
  obtain ⟨-, hFi, -⟩ := counitChar_generators k A P C i μ
  refine ⟨?_, ?_⟩
  · rw [map_sub, map_add, map_mul, hE, hFj, hK, hFi, zero_mul, zero_add, sub_zero]
  · rw [map_smul, hK, smul_eq_mul, mul_one]

end Counit

end RootLatticeGradingSanity
