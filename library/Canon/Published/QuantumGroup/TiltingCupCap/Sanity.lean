/-
Tests for the cup and the cap of the fundamental tilting module of quantum `sl₂`.
-/
import Canon.Lemmas.QuantumSl2.TiltingDual
import Canon.Published.QuantumGroup.TiltingCupCap
import Canon.QuantumSl2.GraphicalBasis

/-!
# Tests for the cup and the cap

The cup spans the morphisms from the unit to the tensor square of the fundamental tilting module,
the cap those from the tensor square to the unit, and the loop is `-(q + q⁻¹)`.  The cup is a
multiple of the member of the graphical basis for two points.  The self-duality identifies the dual
module with `V` by `v⁰ ↦ -v₁`, `v¹ ↦ q⁻¹ v₀`.
-/

namespace Published.QuantumGroup.TiltingCupCapSanity

open CategoryTheory MonoidalCategory QuantumSl2 fundamentalTilting

open scoped Kronecker

universe u

variable {k : Type u} [Field k] (q : kˣ)

/-- Value. The closed loop, the cup followed by the cap, is `-(q + q⁻¹)`. -/
theorem cup_comp_cap : cup q ≫ cap q = (-((q : k) + (q : k)⁻¹)) • 𝟙 (𝟙_ (TiltingCat q)) := by
  refine ObjectProperty.hom_ext _ (LusztigModule.hom_ext (WeightModuleB.hom_ext ?_))
  change capMatrix q * cupMatrix q =
    (-((q : k) + (q : k)⁻¹)) • (1 : Matrix Unit Unit k)
  ext ⟨⟩ ⟨⟩
  simp [capMatrix, cupMatrix, Matrix.mul_apply, Fintype.sum_prod_type, add_comm]

/-- Property. Every morphism from the unit to `V ⊗ V` is a multiple of the cup. -/
theorem exists_eq_smul_cup (f : 𝟙_ (TiltingCat q) ⟶ fundamentalTilting q ⊗ fundamentalTilting q) :
    ∃ c : k, f = c • cup q := by
  let M : Matrix (Fin 2 × Fin 2) Unit k := f.hom.1.1
  have hM : ∀ i j, M (i, j) () ≠ 0 → (![1, -1] : Fin 2 → ℤ) i + (![1, -1] : Fin 2 → ℤ) j = 0 :=
    fun i j h => WeightModuleB.hom_wt f.hom.1 h
  have h00 : M (0, 0) () = 0 := by_contra fun h => by simpa using hM 0 0 h
  have h11 : M (1, 1) () = 0 := by_contra fun h => by simpa using hM 1 1 h
  have hE : M * (0 : Matrix Unit Unit k) =
      ((!![0, 1; 0, 0] : Matrix (Fin 2) (Fin 2) k) ⊗ₖ
          (Matrix.diagonal fun i => ((q ^ (![1, -1] i : ℤ) : kˣ) : k) : Matrix (Fin 2) (Fin 2) k) +
        (1 : Matrix (Fin 2) (Fin 2) k) ⊗ₖ (!![0, 1; 0, 0] : Matrix (Fin 2) (Fin 2) k)) * M :=
    WeightModuleB.hom_mul_E f.hom.1
  have h := congrFun₂ hE (0, 0) ()
  simp only [Matrix.zero_apply, Matrix.mul_apply, Fintype.sum_prod_type] at h
  have h01 : M (0, 1) () = -((q : k) * M (1, 0) ()) := by
    simp [Matrix.one_apply] at h
    linear_combination -h
  refine ⟨(q : k) * M (1, 0) (),
    ObjectProperty.hom_ext _ (LusztigModule.hom_ext (WeightModuleB.hom_ext ?_))⟩
  change M = ((q : k) * M (1, 0) ()) • cupMatrix q
  ext ⟨i, j⟩ ⟨⟩
  fin_cases i <;> fin_cases j <;> simp [cupMatrix, h00, h11, h01]
  rw [mul_right_comm, mul_inv_cancel₀ q.ne_zero, one_mul]

/-- Property. Every morphism from `V ⊗ V` to the unit is a multiple of the cap. -/
theorem exists_eq_smul_cap (f : fundamentalTilting q ⊗ fundamentalTilting q ⟶ 𝟙_ (TiltingCat q)) :
    ∃ c : k, f = c • cap q := by
  let M : Matrix Unit (Fin 2 × Fin 2) k := f.hom.1.1
  have hM : ∀ i j, M () (i, j) ≠ 0 → 0 = (![1, -1] : Fin 2 → ℤ) i + (![1, -1] : Fin 2 → ℤ) j :=
    fun i j h => WeightModuleB.hom_wt f.hom.1 h
  have h00 : M () (0, 0) = 0 := by_contra fun h => by simpa using hM 0 0 h
  have h11 : M () (1, 1) = 0 := by_contra fun h => by simpa using hM 1 1 h
  have hE : M * ((!![0, 1; 0, 0] : Matrix (Fin 2) (Fin 2) k) ⊗ₖ
          (Matrix.diagonal fun i => ((q ^ (![1, -1] i : ℤ) : kˣ) : k) : Matrix (Fin 2) (Fin 2) k) +
        (1 : Matrix (Fin 2) (Fin 2) k) ⊗ₖ (!![0, 1; 0, 0] : Matrix (Fin 2) (Fin 2) k)) =
      (0 : Matrix Unit Unit k) * M :=
    WeightModuleB.hom_mul_E f.hom.1
  have h := congrFun₂ hE () (1, 1)
  simp only [Matrix.zero_apply, Matrix.mul_apply, Fintype.sum_prod_type] at h
  have h01 : M () (0, 1) = -((q : k) * M () (1, 0)) := by
    simp [Matrix.one_apply] at h
    have hq : (q : k) ≠ 0 := q.ne_zero
    field_simp at h
    linear_combination h
  refine ⟨-M () (1, 0),
    ObjectProperty.hom_ext _ (LusztigModule.hom_ext (WeightModuleB.hom_ext ?_))⟩
  change M = (-M () (1, 0)) • capMatrix q
  ext ⟨⟩ ⟨i, j⟩
  fin_cases i <;> fin_cases j <;> simp [capMatrix, h00, h11, h01, mul_comm]

/-- Link. The cup sends `1` to `q⁻¹` times the member of the graphical basis of the invariants of
`V ⊗ V`. -/
theorem cup_apply (a : Spider.CrossinglessMatching (2 * 1)) (i j : Fin 2) :
    (cup q).hom.1.1 (i, j) () = (q : k)⁻¹ * graphicalBasis q 1 a (i, (j, ())) := by
  have h0 : a.partner 0 = 1 := by
    have := a.ne_self 0
    generalize a.partner 0 = x at this
    revert x
    decide
  have h1 : a.partner 1 = 0 := by
    have := a.ne_self 1
    generalize a.partner 1 = x at this
    revert x
    decide
  have e : (∏ l : Fin (2 * 1), if l < a.partner l then
      cupEntry q ((![i, j] : Fin 2 → Fin 2) l) ((![i, j] : Fin 2 → Fin 2) (a.partner l)) else 1) =
      cupEntry q i j := by
    refine (Fin.prod_univ_two _).trans ?_
    rw [h0, h1]
    simp
  have hL : graphicalBasis q 1 a (i, (j, ())) = cupEntry q i j := e
  rw [hL]
  change cupMatrix q (i, j) () = _
  fin_cases i <;> fin_cases j <;> simp [cupMatrix, cupEntry]

/-- Value. The isomorphism from the dual module to `V` that the self-duality gives sends the dual
basis vectors `v⁰` and `v¹` to `-v₁` and `q⁻¹ v₀`. -/
theorem rightDualIso_exactPairing :
    (rightDualIso (inferInstance : ExactPairing (fundamentalTilting q) (fundamentalTilting q)ᘁ)
      (exactPairing q)).hom.hom.1.1 = (!![0, (q : k)⁻¹; -1, 0] : Matrix (Fin 2) (Fin 2) k) := by
  change (1 : Matrix (Fin 2) (Fin 2) k).submatrix id (Equiv.punitProd _) *
      ((Matrix.of fun _ p => if p.1 = p.2 then 1 else 0 : Matrix Unit (Fin 2 × Fin 2) k) ⊗ₖ
        (1 : Matrix (Fin 2) (Fin 2) k)) *
      ((1 : Matrix ((Fin 2 × Fin 2) × Fin 2) ((Fin 2 × Fin 2) × Fin 2) k).submatrix id
        (Equiv.prodAssoc _ _ _).symm) *
      ((1 : Matrix (Fin 2) (Fin 2) k) ⊗ₖ
        ((1 : Matrix (Fin 2) (Fin 2) k) ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) k))) *
      ((1 : Matrix (Fin 2) (Fin 2) k) ⊗ₖ cupMatrix q) *
      (1 : Matrix (Fin 2 × Unit) (Fin 2 × Unit) k).submatrix id (Equiv.prodPUnit _).symm = _
  rw [Matrix.one_kronecker_one, Matrix.one_kronecker_one, Matrix.mul_one]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [cupMatrix, Matrix.mul_apply, Fintype.sum_prod_type, Matrix.one_apply]

end Published.QuantumGroup.TiltingCupCapSanity
