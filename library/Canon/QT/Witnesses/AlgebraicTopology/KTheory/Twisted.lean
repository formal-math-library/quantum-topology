import Canon.AlgebraicTopology.KTheory.Twisted
import Mathlib.Analysis.Complex.Circle
import Mathlib.Data.Fin.VecNotation

namespace QT.Witnesses.AlgebraicTopology.KTheory.Twisted

/-- The Pauli matrix `σₓ`. -/
def sigmaX : Matrix (Fin 2) (Fin 2) ℂ := !![0, 1; 1, 0]

/-- The Pauli matrix `σ_z`. -/
def sigmaZ : Matrix (Fin 2) (Fin 2) ℂ := !![1, 0; 0, -1]

theorem sigmaX_mul_self : sigmaX * sigmaX = 1 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [sigmaX]

theorem sigmaZ_mul_self : sigmaZ * sigmaZ = 1 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [sigmaZ]

/-- `σₓ` as an element of `GL(2, ℂ)`. -/
def unitX : GL (Fin 2) ℂ := ⟨sigmaX, sigmaX, sigmaX_mul_self, sigmaX_mul_self⟩

/-- `σ_z` as an element of `GL(2, ℂ)`. -/
def unitZ : GL (Fin 2) ℂ := ⟨sigmaZ, sigmaZ, sigmaZ_mul_self, sigmaZ_mul_self⟩

/-- The Pauli projective representation `ρ(a, b) = σₓ^a σ_z^b` of `(ℤ/2)²`. -/
def pauli (a : ZMod 2 × ZMod 2) : GL (Fin 2) ℂ := unitX ^ a.1.val * unitZ ^ a.2.val

theorem zmod2_one_add_one : (1 + 1 : ZMod 2) = 0 := rfl

theorem zmod2_val_one : (1 : ZMod 2).val = 1 := rfl

theorem zmod2_cases (s : ZMod 2) : s = 0 ∨ s = 1 := by
  revert s; decide

/-- The sign character `ℤ/2 → ℂˣ`, `s ↦ (-1)^s`. -/
def sign (s : ZMod 2) : ℂˣ := (-1) ^ s.val

theorem sign_add (s t : ZMod 2) : sign (s + t) = sign s * sign t := by
  rcases zmod2_cases s with rfl | rfl <;> rcases zmod2_cases t with rfl | rfl <;>
    simp [sign, zmod2_one_add_one, zmod2_val_one]

/-- The Heisenberg 2-cocycle `ω((a₁, b₁), (a₂, b₂)) = (-1)^{b₁ a₂}` of `(ℤ/2)²`. -/
def heisenberg (a b : ZMod 2 × ZMod 2) : ℂˣ := sign (a.2 * b.1)

/-- The Pauli matrices form a projective representation with multiplier `heisenberg`. -/
theorem pauli_mul (a b : ZMod 2 × ZMod 2) :
    ((pauli a * pauli b : GL (Fin 2) ℂ) : Matrix (Fin 2) (Fin 2) ℂ) =
      (heisenberg a b : ℂ) • (pauli (a + b) : Matrix (Fin 2) (Fin 2) ℂ) := by
  obtain ⟨a₁, a₂⟩ := a
  obtain ⟨b₁, b₂⟩ := b
  rcases zmod2_cases a₁ with rfl | rfl <;> rcases zmod2_cases a₂ with rfl | rfl <;>
    rcases zmod2_cases b₁ with rfl | rfl <;> rcases zmod2_cases b₂ with rfl | rfl <;>
    ext i j <;> fin_cases i <;> fin_cases j <;>
    simp [pauli, heisenberg, sign, unitX, unitZ, sigmaX, sigmaZ, Matrix.mul_apply,
      Fin.sum_univ_two, zmod2_one_add_one, zmod2_val_one]

/-- The scalar cocycle `c_{ijk} = ω(j - i, k - j)` on the four-chart cover of the circle. -/
def pauliCocycle :
    CechTwoCocycle (X := Circle) (fun _ : ZMod 2 × ZMod 2 ↦ (Set.univ : Set Circle)) :=
  ⟨fun i j k _ ↦ heisenberg (j - i) (k - j), fun _ _ _ ↦ continuousOn_const,
    fun i j k l _ _ ↦ by
      simp only [heisenberg, ← sign_add, Prod.fst_sub, Prod.snd_sub]
      congr 1
      ring⟩

/-- The rank-2 projective bundle on the circle presented on the cover by four charts indexed by
`(ℤ/2)²`, with lifted transition functions the Pauli matrices `g_{ij} = ρ(j - i)` and scalar
defect the Heisenberg cocycle `c_{ijk} = (-1)^{(j - i)₂ (k - j)₁}`. -/
def pauliProjectiveBundle :
    ProjectiveBundleCocycle Circle (ZMod 2 × ZMod 2) (fun _ ↦ Set.univ) 2 where
  isOpen _ := isOpen_univ
  iUnion_eq := Set.iUnion_const _
  g i j _ := pauli (j - i)
  continuousOn_g _ _ := continuousOn_const
  cocycle := pauliCocycle
  g_mul_g i j k _ _ := by
    rw [← Units.val_mul, pauli_mul]
    simp only [pauliCocycle, sub_add_sub_cancel']

/-- The scalar defect of `pauliProjectiveBundle` is not identically `1`: `σ_z σₓ = -σₓ σ_z`. -/
theorem pauliProjectiveBundle_cocycle_ne_one :
    ∃ i j k x, pauliProjectiveBundle.cocycle.1 i j k x ≠ 1 :=
  ⟨0, (0, 1), (1, 1), 1, by
    simp [pauliProjectiveBundle, pauliCocycle, heisenberg, sign, zmod2_val_one]⟩

end QT.Witnesses.AlgebraicTopology.KTheory.Twisted

