import Canon.RepresentationTheory.Categorification.TwoKacMoody.QuantumGroup
import Mathlib.Algebra.Lie.Matrix
import Mathlib.Algebra.Ring.Int.Field

noncomputable section

namespace KacMoodyOverInt

open Matrix.RootDatum

/-- The Cartan matrix `(2)` of `sl₂`. -/
abbrev cartanSl2 : Matrix Unit Unit ℤ := Matrix.of fun _ _ => 2

/-- The `SL₂` root datum: `X = ℤ`, `Y = ℤ^*`, simple root `α = 2`, simple coroot `α^∨ = id`. -/
def sl2Datum : cartanSl2.RootDatum ℤ (Module.Dual ℤ ℤ) where
  isGeneralizedCartan := ⟨fun _ => rfl, fun _ _ h => (h (Subsingleton.elim _ _)).elim,
    fun _ _ => Iff.rfl⟩
  free_X := inferInstance
  finite_X := inferInstance
  free_Y := inferInstance
  finite_Y := inferInstance
  pairing := LinearMap.id
  isPerfPair := inferInstance
  simpleRoot := fun _ => 2
  simpleCoroot := fun _ => LinearMap.id
  injective_simpleRoot := Function.injective_of_subsingleton _
  injective_simpleCoroot := Function.injective_of_subsingleton _
  pairing_simpleCoroot_simpleRoot := fun _ _ => rfl

attribute [local instance 100] LieRing.ofAssociativeRing

/-- The defining assignment of `sl₂` over a commutative ring `R`: `e ↦ E₁₂`, `f ↦ E₂₁`,
`h_y ↦ y(1) (E₁₁ - E₂₂)`. -/
def sl2Assign (R : Type*) [CommRing R] :
    KacMoodyGen Unit (Module.Dual ℤ ℤ) → Matrix (Fin 2) (Fin 2) R
  | .H y => ((y 1 : ℤ) : R) • !![1, 0; 0, -1]
  | .E _ => !![0, 1; 0, 0]
  | .F _ => !![0, 0; 1, 0]

/-- Over every commutative ring `R`, the defining representation of `sl₂` kills every relation of
the Kac–Moody algebra of the `SL₂` root datum. -/
theorem relations_le_ker (R : Type*) [CommRing R] :
    (LieSubmodule.lieSpan R _ (sl2Datum.kacMoodyRelations R) :
        LieIdeal R (FreeLieAlgebra R _)) ≤ (FreeLieAlgebra.lift R (sl2Assign R)).ker := by
  rw [LieSubmodule.lieSpan_le]
  have hy : ∀ y : Module.Dual ℤ ℤ, y 2 = 2 * y 1 := fun y => by
    simpa using y.map_smul (2 : ℤ) 1
  rintro r (⟨y, y', rfl⟩ | ⟨y, y', rfl⟩ | ⟨y, i, rfl⟩ | ⟨y, i, rfl⟩ | ⟨i, j, rfl⟩ |
    ⟨i, j, hij, rfl⟩ | ⟨i, j, hij, rfl⟩)
  · simp only [SetLike.mem_coe, LieHom.mem_ker]
    ext a b
    fin_cases a <;> fin_cases b <;> simp [sl2Assign]
  · simp only [SetLike.mem_coe, LieHom.mem_ker]
    ext a b
    fin_cases a <;> fin_cases b <;> simp [sl2Assign, Ring.lie_def] <;> ring
  · simp only [SetLike.mem_coe, LieHom.mem_ker]
    ext a b
    fin_cases a <;> fin_cases b <;> simp [sl2Assign, sl2Datum, Ring.lie_def, hy] <;> ring
  · simp only [SetLike.mem_coe, LieHom.mem_ker]
    ext a b
    fin_cases a <;> fin_cases b <;> simp [sl2Assign, sl2Datum, Ring.lie_def, hy] <;> ring
  · simp only [SetLike.mem_coe, LieHom.mem_ker]
    simp [sl2Assign, sl2Datum, Ring.lie_def]
  · exact absurd (Subsingleton.elim i j) hij
  · exact absurd (Subsingleton.elim i j) hij

/-- Over every nontrivial commutative ring `R`, the generator `e` of the Kac–Moody algebra of the
`SL₂` root datum is not `0`: it acts as `E₁₂ ≠ 0` in the defining representation. -/
theorem gen_E_ne_zero (R : Type*) [CommRing R] [Nontrivial R] :
    KacMoodyAlgebra.gen sl2Datum R (.E ()) ≠ 0 := by
  intro h
  unfold KacMoodyAlgebra.gen at h
  rw [LieSubmodule.Quotient.mk_eq_zero'] at h
  have h2 := relations_le_ker R h
  rw [LieHom.mem_ker, FreeLieAlgebra.lift_of_apply] at h2
  have h3 := congrFun (congrFun h2 0) 1
  simp [sl2Assign] at h3

/-- The instance: the Kac–Moody algebra of the `SL₂` root datum over `ℤ`, where `e ≠ 0`. -/
theorem gen_E_ne_zero_int : KacMoodyAlgebra.gen sl2Datum ℤ (.E ()) ≠ 0 :=
  gen_E_ne_zero ℤ

/-- The assumption that the width drops fails at this instance: the coefficient ring `ℤ` is not a
field. -/
theorem int_not_isField : ¬ IsField ℤ :=
  Int.not_isField

/-- The two facts together: over `ℤ`, which is not a field, the Kac–Moody algebra of the `SL₂`
root datum is defined and its generator `e` is not `0`. -/
theorem witness : KacMoodyAlgebra.gen sl2Datum ℤ (.E ()) ≠ 0 ∧ ¬ IsField ℤ :=
  ⟨gen_E_ne_zero_int, int_not_isField⟩

/-- The field case: over the field `ℚ` the same algebra has `e ≠ 0`. -/
theorem printed_case : KacMoodyAlgebra.gen sl2Datum ℚ (.E ()) ≠ 0 ∧ IsField ℚ :=
  ⟨gen_E_ne_zero ℚ, Field.toIsField ℚ⟩

end KacMoodyOverInt
