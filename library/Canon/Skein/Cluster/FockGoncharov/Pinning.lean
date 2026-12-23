import Canon.Skein.Teichmuller.FockGoncharov.TotalPositivity
import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.Data.Fintype.Lattice
import Mathlib.GroupTheory.Commutator.Basic
import Mathlib.GroupTheory.Coxeter.Length

open Matrix MatrixGroups

namespace Matrix.SpecialLinearGroup

variable {R : Type*} [CommRing R]

/-- The upper unipotent `(1 a; 0 1) ∈ SL₂(R)`, Mathlib's transvection `1 + a E₀₁`, sent to
`x_i(a)` by `φ_i`.
See more: fock-goncharov-moduli-local-systems, §2.2, prose, following [L1].
Catalogue: qt-def-pinning-pinglage. -/
def upperUnipotent (a : R) : SL(2, R) := transvection (zero_ne_one : (0 : Fin 2) ≠ 1) a

/-- The lower unipotent `(1 0; b 1) ∈ SL₂(R)`, Mathlib's transvection `1 + b E₁₀`, sent to
`y_i(b)` by `φ_i`.
See more: fock-goncharov-moduli-local-systems, §2.2, prose, following [L1].
Catalogue: qt-def-pinning-pinglage. -/
def lowerUnipotent (b : R) : SL(2, R) := transvection (one_ne_zero : (1 : Fin 2) ≠ 0) b

/-- The diagonal `(t 0; 0 t⁻¹) ∈ SL₂(R)`, sent to `χ_i(t)` by `φ_i`.
See more: fock-goncharov-moduli-local-systems, §2.2, prose, following [L1].
Catalogue: qt-def-pinning-pinglage. -/
def diagonalUnit (t : Rˣ) : SL(2, R) :=
  ⟨!![(t : R), 0; 0, ((t⁻¹ : Rˣ) : R)],
    by simp only [det_fin_two_of, mul_zero, sub_zero, Units.mul_inv]⟩

/-- The matrix of `upperUnipotent a` is `(1 a; 0 1)`.
See more: fock-goncharov-moduli-local-systems, §2.2, prose, following [L1].
Catalogue: qt-def-pinning-pinglage. -/
@[simp] theorem coe_upperUnipotent (a : R) :
    ((upperUnipotent a : SL(2, R)) : Matrix (Fin 2) (Fin 2) R) = !![1, a; 0, 1] := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp only [upperUnipotent, Fin.isValue, Fin.zero_eta, Fin.mk_one, transvection_coe, add_apply,
      Nat.reduceAdd, ne_eq, one_apply_eq, one_apply_ne,
      zero_ne_one, one_ne_zero, and_false, and_true, and_self, not_false_eq_true,
      single_apply_of_ne, single_apply_same, add_zero, zero_add, of_apply, cons_val',
      cons_val_zero, cons_val_one, cons_val_fin_one]

/-- The matrix of `lowerUnipotent b` is `(1 0; b 1)`.
See more: fock-goncharov-moduli-local-systems, §2.2, prose, following [L1].
Catalogue: qt-def-pinning-pinglage. -/
@[simp] theorem coe_lowerUnipotent (b : R) :
    ((lowerUnipotent b : SL(2, R)) : Matrix (Fin 2) (Fin 2) R) = !![1, 0; b, 1] := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp only [lowerUnipotent, Fin.isValue, Fin.zero_eta, Fin.mk_one, transvection_coe, add_apply,
      Nat.reduceAdd, ne_eq, one_apply_eq, one_apply_ne,
      zero_ne_one, one_ne_zero, and_false, and_true, and_self, not_false_eq_true,
      single_apply_of_ne, single_apply_same, add_zero, zero_add, of_apply, cons_val',
      cons_val_zero, cons_val_one, cons_val_fin_one]

/-- The matrix of `diagonalUnit t` is `(t 0; 0 t⁻¹)`.
See more: fock-goncharov-moduli-local-systems, §2.2, prose, following [L1].
Catalogue: qt-def-pinning-pinglage. -/
@[simp] theorem coe_diagonalUnit (t : Rˣ) : ((diagonalUnit t : SL(2, R)) :
    Matrix (Fin 2) (Fin 2) R) = !![(t : R), 0; 0, ((t⁻¹ : Rˣ) : R)] := rfl

/-- `SL₂(R)` is a group of matrices, whose entries are polynomials in themselves. -/
theorem exists_linear_id {I : Type*} : ∃ (n : ℕ) (ρ : SL(2, R) →* Matrix (Fin n) (Fin n) R),
    Function.Injective ρ ∧ ∀ (_ : I) r c, ∃ P : MvPolynomial (Fin 2 × Fin 2) R,
      ∀ g : SL(2, R), ρ (MonoidHom.id _ g) r c = MvPolynomial.eval (fun q => g q.1 q.2) P := by
  refine ⟨2, coeMonoidHom, coeMonoidHom_injective, fun _ r c => ⟨.X (r, c), fun g => ?_⟩⟩
  rw [MvPolynomial.eval_X]
  rfl

/-- The element `y(1) x(-1) y(1)` of `SL₂(R)`, whose image under `φ_i` is `s_i`.
See more: fock-goncharov-moduli-local-systems, §2.3, prose.
Catalogue: qt-con-standard-representatives-of-weyl-group-elements-via-a-pinnin. -/
def weylElement : SL(2, R) := lowerUnipotent 1 * upperUnipotent (-1) * lowerUnipotent 1

end Matrix.SpecialLinearGroup

/-- The longest element `w₀` of a finite Coxeter group: an element of maximal length.
See more: fock-goncharov-moduli-local-systems, §2.3, prose, unnumbered.
Catalogue: qt-con-the-element-s-g-as-the-square-of-the-standard-representative. -/
noncomputable def CoxeterSystem.longestElement {B W : Type*} [Group W] [Finite W]
    {M : CoxeterMatrix B} (cs : CoxeterSystem M W) : W :=
  (Finite.exists_max cs.length).choose

open Matrix.SpecialLinearGroup
