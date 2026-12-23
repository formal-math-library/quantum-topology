import Mathlib.Data.Real.Basic
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Matrix.Notation
import Canon.Cluster.CartanCounterpart
import Canon.GroupTheory.Coxeter.WeylElement
import Canon.Soergel.RootRealization

/-!
# Tests for the Cartan realization of a Cartan datum

Its Cartan matrix, and that of the Kac–Moody root data of the same matrix; the roots form a basis
and the simple reflections act on them by `α_j ↦ α_j - a_ij α_i`; in finite type the coroots form a
basis, in type `A₁⁽¹⁾` they do not.
-/

namespace QuantumGroup.CartanDatum.RootRealizationTests

open Module

variable {k : Type*} [CommRing k] {n : ℕ} (C : CartanDatum (Fin n))

/-- The Cartan matrix of the realization is that of the datum: `⟨α_i^∨, α_j⟩ = a_ij`. -/
theorem cartanMatrix_rootRealization :
    (C.rootRealization k).cartanMatrix = C.cartan.map (fun a => (a : k)) :=
  rfl

/-- The roots are a basis of the dual: the coordinates of a vector are its values on them. -/
theorem exists_basis_root :
    ∃ b : Basis (Fin n) k (Dual k (Fin n → k)), ∀ j, b j = (C.rootRealization k).root j := by
  refine ⟨(Pi.basisFun k (Fin n)).dualBasis, fun j => ?_⟩
  refine LinearMap.ext fun v => ?_
  rw [Basis.dualBasis_apply, Pi.basisFun_repr]
  rfl

/-- The roots are linearly independent. -/
theorem linearIndependent_root [Nontrivial k] :
    LinearIndependent k (C.rootRealization k).root := by
  obtain ⟨b, hb⟩ := exists_basis_root (k := k) C
  exact (funext hb : ⇑b = _) ▸ b.linearIndependent

/-- Dually to the reflection of `h` in `α_i`, the root `α_j` goes to `α_j - a_ij α_i`. -/
theorem root_comp_preReflection (i j : Fin n) :
    (C.rootRealization k).root j ∘ₗ
        preReflection ((C.rootRealization k).coroot i) ((C.rootRealization k).root i) =
      (C.rootRealization k).root j - (C.cartan i j : k) • (C.rootRealization k).root i := by
  refine LinearMap.ext fun v => ?_
  change v j - v i * (C.cartan i j : k) = v j - (C.cartan i j : k) * v i
  ring

/-- The realization has the Cartan matrix of the realization of any Kac–Moody root datum with the
same Cartan matrix. -/
theorem pairing_eq_cartanRealization {X : Type*} [AddCommGroup X] [Module.Free ℤ X]
    [Module.Finite ℤ X] (D : KacMoodyRootDatum (Fin n) X) (h : D.cartan = C.cartan)
    (i j : Fin n) :
    (D.cartanRealization k).root j ((D.cartanRealization k).coroot i) =
      (C.rootRealization k).root j ((C.rootRealization k).coroot i) := by
  change Dual.baseChange k (Dual.eval ℤ X (D.root j)) ((1 : k) ⊗ₜ[ℤ] D.coroot i) =
    (C.cartan i j : k)
  simp [Dual.baseChange_apply_tmul, Dual.eval_apply, D.coroot_root, h]

/-- In finite type, in characteristic zero, the coroots form a basis: the realization is the
reflection representation. -/
theorem isMinimal_of_finiteType {K : Type*} [Field K] [CharZero K]
    (hfin : C.cartan.IsFiniteTypeCartan) : (C.rootRealization K).IsMinimal := by
  have hdet : C.cartan.det ≠ 0 := by
    have h := hfin.2 Finset.univ
    have e : C.cartan.submatrix (fun i : (Finset.univ : Finset (Fin n)) => (i : Fin n))
        (fun i : (Finset.univ : Finset (Fin n)) => (i : Fin n)) =
        C.cartan.submatrix (Equiv.subtypeUnivEquiv Finset.mem_univ)
          (Equiv.subtypeUnivEquiv Finset.mem_univ) := rfl
    rw [e, Matrix.det_submatrix_equiv_self] at h
    exact h.ne'
  have hA : IsUnit (C.cartan.map (fun a => (a : K))) := by
    rw [Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero]
    rw [show (C.cartan.map fun a => (a : K)).det = ((C.cartan.det : ℤ) : K) from
      ((Int.castRingHom K).map_det C.cartan).symm]
    exact_mod_cast hdet
  have hli : LinearIndependent K (C.rootRealization K).coroot :=
    Matrix.linearIndependent_rows_of_isUnit hA
  exact ⟨hli, hli.span_eq_top_of_card_eq_finrank' (by simp)⟩

/-- A datum of type `A₁⁽¹⁾`. -/
def datumAffine : CartanDatum (Fin 2) where
  cartan := !![2, -2; -2, 2]
  d := fun _ => 1
  cartan_diag := by decide
  cartan_nonpos i j h := by fin_cases i <;> fin_cases j <;> simp_all
  d_pos := by decide
  symm := by decide

/-- A datum of type `B₂` with `a 0 1 = -2` and `a 1 0 = -1`. -/
def datumB : CartanDatum (Fin 2) where
  cartan := !![2, -2; -1, 2]
  d := ![1, 2]
  cartan_diag := by decide
  cartan_nonpos i j h := by fin_cases i <;> fin_cases j <;> simp_all
  d_pos := by decide
  symm := by decide

/-- Two Cartan numbers of type `B₂`, told apart. -/
theorem pairing_B2 :
    (datumB.rootRealization ℚ).root 1 ((datumB.rootRealization ℚ).coroot 0) = -2 ∧
      (datumB.rootRealization ℚ).root 0 ((datumB.rootRealization ℚ).coroot 1) = -1 := by
  constructor
  · change ((datumB.cartan 0 1 : ℤ) : ℚ) = -2
    simp [datumB]
  · change ((datumB.cartan 1 0 : ℤ) : ℚ) = -1
    simp [datumB]

/-- In type `A₁⁽¹⁾` the roots are independent and the coroots are not. -/
theorem affine_root_coroot :
    LinearIndependent ℚ (datumAffine.rootRealization ℚ).root ∧
      ¬ LinearIndependent ℚ (datumAffine.rootRealization ℚ).coroot := by
  refine ⟨linearIndependent_root datumAffine, fun h => ?_⟩
  have h2 := Fintype.linearIndependent_iff.1 h (fun _ => 1) ?_ 0
  · exact one_ne_zero h2
  · refine funext fun j => ?_
    rw [Fin.sum_univ_two]
    change (1 : ℚ) * ((datumAffine.cartan 0 j : ℤ) : ℚ) + 1 * ((datumAffine.cartan 1 j : ℤ) : ℚ) = 0
    fin_cases j <;> simp [datumAffine]

/-- The realization is not minimal in type `A₁⁽¹⁾`. -/
theorem not_isMinimal_affine : ¬ (datumAffine.rootRealization ℚ).IsMinimal :=
  fun h => affine_root_coroot.2 h.1

end QuantumGroup.CartanDatum.RootRealizationTests
