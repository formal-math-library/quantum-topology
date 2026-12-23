import Canon.Hopf.CoendProduct
import Canon.Lemmas.Hopf.DualBraidedIntegral
import Canon.Lemmas.Hopf.QuantumTrace
import Canon.Lemmas.Hopf.Sweedler
import Canon.Published.Hopf.ClassFunctions

/-!
# Tests for the class functions on a Hopf algebra

The class functions are the forms with `f (x y) = f (y S²(x))`. Characters and quantum characters of
representations are examples. On a group algebra they are the class functions of the group, and on
Sweedler's algebra they are a plane. When `A` has a universal R-matrix, the class functions commute,
and their product is also that of the braided Hopf algebra of functions on `A`.
-/

namespace Published.Hopf

open Coalgebra HopfAlgebra TensorProduct

section Membership

variable {R A : Type*} [CommSemiring R] [Semiring A] [HopfAlgebra R A]

/-- Property. The class functions are the linear forms with `f (x y) = f (y S²(x))`. -/
theorem mem_classFunctions_iff (f : _root_.Hopf.Dual R A) :
    f ∈ classFunctions R A ↔ ∀ x y : A, f (x * y) = f (y * antipode R (antipode R x)) :=
  _root_.Hopf.map_adjoint_eq_counit_smul_iff (_root_.Hopf.Dual.linearEquiv R A f)

/-- Property. If `S² = 1` the class functions are the traces. -/
theorem mem_classFunctions_iff_of_involutive (hS : ∀ x : A, antipode R (antipode R x) = x)
    (f : _root_.Hopf.Dual R A) :
    f ∈ classFunctions R A ↔ ∀ x y : A, f (x * y) = f (y * x) := by
  simp only [mem_classFunctions_iff, hS]

/-- Example. A character of the algebra `A` is a class function. -/
theorem character_mem_classFunctions (χ : A →ₐ[R] R) :
    (_root_.Hopf.Dual.linearEquiv R A).symm χ.toLinearMap ∈ classFunctions R A := by
  intro x y
  change χ (_root_.Hopf.adjoint R x y) = counit x * χ y
  have h := congrArg χ (sum_mul_antipode_eq_algebraMap_counit (ℛ R x))
  rw [map_sum, AlgHom.commutes] at h
  rw [_root_.Hopf.adjoint_eq_sum, map_sum, ← Algebra.algebraMap_self_apply (counit x), ← h,
    Finset.sum_mul]
  exact Finset.sum_congr rfl fun i _ => by rw [map_mul, map_mul, map_mul, mul_right_comm]

/-- Example. If the square of the antipode is the conjugation by a group-like element `g`, the
quantum character `x ↦ tr (g x)` of a representation is a class function. -/
theorem quantumCharacter_mem_classFunctions {V : Type*} [AddCommMonoid V] [Module R V]
    [Module.Free R V] [Module.Finite R V] {g : A} (hg : _root_.Hopf.IsPivotalElem R g)
    (ρ : A →ₐ[R] Module.End R V) :
    (_root_.Hopf.Dual.linearEquiv R A).symm (_root_.Hopf.quantumCharacter ρ g) ∈
      classFunctions R A :=
  hg.isAdInvariant_quantumCharacter ρ

end Membership

section Group

variable {R G : Type*} [CommSemiring R] [Group G]

/-- Example. On the group algebra of a group the class functions are the functions that take the
same value on conjugate elements. -/
theorem mem_classFunctions_group_iff (f : _root_.Hopf.Dual R (MonoidAlgebra R G)) :
    f ∈ classFunctions R (MonoidAlgebra R G) ↔
      ∀ g h : G, f (MonoidAlgebra.of R G (g * h * g⁻¹)) = f (MonoidAlgebra.of R G h) :=
  _root_.Hopf.isAdInvariant_monoidAlgebra_iff _

/-- Non-example. On the group algebra of the symmetric group on three letters a form with different
values on two transpositions is not a class function. -/
theorem notMem_classFunctions_perm
    (f : _root_.Hopf.Dual ℚ (MonoidAlgebra ℚ (Equiv.Perm (Fin 3))))
    (h1 : f (MonoidAlgebra.of ℚ _ (Equiv.swap 0 1)) = 1)
    (h2 : f (MonoidAlgebra.of ℚ _ (Equiv.swap 0 2)) = 0) :
    f ∉ classFunctions ℚ (MonoidAlgebra ℚ (Equiv.Perm (Fin 3))) := by
  intro h
  have h3 := (mem_classFunctions_group_iff f).1 h (Equiv.swap 1 2) (Equiv.swap 0 1)
  rw [show Equiv.swap (1 : Fin 3) 2 * Equiv.swap 0 1 * (Equiv.swap (1 : Fin 3) 2)⁻¹ =
    Equiv.swap 0 2 by decide, h1, h2] at h3
  exact zero_ne_one h3

/-- Value. On the group algebra of a group the product of class functions is the pointwise one. -/
theorem mul_apply_group (f f' : classFunctions R (MonoidAlgebra R G)) (g : G) :
    (f * f').1 (MonoidAlgebra.of R G g) =
      f.1 (MonoidAlgebra.of R G g) * f'.1 (MonoidAlgebra.of R G g) := by
  change LinearMap.mul' R R (TensorProduct.map _ _ (comul (MonoidAlgebra.of R G g))) = _
  rw [(MonoidAlgebra.isGroupLikeElem_of g).comul_eq_tmul_self]
  rfl

end Group

section RMatrix

variable {k A : Type*} [Field k] [Ring A] [HopfAlgebra k A] {𝓡 : A ⊗[k] A}

/-- Property. When `A` has a universal R-matrix, the product of two class functions is also their
product in the braided Hopf algebra of functions on `A`, the dual of the braided Hopf algebra on
`A`. -/
theorem coendMul_eq_mul (h𝓡 : _root_.Hopf.IsUniversalRMatrix k 𝓡) (f g : classFunctions k A) :
    _root_.Hopf.coendMul 𝓡 (_root_.Hopf.Dual.linearEquiv k A f.1)
        (_root_.Hopf.Dual.linearEquiv k A g.1) =
      _root_.Hopf.Dual.linearEquiv k A (f * g).1 := by
  ext x
  have h1 (Z : A ⊗[k] A) (φ ψ : A →ₗ[k] k) : LinearMap.mul' k k (TensorProduct.map ψ φ Z) =
      φ (TensorProduct.lid k A (ψ.rTensor A Z)) := by
    induction Z with
    | zero => simp
    | tmul a b => simp
    | add a b ha hb => simp only [map_add, ha, hb]
  have h2 (Z : A ⊗[k] A) (φ ψ : A →ₗ[k] k) : LinearMap.mul' k k (TensorProduct.map φ ψ Z) =
      φ (TensorProduct.rid k A (ψ.lTensor A Z)) := by
    induction Z with
    | zero => simp
    | tmul a b => simp [mul_comm]
    | add a b ha hb => simp only [map_add, ha, hb]
  change LinearMap.mul' k k (TensorProduct.map _ _ (_root_.Hopf.dualBraidedComul 𝓡 x)) =
    LinearMap.mul' k k (TensorProduct.map _ _ (comul x))
  rw [h1, h𝓡.lid_rTensor_dualBraidedComul g.2, ← h2]
  rfl

/-- Property. When `A` has a universal R-matrix, the class functions commute. -/
theorem mul_comm_of_isUniversalRMatrix (h𝓡 : _root_.Hopf.IsUniversalRMatrix k 𝓡)
    (f g : classFunctions k A) : f * g = g * f := by
  have h2 (Z : A ⊗[k] A) (φ ψ : A →ₗ[k] k) : LinearMap.mul' k k (TensorProduct.map φ ψ Z) =
      φ (TensorProduct.rid k A (ψ.lTensor A Z)) := by
    induction Z with
    | zero => simp
    | tmul a b => simp [mul_comm]
    | add a b ha hb => simp only [map_add, ha, hb]
  refine Subtype.ext ((_root_.Hopf.Dual.linearEquiv k A).injective ?_)
  rw [← coendMul_eq_mul h𝓡]
  ext x
  change LinearMap.mul' k k (TensorProduct.map _ _ (_root_.Hopf.dualBraidedComul 𝓡 x)) =
    LinearMap.mul' k k (TensorProduct.map _ _ (comul x))
  rw [h2, h𝓡.rid_lTensor_dualBraidedComul f.2, ← h2]
  rfl

end RMatrix

section Sweedler

open _root_.Hopf.Sweedler

/-- Example. On Sweedler's algebra the class functions are the forms that vanish on `x` and `g x`,
the combinations of the two characters. -/
theorem mem_classFunctions_sweedler_iff (f : _root_.Hopf.Dual ℚ (_root_.Hopf.Sweedler ℚ)) :
    f ∈ classFunctions ℚ (_root_.Hopf.Sweedler ℚ) ↔ f x = 0 ∧ f gx = 0 := by
  have hf (a : _root_.Hopf.Sweedler ℚ) :
      f a = a.coeffOne * f 1 + a.coeffG * f g + a.coeffX * f x + a.coeffGX * f gx := by
    conv_lhs => rw [eq_sum a]
    simp only [map_add, map_smul, smul_eq_mul]
  rw [mem_classFunctions_iff]
  constructor
  · intro h
    have h1 := h x 1
    have h2 := h gx 1
    rw [antipode_antipode_apply, hf, hf (1 * _)] at h1 h2
    norm_num at h1 h2
    constructor <;> linarith
  · rintro ⟨h1, h2⟩ a b
    rw [hf, hf (b * _), antipode_antipode_apply, h1, h2]
    simp
    ring

/-- Non-example. On Sweedler's algebra the coordinate along `x` is not a class function. -/
theorem coeffX_notMem_classFunctions_sweedler :
    (_root_.Hopf.Dual.linearEquiv ℚ (_root_.Hopf.Sweedler ℚ)).symm coeffXLin ∉
      classFunctions ℚ (_root_.Hopf.Sweedler ℚ) := fun h =>
  one_ne_zero (α := ℚ) ((mem_classFunctions_sweedler_iff _).1 h).1

end Sweedler

end Published.Hopf
