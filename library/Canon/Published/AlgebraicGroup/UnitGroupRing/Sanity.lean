import Canon.Published.AlgebraicGroup.UnitGroupRing
import Mathlib.Algebra.QuadraticAlgebra.Defs
import Mathlib.LinearAlgebra.Matrix.Kronecker
import Mathlib.LinearAlgebra.Matrix.MvPolynomial
import Mathlib.LinearAlgebra.Matrix.StdBasis
import Mathlib.RingTheory.MvPolynomial.Homogeneous
import Mathlib.RingTheory.Norm.Basic

/-!
# Tests for the norm form and the coordinate ring of the unit group

* The value of the norm form at a point is the norm (`aeval_normForm`, `eval_normForm`); it is
  homogeneous of degree the rank (`isHomogeneous_normForm`), and for a field extension it has only
  the trivial zero (`eval_normForm_eq_zero_iff`).
* The coordinate ring represents the units (`unitsEquiv`, natural by `unitsEquiv_comp`), and does
  not depend on the basis (`nonempty_algEquiv`).
* Examples: the base ring (`normForm_singleton`), quadratic algebras (`normForm_quadraticAlgebra`)
  and matrices (`normForm_matrix`).
-/

namespace Published.AlgebraicGroup.UnitGroupRingSanity

open scoped TensorProduct
open MvPolynomial

variable {R : Type*} [CommRing R] {A : Type*} [Ring A] [Algebra R A] {ι : Type*} [Fintype ι]
  (b : Module.Basis ι R A)

/-- The norm of the element with coordinates `s` over a commutative algebra `S`. -/
theorem norm_sum_tmul [DecidableEq ι] {S : Type*} [CommRing S] [Algebra R S] (s : ι → S) :
    Algebra.norm S (∑ k, s k ⊗ₜ[R] b k) =
      Matrix.det (Matrix.of fun i j => ∑ k, s k * algebraMap R S (b.repr (b k * b j) i)) := by
  rw [Algebra.norm_eq_matrix_det (b.baseChange S)]
  congr 1
  ext i j
  rw [Algebra.leftMulMatrix_eq_repr_mul]
  simp [Finset.sum_mul, Algebra.smul_def, mul_comm]

/-- The value of the norm form at a point is the norm of the element with these coordinates. -/
theorem aeval_normForm {S : Type*} [CommRing S] [Algebra R S] (s : ι → S) :
    aeval s (normForm b) = Algebra.norm S (∑ k, s k ⊗ₜ[R] b k) := by
  classical
  rw [normForm, norm_sum_tmul, norm_sum_tmul, AlgHom.map_det]
  congr 1
  ext i j
  simp [algebraMap_eq]

/-- An element of an algebra with a finite basis is a unit exactly when its norm is a unit. -/
theorem isUnit_iff {S : Type*} [CommRing S] {B : Type*} [Ring B] [Algebra S B]
    [Module.Free S B] [Module.Finite S B] (x : B) : IsUnit x ↔ IsUnit (Algebra.norm S x) := by
  refine ⟨fun h => h.map _, fun h => ?_⟩
  rw [Algebra.norm_apply, ← LinearMap.isUnit_iff_isUnit_det, Module.End.isUnit_iff] at h
  obtain ⟨y, hy⟩ := h.2 1
  refine ⟨⟨x, y, hy, h.1 ?_⟩, rfl⟩
  change x * (y * x) = x * 1
  rw [← mul_assoc, show x * y = 1 from hy, one_mul, mul_one]

/-- An element of `S ⊗ A` in terms of its coordinates. -/
theorem sum_repr_tmul {S : Type*} [CommRing S] [Algebra R S] (u : S ⊗[R] A) :
    ∑ k, (b.baseChange S).repr u k ⊗ₜ[R] b k = u := by
  refine Eq.trans (Finset.sum_congr rfl fun k _ => ?_) ((b.baseChange S).sum_repr u)
  rw [Module.Basis.baseChange_apply, TensorProduct.smul_tmul', smul_eq_mul, mul_one]

/-- A homomorphism from the ring on a polynomial. -/
theorem apply_algebraMap {S : Type*} [CommRing S] [Algebra R S] (φ : UnitGroupRing b →ₐ[R] S)
    (p : MvPolynomial ι R) : φ (algebraMap _ _ p) =
      aeval (fun k => φ (algebraMap _ _ (X k : MvPolynomial ι R))) p := by
  have h : φ.comp (IsScalarTower.toAlgHom R (MvPolynomial ι R) (UnitGroupRing b)) =
      aeval (fun k => φ (algebraMap _ _ (X k : MvPolynomial ι R))) :=
    MvPolynomial.algHom_ext fun k => by simp
  exact AlgHom.congr_fun h p

/-- The norm form at the coordinates of a unit. -/
theorem isUnit_aeval {S : Type*} [CommRing S] [Algebra R S] (u : (S ⊗[R] A)ˣ)
    (y : Submonoid.powers (normForm b)) :
    IsUnit (aeval (fun k => (b.baseChange S).repr (u : S ⊗[R] A) k) (y : MvPolynomial ι R)) := by
  obtain ⟨_, n, rfl⟩ := y
  change IsUnit (aeval _ (normForm b ^ n))
  rw [map_pow, aeval_normForm, sum_repr_tmul]
  exact (u.isUnit.map _).pow n

/-- The ring represents the units: a homomorphism to a commutative algebra `S` is an invertible
element of `S ⊗ A`, with the images of the coordinates `xᵢ` as coordinates. -/
noncomputable def unitsEquiv (S : Type*) [CommRing S] [Algebra R S] :
    (UnitGroupRing b →ₐ[R] S) ≃ (S ⊗[R] A)ˣ where
  toFun φ := IsUnit.unit (a := ∑ k, φ (algebraMap _ _ (X k : MvPolynomial ι R)) ⊗ₜ[R] b k) (by
    have := Module.Free.of_basis b
    have := Module.Finite.of_basis b
    rw [isUnit_iff (S := S), ← aeval_normForm, ← apply_algebraMap]
    exact (IsLocalization.Away.algebraMap_isUnit (normForm b)).map φ)
  invFun u := IsLocalization.liftAlgHom (isUnit_aeval b u)
  left_inv φ := by
    refine IsLocalization.algHom_ext (Submonoid.powers (normForm b)) ?_
    refine MvPolynomial.algHom_ext fun k => ?_
    classical
    refine (IsLocalization.lift_eq _ _).trans ?_
    simp [Finsupp.single_apply]
    rfl
  right_inv u := by
    refine Units.ext ?_
    rw [IsUnit.unit_spec]
    refine Eq.trans (Finset.sum_congr rfl fun k _ => ?_) (sum_repr_tmul b (u : S ⊗[R] A))
    congr 1
    refine (IsLocalization.lift_eq _ _).trans ?_
    simp

/-- The bijection is natural in the commutative algebra `S`. -/
theorem unitsEquiv_comp {S T : Type*} [CommRing S] [Algebra R S] [CommRing T] [Algebra R T]
    (f : S →ₐ[R] T) (φ : UnitGroupRing b →ₐ[R] S) :
    unitsEquiv b T (f.comp φ) =
      Units.map (Algebra.TensorProduct.map f (AlgHom.id R A)).toMonoidHom (unitsEquiv b S φ) := by
  refine Units.ext ?_
  change ∑ k, _ = Algebra.TensorProduct.map f (AlgHom.id R A) (∑ k, _)
  simp

/-- Every unit of `S ⊗ A` is a point of the coordinate ring. -/
theorem exists_algHom {S : Type*} [CommRing S] [Algebra R S] (u : (S ⊗[R] A)ˣ) :
    ∃ φ : UnitGroupRing b →ₐ[R] S,
      ∑ k, φ (algebraMap _ _ (X k : MvPolynomial ι R)) ⊗ₜ[R] b k = (u : S ⊗[R] A) :=
  ⟨(unitsEquiv b S).symm u, congrArg Units.val ((unitsEquiv b S).apply_symm_apply u)⟩

/-- The ring does not depend on the basis. -/
theorem nonempty_algEquiv {κ : Type*} [Fintype κ] (c : Module.Basis κ R A) :
    Nonempty (UnitGroupRing b ≃ₐ[R] UnitGroupRing c) := by
  let f := (unitsEquiv b _).symm (unitsEquiv c _ (AlgHom.id R (UnitGroupRing c)))
  let g := (unitsEquiv c _).symm (unitsEquiv b _ (AlgHom.id R (UnitGroupRing b)))
  have hf : unitsEquiv b _ f = unitsEquiv c _ (AlgHom.id R _) := Equiv.apply_symm_apply _ _
  have hg : unitsEquiv c _ g = unitsEquiv b _ (AlgHom.id R _) := Equiv.apply_symm_apply _ _
  refine ⟨AlgEquiv.ofAlgHom f g ((unitsEquiv c _).injective ?_) ((unitsEquiv b _).injective ?_)⟩
  · rw [unitsEquiv_comp, hg, ← unitsEquiv_comp, AlgHom.comp_id, hf]
  · rw [unitsEquiv_comp, hf, ← unitsEquiv_comp, AlgHom.comp_id, hg]

/-! ### Properties of the norm form -/

/-- The norm form is homogeneous, of degree the rank of the algebra. -/
theorem isHomogeneous_normForm : (normForm b).IsHomogeneous (Fintype.card ι) := by
  classical
  rw [normForm, norm_sum_tmul, Matrix.det_apply']
  refine IsHomogeneous.sum _ _ _ fun σ _ => ?_
  rw [← zero_add (Fintype.card ι), ← Finset.card_univ, Finset.card_eq_sum_ones]
  refine IsHomogeneous.mul ?_ (IsHomogeneous.prod _ _ _ fun i _ => ?_)
  · exact_mod_cast isHomogeneous_C ι ((σ.sign : ℤ) : R)
  · rw [Matrix.of_apply]
    exact IsHomogeneous.sum _ _ _ fun k _ => (isHomogeneous_X R k).mul (isHomogeneous_C ι _)

/-- The value of the norm form at a point of the base ring is the norm. -/
theorem eval_normForm (r : ι → R) : eval r (normForm b) = Algebra.norm R (∑ k, r k • b k) := by
  classical
  rw [← aeval_eq_eval, aeval_normForm, norm_sum_tmul, Algebra.norm_eq_matrix_det b]
  congr 1
  ext i j
  rw [Algebra.leftMulMatrix_eq_repr_mul]
  simp [Finset.sum_mul]

/-- The norm form of a finite field extension has only the trivial zero. -/
theorem eval_normForm_eq_zero_iff {K L : Type*} [Field K] [Field L] [Algebra K L]
    (e : Module.Basis ι K L) (r : ι → K) : eval r (normForm e) = 0 ↔ r = 0 := by
  have := Module.Finite.of_basis e
  rw [eval_normForm, Algebra.norm_eq_zero_iff]
  refine ⟨fun h => funext (Fintype.linearIndependent_iff.mp e.linearIndependent r h), ?_⟩
  rintro rfl
  simp

/-- The norm form of a nonzero algebra is not invertible as a polynomial, so that the coordinate ring
of the units is not the one of the affine space of all elements. -/
theorem not_isUnit_normForm [Nontrivial R] [Nonempty ι] : ¬ IsUnit (normForm b) := by
  have := Module.Free.of_basis b
  have := Module.Finite.of_basis b
  have := b.repr.symm.injective.nontrivial
  intro h
  have h0 := h.map (eval (0 : ι → R))
  rw [eval_normForm] at h0
  simp at h0

/-! ### Examples -/

/-- The norm form of the base ring is the coordinate, so that its units form the multiplicative
group, with the ring of Laurent polynomials. -/
theorem normForm_singleton : normForm (Module.Basis.singleton Unit R) = X () := by
  rw [normForm, norm_sum_tmul]
  simp

/-- The norm form of a quadratic algebra `R[ω]`, `ω² = a + c ω`, in the basis `1, ω`; for `c = 0` it
is `x₀² - a x₁²`. -/
theorem normForm_quadraticAlgebra (a c : R) :
    normForm (QuadraticAlgebra.basis a c) = X 0 ^ 2 + C c * X 0 * X 1 - C a * X 1 ^ 2 := by
  rw [normForm, norm_sum_tmul, Matrix.det_fin_two]
  have h0 : QuadraticAlgebra.basis a c 0 = 1 := by
    apply (QuadraticAlgebra.basis a c).repr.injective
    ext i
    fin_cases i <;> simp [QuadraticAlgebra.basis_repr_apply, QuadraticAlgebra.re_one,
      QuadraticAlgebra.im_one]
  have h1 : QuadraticAlgebra.basis a c 1 = ⟨0, 1⟩ := by
    apply (QuadraticAlgebra.basis a c).repr.injective
    ext i
    fin_cases i <;> simp [QuadraticAlgebra.basis_repr_apply]
  simp [Fin.sum_univ_two, QuadraticAlgebra.basis_repr_apply, h0, h1, algebraMap_eq,
    QuadraticAlgebra.re_one, QuadraticAlgebra.im_one]
  ring

/-- The norm form of the matrix algebra is a power of the determinant of the general matrix, so
that its unit group is the general linear group. -/
theorem normForm_matrix (n : Type*) [Fintype n] [DecidableEq n] :
    normForm (Matrix.stdBasis R n n) =
      (Matrix.mvPolynomialX n n R).det ^ Fintype.card n := by
  rw [normForm, norm_sum_tmul]
  have h : (Matrix.of fun i j : n × n => ∑ k, (X k : MvPolynomial (n × n) R) *
      algebraMap R _ ((Matrix.stdBasis R n n).repr (Matrix.stdBasis R n n k *
        Matrix.stdBasis R n n j) i)) =
      Matrix.kroneckerMap (· * ·) (Matrix.mvPolynomialX n n R) (1 : Matrix n n _) := by
    ext1 ⟨i, i'⟩ ⟨j, j'⟩
    rw [Matrix.of_apply, Matrix.kroneckerMap_apply, Fintype.sum_prod_type]
    have hr (M : Matrix n n R) : (Matrix.stdBasis R n n).repr M (i, i') = M i i' := rfl
    simp_rw [Matrix.stdBasis_eq_single, hr]
    rw [Finset.sum_eq_single i, Finset.sum_eq_single j]
    · by_cases h : i' = j'
      · subst h; simp
      · simp [h]
    · intro k _ hk
      rw [Matrix.single_mul_single_of_ne _ _ _ _ hk]
      simp
    · simp
    · intro k _ hk
      refine Finset.sum_eq_zero fun l _ => ?_
      by_cases h : l = j
      · subst h
        simp [hk]
      · simp [h]
    · simp
  rw [h, Matrix.det_kronecker]
  simp

end Published.AlgebraicGroup.UnitGroupRingSanity
