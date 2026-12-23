/-
Tests for the classical shadow.
-/
import Canon.RepresentationTheory.ClassicalShadow
import Canon.RepresentationTheory.CentralCharacter.Sanity
import Canon.Lemmas.MatrixRep.ClassicalShadow
import Canon.Lemmas.MatrixRep.Kernel
import Canon.Lemmas.MatrixRep.Module
import Canon.Lemmas.Unicity.AlmostAzumaya
import Mathlib.Analysis.Complex.Polynomial.Basic

/-!
# Tests for `MatrixRep.Irrep.classicalShadow`

The classical shadow of the class of an irreducible representation is the maximal ideal of the
central elements acting by zero; it determines and is determined by the central character.  For
the polynomial ring the classical shadow of the evaluation at a point is that point of the affine
line; for a matrix algebra the classical shadow of the identity representation is the zero ideal.
The classes with a given classical shadow are the classes of the quotient by the ideal which that
maximal ideal generates, and there are at most `r` of them when `r` elements span the algebra over
its centre.  For a commutative algebra of finite type the classical shadow is a bijection onto the
maximal spectrum; for the upper triangular `2 × 2` matrices it is not injective.  For affine almost
Azumaya algebras every point is a classical shadow, and over a dense open set the classical shadow
determines the class.
-/

namespace ClassicalShadowSanity

open MatrixRep

/-- The classical shadow of a class is the point of the maximal spectrum given by the kernel of
the central character of the class. -/
theorem classicalShadow_eq_kerMaximal_centralCharacter {k R : Type*} [Field k] [IsAlgClosed k]
    [Ring R] [Algebra k R] (x : Irrep k R) :
    x.classicalShadow = AlgHom.kerMaximal k (Subalgebra.center k R) x.centralCharacter :=
  Irrep.classicalShadow_eq_kerMaximal x

/-- The classical shadow of the class of an irreducible representation `ρ` with central character
`τ` is the kernel of `τ`. -/
theorem classicalShadow_mk_eq_kerMaximal {k R : Type*} [Field k] [IsAlgClosed k] [Ring R]
    [Algebra k R] {n : ℕ} (ρ : R →ₐ[k] Matrix (Fin n) (Fin n) k) (h : IsIrreducible ρ)
    (τ : Subalgebra.center k R →ₐ[k] k) (hτ : HasCentralCharacter ρ τ) :
    (Irrep.mk ρ h).classicalShadow = AlgHom.kerMaximal k (Subalgebra.center k R) τ :=
  Irrep.classicalShadow_mk ρ h τ hτ

/-- The maximal ideal underlying the classical shadow is the kernel of the central character. -/
theorem asIdeal_classicalShadow {k R : Type*} [Field k] [IsAlgClosed k] [Ring R] [Algebra k R]
    (x : Irrep k R) :
    x.classicalShadow.asIdeal =
      RingHom.ker (x.centralCharacter : Subalgebra.center k R →+* k) := by
  rw [Irrep.classicalShadow_eq_kerMaximal]
  rfl

/-- A central element lies in the classical shadow of the class of an irreducible representation
`ρ` exactly when it acts by zero in `ρ`. -/
theorem mem_classicalShadow_mk_iff {k R : Type*} [Field k] [IsAlgClosed k] [Ring R] [Algebra k R]
    {n : ℕ} (ρ : R →ₐ[k] Matrix (Fin n) (Fin n) k) (h : IsIrreducible ρ)
    (z : Subalgebra.center k R) :
    z ∈ (Irrep.mk ρ h).classicalShadow.asIdeal ↔ ρ z = 0 := by
  have hc := Irrep.hasCentralCharacter_centralCharacter_mk ρ h z
  rw [asIdeal_classicalShadow, RingHom.mem_ker, hc]
  constructor
  · intro h0
    have h0' : (Irrep.mk ρ h).centralCharacter z = 0 := h0
    rw [h0', zero_smul]
  · intro h0
    have hn : 0 < n := h.1
    have h00 := congrFun (congrFun h0 ⟨0, hn⟩) ⟨0, hn⟩
    simpa using h00

/-- The classical shadow of the class of an irreducible representation `ρ` is the only maximal
ideal of the centre that consists of the central elements acting by zero in `ρ`. -/
theorem classicalShadow_mk_eq_iff {k R : Type*} [Field k] [IsAlgClosed k] [Ring R] [Algebra k R]
    {n : ℕ} (ρ : R →ₐ[k] Matrix (Fin n) (Fin n) k) (h : IsIrreducible ρ)
    (y : MaximalSpectrum (Subalgebra.center k R)) :
    (Irrep.mk ρ h).classicalShadow = y ↔ ∀ z : Subalgebra.center k R, z ∈ y.asIdeal ↔ ρ z = 0 := by
  constructor
  · rintro rfl z
    exact mem_classicalShadow_mk_iff ρ h z
  · intro hy
    apply MaximalSpectrum.ext
    ext z
    rw [mem_classicalShadow_mk_iff, hy]

/-- Two classes of irreducible representations have the same classical shadow exactly when they
have the same central character. -/
theorem classicalShadow_eq_iff {k R : Type*} [Field k] [IsAlgClosed k] [Ring R] [Algebra k R]
    (x y : Irrep k R) :
    x.classicalShadow = y.classicalShadow ↔ x.centralCharacter = y.centralCharacter := by
  rw [Irrep.classicalShadow_eq_kerMaximal, Irrep.classicalShadow_eq_kerMaximal]
  exact (Unicity.injective_kerMaximal k (Subalgebra.center k R)).eq_iff

/-- An algebra homomorphism `φ : R →ₐ[k] k`, viewed as a representation by `1 × 1` matrices, is
irreducible. -/
theorem isIrreducible_ofId_comp {k R : Type*} [Field k] [Ring R] [Algebra k R] (φ : R →ₐ[k] k) :
    IsIrreducible ((Algebra.ofId k (Matrix (Fin 1) (Fin 1) k)).comp φ) := by
  refine isIrreducible_of_surjective _ Nat.one_pos fun M => ⟨algebraMap k R (M 0 0), ?_⟩
  ext i j
  have hi : i = 0 := Subsingleton.elim i 0
  have hj : j = 0 := Subsingleton.elim j 0
  subst hi hj
  simp [Matrix.algebraMap_matrix_apply]

/-- A central element lies in the classical shadow of the one-dimensional representation given by
an algebra homomorphism `φ : R →ₐ[k] k` exactly when `φ` vanishes on it. -/
theorem mem_classicalShadow_ofId_comp_iff {k R : Type*} [Field k] [IsAlgClosed k] [Ring R]
    [Algebra k R] (φ : R →ₐ[k] k) (z : Subalgebra.center k R) :
    z ∈ (Irrep.mk _ (isIrreducible_ofId_comp φ)).classicalShadow.asIdeal ↔ φ z = 0 := by
  rw [mem_classicalShadow_mk_iff]
  constructor
  · intro h0
    have h00 := congrFun (congrFun h0 0) 0
    simpa [Algebra.ofId_apply, Matrix.algebraMap_matrix_apply] using h00
  · intro h0
    simp [h0]

/-- The evaluations of complex polynomials at two points, as one-dimensional representations of
the polynomial ring, have the same classical shadow only if the points coincide: the classical
shadow of the evaluation at `a` is the point `a` of the affine line. -/
theorem classicalShadow_aeval_eq_iff (a b : ℂ) :
    (Irrep.mk _ (isIrreducible_ofId_comp (Polynomial.aeval a))).classicalShadow =
      (Irrep.mk _ (isIrreducible_ofId_comp (Polynomial.aeval b))).classicalShadow ↔ a = b := by
  constructor
  · intro h
    have hX : (Polynomial.X - Polynomial.C a : Polynomial ℂ) ∈ Subalgebra.center ℂ (Polynomial ℂ) := by
      rw [Subalgebra.mem_center_iff]
      intro y
      exact mul_comm _ _
    have h1 : (⟨Polynomial.X - Polynomial.C a, hX⟩ : Subalgebra.center ℂ (Polynomial ℂ)) ∈
        (Irrep.mk _ (isIrreducible_ofId_comp (Polynomial.aeval a))).classicalShadow.asIdeal := by
      rw [mem_classicalShadow_ofId_comp_iff]
      simp
    rw [h, mem_classicalShadow_ofId_comp_iff] at h1
    have h2 : b - a = 0 := by simpa using h1
    exact (sub_eq_zero.mp h2).symm
  · rintro rfl
    rfl

/-- The evaluations of complex polynomials at `0` and at `1` are irreducible one-dimensional
representations with different classical shadows. -/
theorem classicalShadow_aeval_zero_ne_one :
    ∃ (h₀ : IsIrreducible ((Algebra.ofId ℂ (Matrix (Fin 1) (Fin 1) ℂ)).comp
        (Polynomial.aeval (0 : ℂ))))
      (h₁ : IsIrreducible ((Algebra.ofId ℂ (Matrix (Fin 1) (Fin 1) ℂ)).comp
        (Polynomial.aeval (1 : ℂ)))),
      (Irrep.mk _ h₀).classicalShadow ≠ (Irrep.mk _ h₁).classicalShadow :=
  ⟨isIrreducible_ofId_comp _, isIrreducible_ofId_comp _, fun h =>
    zero_ne_one ((classicalShadow_aeval_eq_iff 0 1).mp h)⟩

/-- The identity representation of a matrix algebra of positive size is irreducible. -/
theorem isIrreducible_id_matrix (k : Type*) [Field k] (n : ℕ) :
    IsIrreducible (AlgHom.id k (Matrix (Fin (n + 1)) (Fin (n + 1)) k)) :=
  isIrreducible_of_surjective _ n.succ_pos fun M => ⟨M, rfl⟩

/-- The classical shadow of the identity representation of a matrix algebra of positive size is
the zero ideal of the centre: no nonzero central element acts by zero. -/
theorem classicalShadow_id_matrix (k : Type*) [Field k] [IsAlgClosed k] (n : ℕ) :
    (Irrep.mk _ (isIrreducible_id_matrix k n)).classicalShadow.asIdeal = ⊥ := by
  ext z
  rw [mem_classicalShadow_mk_iff, Ideal.mem_bot]
  constructor
  · intro h0
    exact Subtype.ext h0
  · rintro rfl
    rfl

/-- The classes whose classical shadow is the point of a character `τ` of the centre are the
classes with central character `τ`. -/
theorem classicalShadow_preimage_kerMaximal {k R : Type*} [Field k] [IsAlgClosed k] [Ring R]
    [Algebra k R] (τ : Subalgebra.center k R →ₐ[k] k) :
    Irrep.classicalShadow ⁻¹' {AlgHom.kerMaximal k (Subalgebra.center k R) τ} =
      Irrep.centralCharacter (k := k) (R := R) ⁻¹' {τ} := by
  ext x
  rw [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_preimage, Set.mem_singleton_iff,
    Irrep.classicalShadow_eq_kerMaximal]
  exact (Unicity.injective_kerMaximal k (Subalgebra.center k R)).eq_iff

/-- The classes with a given classical shadow are the classes of a quotient.  Let `τ` be a
character of the centre, with kernel `m`.  Composition with the projection of `R` onto its
quotient by the ideal `mR` is a bijection from the classes of irreducible representations of the
quotient onto the classes of `R` whose classical shadow is the point `m`. -/
theorem exists_injective_range_eq_classicalShadow_preimage {k R : Type*} [Field k]
    [IsAlgClosed k] [Ring R] [Algebra k R] (τ : Subalgebra.center k R →ₐ[k] k) :
    ∃ f : Irrep k (R ⧸ (RingHom.ker τ).map (Subalgebra.center k R).val) → Irrep k R,
      Function.Injective f ∧
      (∀ (n : ℕ)
          (ρ : R ⧸ (RingHom.ker τ).map (Subalgebra.center k R).val →ₐ[k]
            Matrix (Fin n) (Fin n) k) (h : IsIrreducible ρ),
        ∃ h' : IsIrreducible (ρ.comp (Ideal.Quotient.mkₐ k _)),
          f (Irrep.mk ρ h) = Irrep.mk (ρ.comp (Ideal.Quotient.mkₐ k _)) h') ∧
      Set.range f =
        Irrep.classicalShadow ⁻¹' {AlgHom.kerMaximal k (Subalgebra.center k R) τ} := by
  obtain ⟨f, hf, hmk, hrange⟩ :=
    CentralCharacterSanity.exists_injective_range_eq_centralCharacter_preimage τ
  exact ⟨f, hf, hmk, hrange.trans (classicalShadow_preimage_kerMaximal τ).symm⟩

/-- If `r` elements span `R` as a module over its centre, every point of the maximal spectrum of
the centre is the classical shadow of at most `r` classes of irreducible representations. -/
theorem encard_classicalShadow_preimage_le {k R : Type*} [Field k] [IsAlgClosed k] [Ring R]
    [Algebra k R] {r : ℕ} (x : Fin r → R)
    (hx : Submodule.span (Subalgebra.center k R) (Set.range x) = ⊤)
    (y : MaximalSpectrum (Subalgebra.center k R)) :
    (Irrep.classicalShadow (k := k) (R := R) ⁻¹' {y}).encard ≤ r := by
  rcases (Irrep.classicalShadow (k := k) (R := R) ⁻¹' {y}).eq_empty_or_nonempty with h | ⟨x₀, hx₀⟩
  · rw [h, Set.encard_empty]
    exact zero_le
  · have hy : y = AlgHom.kerMaximal k (Subalgebra.center k R) x₀.centralCharacter :=
      (Irrep.classicalShadow_eq_kerMaximal x₀).symm.trans hx₀ |>.symm
    rw [hy, classicalShadow_preimage_kerMaximal]
    exact CentralCharacterSanity.encard_centralCharacter_preimage_le x hx _

/-- The classical shadow is not injective in general: the algebra of upper triangular `2 × 2`
matrices has two different classes of irreducible representations, those of its two diagonal
entries, with the same classical shadow. -/
theorem exists_ne_classicalShadow_eq_upperTriangular (k : Type*) [Field k] [IsAlgClosed k] :
    ∃ x y : Irrep k (MatrixRepSanity.upperTriangular k),
      x ≠ y ∧ x.classicalShadow = y.classicalShadow := by
  obtain ⟨x, y, hne, h⟩ := CentralCharacterSanity.exists_ne_centralCharacter_eq_upperTriangular k
  exact ⟨x, y, hne, (classicalShadow_eq_iff x y).mpr h⟩

/-- For a commutative algebra of finite type over an algebraically closed field the classical
shadow is a bijection from the classes of irreducible representations onto the maximal spectrum:
the classes are the points. -/
theorem classicalShadow_bijective_of_comm (k R : Type*) [Field k] [IsAlgClosed k] [CommRing R]
    [Algebra k R] [Algebra.FiniteType k R] :
    Function.Bijective (Irrep.classicalShadow (k := k) (R := R)) := by
  have hft : Algebra.FiniteType k (Subalgebra.center k R) :=
    Algebra.FiniteType.equiv inferInstance
      ((Subalgebra.topEquiv (R := k) (A := R)).symm.trans
        (Subalgebra.equivOfEq _ _ (Subalgebra.center_eq_top k R).symm))
  rw [show (Irrep.classicalShadow (k := k) (R := R)) =
    AlgHom.kerMaximal k (Subalgebra.center k R) ∘ Irrep.centralCharacter from
      funext Irrep.classicalShadow_eq_kerMaximal]
  exact ⟨(Unicity.injective_kerMaximal k _).comp
      CentralCharacterSanity.centralCharacter_injective_of_comm,
    (Unicity.surjective_kerMaximal k _).comp
      CentralCharacterSanity.centralCharacter_surjective_of_comm⟩

/-- For an affine almost Azumaya algebra over an algebraically closed field, every point of the
maximal spectrum of the centre is the classical shadow of an irreducible representation. -/
theorem classicalShadow_surjective (k A : Type*) [Field k] [IsAlgClosed k] [Ring A] [Algebra k A]
    (hA : IsAffineAlmostAzumaya k A) :
    Function.Surjective (Irrep.classicalShadow (k := k) (R := A)) := by
  rw [show (Irrep.classicalShadow (k := k) (R := A)) =
    fun x : Irrep k A => AlgHom.kerMaximal k _ x.centralCharacter from
      funext Irrep.classicalShadow_eq_kerMaximal]
  exact (Unicity.unicity_of_isAffineAlmostAzumaya.{_, _, 0} k A hA).1

/-- For an affine almost Azumaya algebra over an algebraically closed field, the classical shadow
determines the class of an irreducible representation over a dense open set of the maximal
spectrum of the centre. -/
theorem exists_isOpen_dense_classicalShadow_injOn (k A : Type*) [Field k] [IsAlgClosed k]
    [Ring A] [Algebra k A] (hA : IsAffineAlmostAzumaya k A) :
    ∃ U : Set (MaximalSpectrum (Subalgebra.center k A)), IsOpen U ∧ Dense U ∧
      ∀ x₁ x₂ : Irrep k A, x₁.classicalShadow = x₂.classicalShadow → x₁.classicalShadow ∈ U →
        x₁ = x₂ := by
  obtain ⟨-, -, U, hU, hd, h, -⟩ := Unicity.unicity_of_isAffineAlmostAzumaya.{_, _, 0} k A hA
  refine ⟨U, hU, hd, fun x₁ x₂ h12 h1 => ?_⟩
  rw [Irrep.classicalShadow_eq_kerMaximal] at h1
  rw [Irrep.classicalShadow_eq_kerMaximal, Irrep.classicalShadow_eq_kerMaximal] at h12
  exact (h x₁ x₂ h12 h1).1

end ClassicalShadowSanity
