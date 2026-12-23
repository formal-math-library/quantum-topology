import Canon.LinearAlgebra.MeyerSignature
import Canon.Published2.LinearAlgebra.MeyerForm
import Mathlib.Tactic.LinearCombination

/-!
# Tests for Meyer's form

For two isometries of an alternating form Meyer's form is symmetric.  The forms of `A` and `B` and
of `B` and `A` are isometric.  For two real symplectic matrices it is the form whose signature is
the library's signature of Meyer.  The form of the identity and any automorphism vanishes, in
either order, as does that of an isometry and its inverse.  The form of a transvection with itself
is twice a square.
-/

namespace Published2.Meyer.Sanity

open LinearMap (BilinForm)

section General

variable {R V : Type*} [CommRing R] [AddCommGroup V] [Module R V]

theorem mem_space (A B : V ≃ₗ[R] V) (p : V × V) :
    p ∈ space A B ↔ A.symm p.1 + B p.2 = p.1 + p.2 := by
  change A.symm p.1 - p.1 + (B p.2 - p.2) = 0 ↔ _
  rw [sub_add_sub_comm, sub_eq_zero]

theorem form_apply (ω : BilinForm R V) (A B : V ≃ₗ[R] V) (p q : space A B) :
    form ω A B p q = ω (p.1.1 + p.1.2) q.1.2 - ω (p.1.1 + p.1.2) (B q.1.2) :=
  map_sub (ω (p.1.1 + p.1.2)) q.1.2 (B q.1.2)

/-- Meyer's form of two isometries of an alternating form is symmetric. -/
theorem isSymm_form {ω : BilinForm R V} (hω : ω.IsAlt) {A B : V ≃ₗ[R] V}
    (hA : ∀ x y, ω (A x) (A y) = ω x y) (hB : ∀ x y, ω (B x) (B y) = ω x y) :
    (form ω A B).IsSymm := by
  refine ⟨fun p q => ?_⟩
  have hp := (mem_space A B p).1 p.2
  have hq := (mem_space A B q).1 q.2
  have h1 := hA (A.symm p.1.1) (A.symm q.1.1)
  have h2 := hB p.1.2 q.1.2
  have h3 := congrArg (ω · (B q.1.2)) hp
  have h4 := congrArg (ω · (B p.1.2)) hq
  have h5 := congrArg₂ (fun v w => ω v w) hp hq
  simp only [form_apply, map_add, LinearMap.add_apply, LinearEquiv.apply_symm_apply] at *
  linear_combination -h1 - h2 + h3 - h4 - h5 + hω.neg_eq q.1.1 p.1.2 + hω.neg_eq q.1.2 p.1.2 -
    hω.neg_eq (A.symm q.1.1) (B p.1.2) - hω.neg_eq (B q.1.2) (B p.1.2)

/-- The map between Meyer's spaces that exchanges the two automorphisms. -/
def swap (A B : V ≃ₗ[R] V) (p : space A B) : space B A :=
  ⟨(B p.1.2, A.symm p.1.1), (mem_space B A _).2 (by
    rw [LinearEquiv.symm_apply_apply, LinearEquiv.apply_symm_apply, add_comm (B _),
      (mem_space A B p).1 p.2, add_comm])⟩

theorem swap_swap (A B : V ≃ₗ[R] V) (p : space A B) : swap B A (swap A B p) = p :=
  Subtype.ext (Prod.ext (A.apply_symm_apply _) (B.symm_apply_apply _))

/-- Meyer's forms of `A` and `B` and of `B` and `A` are isometric. -/
theorem form_swap (ω : BilinForm R V) (A B : V ≃ₗ[R] V) (p q : space A B) :
    form ω B A (swap A B p) (swap A B q) = form ω A B p q := by
  have hp := (mem_space A B p).1 p.2
  have hq := (mem_space A B q).1 q.2
  have h : A.symm q.1.1 - q.1.1 = q.1.2 - B q.1.2 :=
    sub_eq_sub_iff_add_eq_add.2 (by rw [hq, add_comm])
  rw [form_apply, form_apply, ← map_sub, ← map_sub]
  change ω (B p.1.2 + A.symm p.1.1) (A.symm q.1.1 - A (A.symm q.1.1)) = _
  rw [LinearEquiv.apply_symm_apply, h, add_comm, hp]

/-- Meyer's form of the identity and any automorphism vanishes. -/
theorem form_refl (ω : BilinForm R V) (B : V ≃ₗ[R] V) : form ω (.refl R V) B = 0 := by
  ext p q
  have hq : B q.1.2 = q.1.2 := add_left_cancel ((mem_space _ B q).1 q.2)
  rw [form_apply, hq, sub_self]
  rfl

/-- Meyer's form of any automorphism and the identity vanishes. -/
theorem form_refl_right (ω : BilinForm R V) (A : V ≃ₗ[R] V) : form ω A (.refl R V) = 0 := by
  ext p q
  exact (form_apply ω A _ p q).trans (sub_self _)

/-- Meyer's form of an isometry and its inverse vanishes. -/
theorem form_symm {ω : BilinForm R V} {A : V ≃ₗ[R] V} (hA : ∀ x y, ω (A x) (A y) = ω x y) :
    form ω A A.symm = 0 := by
  ext p q
  have hp : A (p.1.1 + p.1.2) = p.1.1 + p.1.2 := by
    rw [← A.eq_symm_apply, map_add, (mem_space _ _ p.1).1 p.2]
  rw [form_apply, ← hA _ (A.symm q.1.2), hp, A.apply_symm_apply, sub_self]
  rfl

end General

section Line

theorem space_refl_refl : space (.refl ℤ ℤ) (.refl ℤ ℤ) = ⊤ :=
  eq_top_iff.2 fun p _ => (mem_space _ _ p).2 rfl

theorem form_refl_neg : form (LinearMap.mul ℤ ℤ) (.refl ℤ ℤ) (.neg ℤ) = 0 :=
  form_refl _ _

theorem form_neg_neg : form (LinearMap.mul ℤ ℤ) (.neg ℤ) (.neg ℤ) = 0 := by
  ext p q
  have hp := (mem_space _ _ p.1).1 p.2
  have h : p.1.1 + p.1.2 = 0 := by
    simp only [LinearEquiv.symm_neg, LinearEquiv.neg_apply] at hp
    omega
  rw [form_apply, h, map_zero]
  rfl

end Line

section Transvection

/-- The transvection `(a, b) ↦ (a + b, b)` of the plane. -/
def shear : (ℤ × ℤ) ≃ₗ[ℤ] ℤ × ℤ where
  toFun v := (v.1 + v.2, v.2)
  invFun v := (v.1 - v.2, v.2)
  map_add' v w := Prod.ext (add_add_add_comm _ _ _ _) rfl
  map_smul' c v := Prod.ext (mul_add _ _ _).symm rfl
  left_inv v := by simp
  right_inv v := by simp

/-- The area form of the plane. -/
def area : BilinForm ℤ (ℤ × ℤ) :=
  LinearMap.mk₂ ℤ (fun v w => v.1 * w.2 - v.2 * w.1) (by intros; simp; ring) (by intros; simp; ring)
    (by intros; simp; ring) (by intros; simp; ring)

theorem mem_space_shear (x y : ℤ × ℤ) : (x, y) ∈ space shear shear ↔ x.2 = y.2 := by
  rw [mem_space, Prod.ext_iff]
  change x.1 - x.2 + (y.1 + y.2) = x.1 + y.1 ∧ x.2 + y.2 = x.2 + y.2 ↔ _
  omega

/-- Meyer's form of a transvection with itself is twice a square, hence semidefinite of rank
one. -/
theorem form_shear (p : space shear shear) : form area shear shear p p = 2 * p.1.2.2 ^ 2 := by
  obtain ⟨⟨x, y⟩, h⟩ := p
  have h' := (mem_space_shear x y).1 h
  change (x.1 + y.1) * (y.2 - y.2) - (x.2 + y.2) * (y.1 - (y.1 + y.2)) = 2 * y.2 ^ 2
  rw [h']
  ring

end Transvection

section Matrix

variable {l : Type*} [Fintype l] [DecidableEq l]

/-- The automorphism of an invertible matrix. -/
noncomputable def ofMatrix (A : Matrix.GeneralLinearGroup (l ⊕ l) ℝ) :
    (l ⊕ l → ℝ) ≃ₗ[ℝ] (l ⊕ l → ℝ) :=
  Matrix.toLin'OfInv A.inv_mul A.mul_inv

theorem space_ofMatrix (A B : Matrix.GeneralLinearGroup (l ⊕ l) ℝ) :
    space (ofMatrix A) (ofMatrix B) = Matrix.meyerDomain A B := by
  ext ⟨x, y⟩
  change (A⁻¹ : Matrix.GeneralLinearGroup (l ⊕ l) ℝ).1.mulVec x - x + (B.1.mulVec y - y) = 0 ↔
    ((A⁻¹ : Matrix.GeneralLinearGroup (l ⊕ l) ℝ).1 - 1).mulVec x + (B.1 - 1).mulVec y = 0
  rw [Matrix.sub_mulVec, Matrix.sub_mulVec, Matrix.one_mulVec, Matrix.one_mulVec]

theorem form_ofMatrix (A B : Matrix.GeneralLinearGroup (l ⊕ l) ℝ)
    (p q : space (ofMatrix A) (ofMatrix B)) :
    form (Matrix.meyerSymplecticForm l) (ofMatrix A) (ofMatrix B) p q =
      Matrix.meyerPairing A B ⟨p, space_ofMatrix A B ▸ p.2⟩ ⟨q, space_ofMatrix A B ▸ q.2⟩ := by
  change Matrix.meyerSymplecticForm l (p.1.1 + p.1.2) (q.1.2 - B.1.mulVec q.1.2) =
    Matrix.meyerSymplecticForm l (p.1.1 + p.1.2) ((1 - B.1).mulVec q.1.2)
  rw [Matrix.sub_mulVec, Matrix.one_mulVec]

/-- The library's signature of Meyer is the signature of Meyer's form. -/
theorem meyerSignature_eq (A B : Matrix.symplecticGroup l ℝ) :
    Matrix.meyerSignature A B =
      (sigPos (form (Matrix.meyerSymplecticForm l) (ofMatrix (Matrix.symplecticToGL l A))
        (ofMatrix (Matrix.symplecticToGL l B))).toQuadraticMap : ℤ) -
      sigNeg (form (Matrix.meyerSymplecticForm l) (ofMatrix (Matrix.symplecticToGL l A))
        (ofMatrix (Matrix.symplecticToGL l B))).toQuadraticMap := by
  have h : QuadraticMap.Equivalent
      (form (Matrix.meyerSymplecticForm l) (ofMatrix (Matrix.symplecticToGL l A))
        (ofMatrix (Matrix.symplecticToGL l B))).toQuadraticMap
      (Matrix.meyerPairing (Matrix.symplecticToGL l A)
        (Matrix.symplecticToGL l B)).toQuadraticMap :=
    ⟨⟨LinearEquiv.ofEq _ _ (space_ofMatrix _ _), fun p => (form_ofMatrix _ _ p p).symm⟩⟩
  rw [Matrix.meyerSignature, h.sigPos_eq, h.sigNeg_eq]

end Matrix

end Published2.Meyer.Sanity
