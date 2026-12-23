import Canon.Lemmas.Frobenius.FirstFactor
import Canon.QT.Witnesses.RingTheory.Frobenius.Form.HeckeTwo
import Canon.RingTheory.Frobenius.Basic
import Canon.RingTheory.Frobenius.Form
import Canon.RingTheory.Frobenius.Form.Widening.CheckHatEquivLinear
import Mathlib.Algebra.Algebra.Bilinear
import Mathlib.Algebra.Category.ModuleCat.ChangeOfRings
import Mathlib.CategoryTheory.Adjunction.Unique
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.Matrix.Notation

/-!
# Tests for Frobenius forms

* Examples: the identity of a ring over itself, the sum of the coordinates on `ℚ × ℚ`, the form
  on the Hecke algebra of `GL₂`, and a form on a projective module that is not free.
  Non-examples: the zero form, the first coordinate on `ℚ × ℚ`, twice the identity of `ℤ`.
* Properties: a Frobenius form is not zero and is non-degenerate; over itself a ring has the
  Frobenius forms given by the central units only; for a commutative algebra over a field,
  Frobenius forms are the forms of `LinearMap.IsFrobeniusForm`.
* The map `t̂`: its values, `t̂(1) = t`, and its linearity on both sides.
* The multiplication map `A ⊗_B A → A`: its values on pure tensors, which determine it, its
  linearity on both sides, the case of a ring over itself, where it is bijective, the case of
  `ℚ × ℚ` over `ℚ`, where it is not injective, and the comparison with `LinearMap.mul'` over a
  commutative ring.
* The Casimir element `π`: it corresponds to the identity of `A` under `A ⊗_B A ≃ Hom_B(A, A)`,
  is determined by `(t ⊗ 1)(a' π) = a'`, satisfies `(t ⊗ 1)(π) = (1 ⊗ t)(π) = 1` and
  `c π = π c`, and its values for the identity of a ring, for the sum of the coordinates on
  `ℚ × ℚ` and for twice the identity of `ℚ`.
* The induction functor `M ↦ A ⊗_B M`: the action of `A`, the values on maps, the adjunction
  with the restriction of scalars, with unit `m ↦ 1 ⊗ m` and counit `a ⊗ n ↦ a n`, the
  comparison with `ModuleCat.extendScalars` for commutative rings, the value `A` on `B`, and
  the value zero on `ℤ/3` for `ℤ → ℤ/2`.
-/

namespace FrobeniusFormSanity

section General

variable {B : Type*} {A : Type*} [Ring B] [Ring A] [Module B A] [IsScalarTower B A A]

/-- The value of `t̂`: `t̂(a)` sends `a'` to `t(a' a)`. -/
theorem dualEquiv_apply (t : FrobeniusForm B A) (a a' : A) :
    t.dualEquiv a a' = t.toLinearMap (a' * a) :=
  rfl

/-- `t̂(1) = t`. -/
theorem dualEquiv_one (t : FrobeniusForm B A) : t.dualEquiv 1 = t.toLinearMap :=
  LinearMap.ext fun a' => by rw [dualEquiv_apply, mul_one]

/-- The form itself corresponds to `1` under the inverse of `t̂`. -/
theorem dualEquiv_symm_toLinearMap (t : FrobeniusForm B A) : t.dualEquiv.symm t.toLinearMap = 1 :=
  t.dualEquiv.symm_apply_eq.2 (dualEquiv_one t).symm

/-- `t̂` is additive, and linear for the left action of `A` and the right action of `B`. -/
theorem dualEquiv_linear (t : FrobeniusForm B A) :
    (∀ a c : A, t.dualEquiv (a + c) = t.dualEquiv a + t.dualEquiv c) ∧
      (∀ x a a' : A, t.dualEquiv (x * a) a' = t.dualEquiv a (a' * x)) ∧
      ∀ (a : A) (b : B) (a' : A), t.dualEquiv (a * (b • 1)) a' = t.dualEquiv a a' * b :=
  ⟨t.dualEquiv_add, t.dualEquiv_mul_apply, t.dualEquiv_mul_smul_one_apply⟩

/-- Every `B`-linear map `A → B` is `a' ↦ t(a' a)` for exactly one `a`. -/
theorem existsUnique_apply_mul (t : FrobeniusForm B A) (f : A →ₗ[B] B) :
    ∃! a : A, ∀ a', t.toLinearMap (a' * a) = f a' :=
  ⟨t.dualEquiv.symm f, t.apply_mul_dualEquiv_symm_apply f, fun _ ha =>
    t.dualEquiv.eq_symm_apply.2 (LinearMap.ext ha)⟩

/-- A Frobenius form is non-degenerate on the right: `t(a' a) = 0` for all `a'` forces
`a = 0`. -/
theorem eq_zero_of_forall_apply_mul_right (t : FrobeniusForm B A) {a : A}
    (h : ∀ a', t.toLinearMap (a' * a) = 0) : a = 0 := by
  refine t.dualEquiv.injective (LinearMap.ext fun a' => ?_)
  rw [dualEquiv_apply, dualEquiv_apply, h, mul_zero, map_zero]

/-- A Frobenius form is non-degenerate on the left: `t(a a') = 0` for all `a'` forces
`a = 0`. -/
theorem eq_zero_of_forall_apply_mul_left (t : FrobeniusForm B A) {a : A}
    (h : ∀ a', t.toLinearMap (a * a') = 0) : a = 0 :=
  t.eq_zero_of_forall_apply_mul h

/-- A Frobenius form on a nonzero ring is not zero. -/
theorem toLinearMap_ne_zero [Nontrivial A] (t : FrobeniusForm B A) : t.toLinearMap ≠ 0 :=
  fun h => one_ne_zero (eq_zero_of_forall_apply_mul_right t (a := 1) fun a' => by
    rw [h, LinearMap.zero_apply])

/-- A Frobenius form is a morphism of bimodules: it commutes with the right action of `B`. -/
theorem map_mul_smul_one (t : FrobeniusForm B A) (a : A) (b : B) :
    t.toLinearMap (a * (b • 1)) = t.toLinearMap a * b :=
  t.map_mul_smul_one a b

/-- The ring `A` is finitely generated and projective over `B`. -/
theorem finite_and_projective (t : FrobeniusForm B A) :
    Module.Finite B A ∧ Module.Projective B A :=
  ⟨t.finite, t.projective⟩

end General

section Self

variable (B : Type*) [Ring B]

/-- The identity of a ring `B` is a Frobenius form of `B` over itself. -/
def self : FrobeniusForm B B where
  toLinearMap := LinearMap.id
  map_mul_smul_one a b := by simp
  projective := inferInstance
  finite := inferInstance
  bijective_frobeniusHat :=
    ⟨fun a c h => by simpa using LinearMap.congr_fun h 1, fun f => ⟨f 1, LinearMap.ext fun a' => by
      rw [LinearMap.frobeniusHat_apply, LinearMap.id_apply, ← smul_eq_mul, ← map_smul,
        smul_eq_mul, mul_one]⟩⟩

/-- For the identity form, `t̂(a)` is the right multiplication by `a`. -/
theorem self_dualEquiv_apply (a a' : B) : (self B).dualEquiv a a' = a' * a :=
  rfl

variable {B}

/-- A Frobenius form of a ring over itself takes a central value at `1`. -/
theorem toLinearMap_one_mem_center (t : FrobeniusForm B B) :
    t.toLinearMap 1 ∈ Subring.center B := by
  refine Subring.mem_center_iff.2 fun b => ?_
  have h1 : t.toLinearMap b = b * t.toLinearMap 1 := by
    rw [← smul_eq_mul, ← map_smul, smul_eq_mul, mul_one]
  have h2 : t.toLinearMap b = t.toLinearMap 1 * b := by
    rw [← t.map_mul_smul_one, one_mul, smul_eq_mul, mul_one]
  rw [← h1, h2]

/-- A Frobenius form of a ring over itself takes an invertible value at `1`. -/
theorem isUnit_toLinearMap_one (t : FrobeniusForm B B) : IsUnit (t.toLinearMap 1) := by
  obtain ⟨a, ha, -⟩ := existsUnique_apply_mul t LinearMap.id
  have h := ha 1
  rw [one_mul, LinearMap.id_apply, ← mul_one a, ← smul_eq_mul, map_smul, smul_eq_mul] at h
  have hc := Subring.mem_center_iff.1 (toLinearMap_one_mem_center t) a
  exact isUnit_iff_exists.2 ⟨a, hc ▸ h, h⟩

end Self

section Examples

/-- Example: the identity of `ℤ` is a Frobenius form of `ℤ` over itself. -/
theorem exists_frobeniusForm_int :
    ∃ t : FrobeniusForm ℤ ℤ, t.toLinearMap = LinearMap.id :=
  ⟨self ℤ, rfl⟩

/-- Example with a form that is not symmetric: the identity of the ring of `2 × 2` rational
matrices is a Frobenius form of that ring over itself. -/
theorem exists_frobeniusForm_matrix_id :
    ∃ t : FrobeniusForm (Matrix (Fin 2) (Fin 2) ℚ) (Matrix (Fin 2) (Fin 2) ℚ),
      t.toLinearMap = LinearMap.id :=
  ⟨self _, rfl⟩

/-- Non-example: twice the identity of `ℤ` is not a Frobenius form of `ℤ` over itself, as `2` is
not invertible. -/
theorem not_exists_frobeniusForm_int_two :
    ¬ ∃ t : FrobeniusForm ℤ ℤ, t.toLinearMap = (2 : ℤ) • LinearMap.id := by
  rintro ⟨t, ht⟩
  have h := isUnit_toLinearMap_one t
  rw [ht] at h
  have h2 : IsUnit (2 : ℤ) := by simpa using h
  exact absurd (Int.isUnit_iff.1 h2) (by decide)

/-- Example: the sum of the coordinates is a Frobenius form of `ℚ × ℚ` over `ℚ`. -/
theorem exists_frobeniusForm_fst_add_snd :
    ∃ t : FrobeniusForm ℚ (ℚ × ℚ), t.toLinearMap = LinearMap.fst ℚ ℚ ℚ + LinearMap.snd ℚ ℚ ℚ :=
  ⟨{ toLinearMap := LinearMap.fst ℚ ℚ ℚ + LinearMap.snd ℚ ℚ ℚ
     map_mul_smul_one := fun a b => by simp; ring
     projective := inferInstance
     finite := inferInstance
     bijective_frobeniusHat := by
       refine ⟨fun a c h => ?_, fun f => ⟨(f (1, 0), f (0, 1)), LinearMap.ext fun a' => ?_⟩⟩
       · have h1 : a.1 = c.1 := by simpa using LinearMap.congr_fun h (1, 0)
         have h2 : a.2 = c.2 := by simpa using LinearMap.congr_fun h (0, 1)
         exact Prod.ext h1 h2
       · have h : a' = a'.1 • ((1 : ℚ), (0 : ℚ)) + a'.2 • ((0 : ℚ), (1 : ℚ)) := by
           ext <;> simp
         conv_rhs => rw [h, map_add, map_smul, map_smul]
         simp }, rfl⟩

/-- Non-example: the first coordinate is not a Frobenius form of `ℚ × ℚ` over `ℚ`: it kills the
ideal `0 × ℚ`. -/
theorem not_exists_frobeniusForm_fst :
    ¬ ∃ t : FrobeniusForm ℚ (ℚ × ℚ), t.toLinearMap = LinearMap.fst ℚ ℚ ℚ := by
  rintro ⟨t, ht⟩
  have h := eq_zero_of_forall_apply_mul_right t (a := ((0 : ℚ), (1 : ℚ))) fun a' => by
    rw [ht]
    simp
  simpa using congrArg Prod.snd h

/-- Example over a module that is projective and not free: on the first factor of `ℚ × ℚ`,
with `ℚ × ℚ` acting through the first projection, the inclusion `x ↦ (x, 0)` is a Frobenius
form over `ℚ × ℚ`. -/
theorem exists_frobeniusForm_firstFactor :
    ∃ t : FrobeniusForm (ℚ × ℚ) FirstFactor, t.toLinearMap = FirstFactor.incl :=
  ⟨{ toLinearMap := FirstFactor.incl
     map_mul_smul_one := fun a b => by
       rw [FirstFactor.smul_def, mul_one, FirstFactor.incl_apply, FirstFactor.incl_apply]
       exact Prod.ext rfl (zero_mul b.2).symm
     projective := FirstFactor.projective
     finite := FirstFactor.finite
     bijective_frobeniusHat :=
       ⟨fun a c h => FirstFactor.incl_injective (by
          simpa using LinearMap.congr_fun h 1),
        fun f => (FirstFactor.exists_incl_mul_eq f).imp fun _ ha => LinearMap.ext ha⟩ }, rfl⟩

/-- Non-example: the zero form is not a Frobenius form of `ℚ` over itself. -/
theorem not_exists_frobeniusForm_zero : ¬ ∃ t : FrobeniusForm ℚ ℚ, t.toLinearMap = 0 :=
  fun ⟨t, ht⟩ => toLinearMap_ne_zero t ht

/-- Example: the Hecke algebra of `GL₂` over the Laurent polynomials in `q`, with basis `1` and
`T`, has a Frobenius form with `t(1) = 0` and `t(T) = 1`, the coefficient of the longest
element. -/
theorem exists_frobeniusForm_heckeTwo :
    ∃ t : FrobeniusForm (LaurentPolynomial ℤ) (AdjoinRoot heckeTwoRel),
      t.toLinearMap 1 = 0 ∧ t.toLinearMap (AdjoinRoot.root heckeTwoRel) = 1 := by
  refine ⟨heckeTwoFrobeniusForm, ?_, heckeTwoFrobeniusForm_apply_root⟩
  have h := heckeTwoTop_mk 1 0
  rw [Polynomial.C_0, zero_mul, zero_add, Polynomial.C_1, map_one] at h
  exact h

end Examples

section Field

variable {K : Type*} [Field K] {A : Type*} [CommRing A] [Algebra K A]

/-- For a commutative algebra over a field, a Frobenius form is a Frobenius form in the sense
of `LinearMap.IsFrobeniusForm`: the algebra has finite dimension and the kernel of the form
contains no nonzero ideal. -/
theorem isFrobeniusForm_toLinearMap (t : FrobeniusForm K A) :
    t.toLinearMap.IsFrobeniusForm where
  finite := t.finite
  eq_bot_of_le_ker I hI := by
    refine (Submodule.eq_bot_iff I).2 fun a ha => ?_
    exact eq_zero_of_forall_apply_mul_left t fun a' => hI _ (I.mul_mem_right a' ha)

/-- Conversely, over a field every form on a commutative algebra that is a Frobenius form in
the sense of `LinearMap.IsFrobeniusForm` is a Frobenius form. -/
theorem exists_frobeniusForm_of_isFrobeniusForm {f : A →ₗ[K] K} (hf : f.IsFrobeniusForm) :
    ∃ t : FrobeniusForm K A, t.toLinearMap = f := by
  have := hf.finite
  let hat : A →ₗ[K] Module.Dual K A :=
    { toFun := f.frobeniusHat
      map_add' := fun a c => LinearMap.ext fun a' => by simp [mul_add]
      map_smul' := fun r a => LinearMap.ext fun a' => by simp }
  have hinj : Function.Injective hat := by
    refine (injective_iff_map_eq_zero hat).2 fun a ha => ?_
    have hI : Ideal.span {a} = ⊥ := hf.eq_bot_of_le_ker _ fun x hx => by
      obtain ⟨c, rfl⟩ := Ideal.mem_span_singleton'.1 hx
      exact LinearMap.congr_fun ha c
    exact Ideal.span_singleton_eq_bot.1 hI
  have hbij : Function.Bijective hat :=
    ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
      (Subspace.dual_finrank_eq (K := K) (V := A)).symm).1 hinj⟩
  exact ⟨{ toLinearMap := f
           map_mul_smul_one := fun a b => by
             rw [mul_smul_comm, mul_one, map_smul, smul_eq_mul, mul_comm]
           projective := inferInstance
           finite := hf.finite
           bijective_frobeniusHat := hbij }, rfl⟩

end Field

end FrobeniusFormSanity

namespace InducedMulSanity

open TensorProduct Module FrobeniusFormSanity

variable {B : Type*} {A : Type*} [Ring B] [Ring A] [Module B A] [IsScalarTower B A A]

/-- The multiplication map sends the class of a pure tensor `a ⊗ a'` to the product `a a'`. -/
theorem mul_mk_tmul (a a' : A) :
    Induced.mul B A (Submodule.Quotient.mk (a ⊗ₜ[ℤ] a')) = a * a' :=
  rfl

/-- The multiplication map is the only additive map that sends the class of every pure tensor
`a ⊗ a'` to `a a'`. -/
theorem eq_mul_of_forall_mk_tmul (f : Induced B A A →+ A)
    (hf : ∀ a a' : A, f (Submodule.Quotient.mk (a ⊗ₜ[ℤ] a')) = a * a') (z : Induced B A A) :
    f z = Induced.mul B A z := by
  refine Submodule.Quotient.induction_on _ z fun w => ?_
  induction w using TensorProduct.induction_on with
  | zero => rw [Submodule.Quotient.mk_zero, map_zero, map_zero]
  | tmul a a' => rw [hf, mul_mk_tmul]
  | add w w' hw hw' => rw [Submodule.Quotient.mk_add, map_add, map_add, hw, hw']

/-- The multiplication map is defined on the tensor product over `B`: the classes of
`a b ⊗ a'` and `a ⊗ b a'` have the same image. -/
theorem mul_mk_smul_one_tmul (a : A) (b : B) (a' : A) :
    Induced.mul B A (Submodule.Quotient.mk ((a * (b • 1)) ⊗ₜ[ℤ] a')) =
      Induced.mul B A (Submodule.Quotient.mk (a ⊗ₜ[ℤ] (b • a'))) := by
  rw [mul_mk_tmul, mul_mk_tmul, mul_assoc, smul_one_mul]

/-- The multiplication map is linear for the left action of `A`. -/
theorem mul_smul (c : A) (z : Induced B A A) : Induced.mul B A (c • z) = c * Induced.mul B A z :=
  map_smul _ c z

/-- The multiplication map is linear for the right action of `A` on the second factor. -/
theorem mul_mk_tmul_mul (a a' c : A) :
    Induced.mul B A (Submodule.Quotient.mk (a ⊗ₜ[ℤ] (a' * c))) =
      Induced.mul B A (Submodule.Quotient.mk (a ⊗ₜ[ℤ] a')) * c := by
  rw [mul_mk_tmul, mul_mk_tmul, mul_assoc]

/-- The multiplication map is surjective: `a` is the image of the class of `a ⊗ 1`. -/
theorem mul_surjective : Function.Surjective (Induced.mul B A) := fun a =>
  ⟨Submodule.Quotient.mk (a ⊗ₜ[ℤ] 1), by rw [mul_mk_tmul, mul_one]⟩

/-- Example: for a ring over itself the multiplication map `B ⊗_B B → B` is bijective. -/
theorem mul_bijective_self (B : Type*) [Ring B] : Function.Bijective (Induced.mul B B) := by
  refine ⟨fun z w h => ?_, mul_surjective⟩
  have key : ∀ z : Induced B B B,
      z = Submodule.Quotient.mk (Induced.mul B B z ⊗ₜ[ℤ] (1 : B)) := fun z => by
    refine Submodule.Quotient.induction_on _ z fun w => ?_
    induction w using TensorProduct.induction_on with
    | zero => rw [Submodule.Quotient.mk_zero, map_zero, zero_tmul, Submodule.Quotient.mk_zero]
    | tmul a a' =>
      rw [mul_mk_tmul]
      refine ((Submodule.Quotient.eq _).2 ?_).symm
      refine Submodule.subset_span ⟨(a, a', 1), ?_⟩
      simp only [smul_eq_mul, mul_one]
    | add w w' hw hw' =>
      rw [Submodule.Quotient.mk_add, map_add, add_tmul, Submodule.Quotient.mk_add, ← hw, ← hw']
  rw [key z, key w, h]

/-- Example over a field: on `(ℚ × ℚ) ⊗_ℚ (ℚ × ℚ)` the multiplication map sends the class of
`(1, 0) ⊗ (0, 1)` to zero, and this class is not zero, so the map is not injective. -/
theorem mul_not_injective_prod :
    Induced.mul ℚ (ℚ × ℚ)
        (Submodule.Quotient.mk (((1 : ℚ), (0 : ℚ)) ⊗ₜ[ℤ] ((0 : ℚ), (1 : ℚ)))) = 0 ∧
      ¬ Function.Injective (Induced.mul ℚ (ℚ × ℚ)) := by
  have h0 : Induced.mul ℚ (ℚ × ℚ)
      (Submodule.Quotient.mk (((1 : ℚ), (0 : ℚ)) ⊗ₜ[ℤ] ((0 : ℚ), (1 : ℚ)))) = 0 := by
    rw [mul_mk_tmul]
    ext <;> simp
  refine ⟨h0, fun hinj => ?_⟩
  obtain ⟨t, ht⟩ := exists_frobeniusForm_fst_add_snd
  have hz := hinj (h0.trans (map_zero _).symm)
  have h1 := congrArg (fun z => t.tensorHat z 1) hz
  simp only [FrobeniusForm.tensorHat_mk, map_zero, LinearMap.zero_apply, ht] at h1
  simpa using congrArg Prod.snd h1

/-- For an algebra `A` over a commutative ring `B`, the source `A ⊗_B A` of the multiplication
map is the tensor product `A ⊗[B] A` of Mathlib, class of `a ⊗ a'` to `a ⊗ₜ a'`, and the
multiplication map becomes `LinearMap.mul'`. -/
theorem exists_addEquiv_mul' (B : Type*) (A : Type*) [CommRing B] [Ring A] [Algebra B A] :
    ∃ e : Induced B A A ≃+ A ⊗[B] A,
      (∀ a a' : A, e (Submodule.Quotient.mk (a ⊗ₜ[ℤ] a')) = a ⊗ₜ[B] a') ∧
        ∀ z, LinearMap.mul' B A (e z) = Induced.mul B A z := by
  let g : A ⊗[ℤ] A →ₗ[A] A ⊗[B] A := AlgebraTensorModule.lift
    { toFun := fun a => (TensorProduct.mk B A A a).restrictScalars ℤ
      map_add' := fun a c => LinearMap.ext fun a' => add_tmul a c a'
      map_smul' := fun c a => LinearMap.ext fun a' => rfl }
  have hg : Submodule.span A (Set.range fun p : A × B × A =>
      (p.1 * (p.2.1 • 1)) ⊗ₜ[ℤ] p.2.2 - p.1 ⊗ₜ[ℤ] (p.2.1 • p.2.2)) ≤ LinearMap.ker g :=
    Submodule.span_le.2 <| by
      rintro _ ⟨⟨a, b, a'⟩, rfl⟩
      change (a * (b • 1)) ⊗ₜ[B] a' - a ⊗ₜ[B] (b • a') = 0
      rw [mul_smul_comm, mul_one, smul_tmul, sub_self]
  let f : A ⊗[B] A →+ Induced B A A := TensorProduct.liftAddHom
    { toFun := fun a =>
        { toFun := fun a' => Submodule.Quotient.mk (a ⊗ₜ[ℤ] a')
          map_zero' := by rw [tmul_zero, Submodule.Quotient.mk_zero]
          map_add' := fun x y => by rw [tmul_add, Submodule.Quotient.mk_add] }
      map_zero' := AddMonoidHom.ext fun a' => by
        change (Submodule.Quotient.mk ((0 : A) ⊗ₜ[ℤ] a') : Induced B A A) = 0
        rw [zero_tmul, Submodule.Quotient.mk_zero]
      map_add' := fun a c => AddMonoidHom.ext fun a' => by
        change (Submodule.Quotient.mk ((a + c) ⊗ₜ[ℤ] a') : Induced B A A) =
          Submodule.Quotient.mk (a ⊗ₜ[ℤ] a') + Submodule.Quotient.mk (c ⊗ₜ[ℤ] a')
        rw [add_tmul, Submodule.Quotient.mk_add] }
    (fun b a a' => by
      change (Submodule.Quotient.mk ((b • a) ⊗ₜ[ℤ] a') : Induced B A A) =
        Submodule.Quotient.mk (a ⊗ₜ[ℤ] (b • a'))
      refine (Submodule.Quotient.eq _).2 (Submodule.subset_span ⟨(a, b, a'), ?_⟩)
      simp only [mul_smul_comm, mul_one])
  have hfg : ∀ z, f (Submodule.liftQ _ g hg z) = z := fun z => by
    refine Submodule.Quotient.induction_on _ z fun w => ?_
    induction w using TensorProduct.induction_on with
    | zero => rw [Submodule.Quotient.mk_zero, map_zero, map_zero]
    | tmul a a' => rfl
    | add w w' hw hw' => rw [Submodule.Quotient.mk_add, map_add, map_add, hw, hw']
  have hgf : ∀ x, Submodule.liftQ _ g hg (f x) = x := fun x => by
    induction x using TensorProduct.induction_on with
    | zero => rw [map_zero, map_zero]
    | tmul a a' => rfl
    | add x y hx hy => rw [map_add, map_add, hx, hy]
  refine ⟨{ toFun := Submodule.liftQ _ g hg, invFun := f, left_inv := hfg, right_inv := hgf,
            map_add' := map_add _ }, fun a a' => rfl, fun z => ?_⟩
  refine Submodule.Quotient.induction_on _ z fun w => ?_
  induction w using TensorProduct.induction_on with
  | zero => rw [Submodule.Quotient.mk_zero, map_zero, map_zero, map_zero]
  | tmul a a' => exact LinearMap.mul'_apply
  | add w w' hw hw' => rw [Submodule.Quotient.mk_add, map_add, map_add, map_add, hw, hw']

end InducedMulSanity

namespace CasimirSanity

open TensorProduct Module FrobeniusFormSanity

variable {B : Type*} {A : Type*} [Ring B] [Ring A] [Module B A] [IsScalarTower B A A]

/-- Under the bijection `A ⊗_B A → Hom_B(A, A)` of a Frobenius form, which sends the class of
`x ⊗ y` to `a' ↦ t(a' x) y`, the Casimir element corresponds to the identity of `A`. -/
theorem tensorHatEquiv_casimir (t : FrobeniusForm B A) (a' : A) :
    t.tensorHatEquiv t.casimir a' = a' := by
  change t.tensorHatEquiv (t.tensorHatEquiv.symm (LinearMap.mulRight B 1)) a' = a'
  rw [AddEquiv.apply_symm_apply, LinearMap.mulRight_apply, mul_one]

/-- `(t ⊗ 1)(a' π) = a'` for the Casimir element `π`, where `t ⊗ 1` sends the class of `x ⊗ y`
to `t(x) y`. -/
theorem tensorOne_smul_casimir (t : FrobeniusForm B A) (a' : A) :
    t.tensorOne (a' • t.casimir) = a' :=
  tensorHatEquiv_casimir t a'

/-- `(t ⊗ 1)(π) = 1` for the Casimir element `π`. -/
theorem tensorOne_casimir (t : FrobeniusForm B A) : t.tensorOne t.casimir = 1 := by
  rw [← one_smul A t.casimir, tensorOne_smul_casimir]

/-- The Casimir element is the only element `z` of `A ⊗_B A` with `(t ⊗ 1)(a' z) = a'` for
every `a'`. -/
theorem eq_casimir_of_forall_tensorOne_smul (t : FrobeniusForm B A) (z : Induced B A A)
    (h : ∀ a', t.tensorOne (a' • z) = a') : z = t.casimir :=
  t.tensorHatEquiv.injective <| LinearMap.ext fun a' =>
    (h a').trans (tensorHatEquiv_casimir t a').symm

/-- The value of `t ⊗ 1` on the class of a pure tensor. -/
theorem tensorOne_mk_tmul (t : FrobeniusForm B A) (x y : A) :
    t.tensorOne (Submodule.Quotient.mk (x ⊗ₜ[ℤ] y)) = t.toLinearMap x • y :=
  rfl

/-- The unit of the adjunction sends `a` to `a π`: the Casimir element is its value at `1`. -/
theorem adjunctionUnit_apply (t : FrobeniusForm B A) (a : A) :
    t.adjunctionUnit a = a • t.casimir := by
  rw [FrobeniusForm.casimir, ← map_smul, smul_eq_mul, mul_one]

/-- Right multiplication by `c` on the second factor of `A ⊗_B A`: it sends the class of
`x ⊗ y` to the class of `x ⊗ y c`. -/
noncomputable def mulRightSnd (c : A) : Induced B A A →ₗ[A] Induced B A A :=
  Submodule.mapQ _ _ (AlgebraTensorModule.lTensor A A (LinearMap.mulRight ℤ c))
    (Submodule.span_le.2 <| by
      rintro _ ⟨⟨a, b, m⟩, rfl⟩
      rw [SetLike.mem_coe, Submodule.mem_comap]
      refine Submodule.subset_span ⟨(a, b, m * c), ?_⟩
      simp only [AlgebraTensorModule.coe_lTensor, map_sub, LinearMap.lTensor_tmul,
        LinearMap.mulRight_apply, smul_mul_assoc])

/-- The value of the right multiplication on the class of a pure tensor. -/
theorem mulRightSnd_mk_tmul (c x y : A) :
    mulRightSnd (B := B) c (Submodule.Quotient.mk (x ⊗ₜ[ℤ] y)) =
      Submodule.Quotient.mk (x ⊗ₜ[ℤ] (y * c)) :=
  rfl

/-- The Casimir element commutes with `A`: `c π = π c` in the bimodule `A ⊗_B A`. -/
theorem smul_casimir (t : FrobeniusForm B A) (c : A) :
    c • t.casimir = mulRightSnd c t.casimir := by
  have key : ∀ (z : Induced B A A) (a' : A),
      t.tensorHatEquiv (mulRightSnd c z) a' = t.tensorHatEquiv z a' * c := fun z a' => by
    refine Submodule.Quotient.induction_on _ z fun w => ?_
    induction w using TensorProduct.induction_on with
    | zero => simp only [Submodule.Quotient.mk_zero, map_zero, LinearMap.zero_apply, zero_mul]
    | tmul x y =>
      rw [mulRightSnd_mk_tmul]
      change t.tensorHat _ a' = t.tensorHat _ a' * c
      rw [FrobeniusForm.tensorHat_mk, FrobeniusForm.tensorHat_mk, smul_mul_assoc]
    | add w w' hw hw' =>
      simp only [Submodule.Quotient.mk_add, map_add, LinearMap.add_apply, hw, hw', add_mul]
  refine t.tensorHatEquiv.injective (LinearMap.ext fun a' => ?_)
  rw [FrobeniusForm.tensorHatEquiv_smul, key, tensorHatEquiv_casimir, tensorHatEquiv_casimir]

/-- The map `1 ⊗ t` from `A ⊗_B A` to `A`: it sends the class of `x ⊗ y` to `x t(y)`. -/
noncomputable def oneTensor (t : FrobeniusForm B A) : Induced B A A →ₗ[A] A :=
  Submodule.liftQ _ (AlgebraTensorModule.lift
    { toFun := fun a => (LinearMap.mulLeft ℤ a).comp
        ((LinearMap.toSpanSingleton B A 1).comp t.toLinearMap).toAddMonoidHom.toIntLinearMap
      map_add' := fun x y => LinearMap.ext fun z => by
        simp only [LinearMap.comp_apply, LinearMap.mulLeft_apply, add_mul, LinearMap.add_apply]
      map_smul' := fun c x => LinearMap.ext fun z => by
        simp only [LinearMap.comp_apply, LinearMap.mulLeft_apply, smul_eq_mul, mul_assoc,
          RingHom.id_apply, LinearMap.smul_apply] })
    (Submodule.span_le.2 <| by
      rintro _ ⟨⟨a, b, a'⟩, rfl⟩
      simp only [SetLike.mem_coe, LinearMap.mem_ker, AlgebraTensorModule.lift_apply, map_sub,
        lift.tmul, LinearMap.coe_restrictScalars, LinearMap.coe_mk, AddHom.coe_mk,
        LinearMap.comp_apply, LinearMap.mulLeft_apply, AddMonoidHom.coe_toIntLinearMap,
        LinearMap.toAddMonoidHom_coe, LinearMap.toSpanSingleton_apply, map_smul, mul_assoc,
        smul_one_mul, sub_self])

/-- The value of `1 ⊗ t` on the class of a pure tensor. -/
theorem oneTensor_mk_tmul (t : FrobeniusForm B A) (x y : A) :
    oneTensor t (Submodule.Quotient.mk (x ⊗ₜ[ℤ] y)) = x * (t.toLinearMap y • 1) :=
  rfl

/-- `(1 ⊗ t)(π) = 1` for the Casimir element `π`. -/
theorem oneTensor_casimir (t : FrobeniusForm B A) : oneTensor t t.casimir = 1 := by
  have := t.finite
  have := t.projective
  obtain ⟨n, F, hF⟩ := Module.Finite.exists_fin' B A
  obtain ⟨s, hs⟩ := Module.projective_lifting_property F LinearMap.id hF
  have h : t.casimir = Submodule.Quotient.mk
      (∑ i, t.dualEquiv.symm (LinearMap.proj i ∘ₗ s) ⊗ₜ[ℤ] F (Pi.single i 1)) :=
    (eq_casimir_of_forall_tensorOne_smul t _ fun a' =>
      LinearMap.congr_fun (t.tensorHat_mk_dualBasis F s hs LinearMap.id) a').symm
  rw [h, ← Submodule.mkQ_apply, map_sum, map_sum]
  simp only [Submodule.mkQ_apply, oneTensor_mk_tmul]
  simpa using t.sum_dualEquiv_symm_mul_smul_one F s hs 1

/-- Example: for the identity form of a ring over itself the Casimir element is the class of
`1 ⊗ 1`, and the multiplication map sends it to `1`. -/
theorem self_casimir (B : Type*) [Ring B] :
    (self B).casimir = Submodule.Quotient.mk ((1 : B) ⊗ₜ[ℤ] (1 : B)) ∧
      Induced.mul B B (self B).casimir = 1 := by
  have h : (self B).casimir = Submodule.Quotient.mk ((1 : B) ⊗ₜ[ℤ] (1 : B)) :=
    (eq_casimir_of_forall_tensorOne_smul (self B) _ fun a' => by
      rw [← Submodule.Quotient.mk_smul, smul_tmul', smul_eq_mul, mul_one, tensorOne_mk_tmul]
      exact mul_one a').symm
  refine ⟨h, ?_⟩
  rw [h, InducedMulSanity.mul_mk_tmul, mul_one]

/-- Example over a field: for the sum of the coordinates on `ℚ × ℚ` over `ℚ` the Casimir element
is the class of `(1, 0) ⊗ (1, 0) + (0, 1) ⊗ (0, 1)`, the multiplication map sends it to `1`,
and it is not the class of `1 ⊗ 1`. -/
theorem casimir_fst_add_snd (t : FrobeniusForm ℚ (ℚ × ℚ))
    (ht : t.toLinearMap = LinearMap.fst ℚ ℚ ℚ + LinearMap.snd ℚ ℚ ℚ) :
    t.casimir = Submodule.Quotient.mk (((1 : ℚ), (0 : ℚ)) ⊗ₜ[ℤ] ((1 : ℚ), (0 : ℚ)) +
        ((0 : ℚ), (1 : ℚ)) ⊗ₜ[ℤ] ((0 : ℚ), (1 : ℚ))) ∧
      Induced.mul ℚ (ℚ × ℚ) t.casimir = 1 ∧
      t.casimir ≠ Submodule.Quotient.mk ((1 : ℚ × ℚ) ⊗ₜ[ℤ] (1 : ℚ × ℚ)) := by
  have h : t.casimir = Submodule.Quotient.mk (((1 : ℚ), (0 : ℚ)) ⊗ₜ[ℤ] ((1 : ℚ), (0 : ℚ)) +
      ((0 : ℚ), (1 : ℚ)) ⊗ₜ[ℤ] ((0 : ℚ), (1 : ℚ))) :=
    (eq_casimir_of_forall_tensorOne_smul t _ fun a' => by
      rw [← Submodule.Quotient.mk_smul, smul_add, smul_tmul', smul_tmul',
        Submodule.Quotient.mk_add, map_add, tensorOne_mk_tmul, tensorOne_mk_tmul, ht]
      ext <;> simp).symm
  refine ⟨h, ?_, fun h1 => ?_⟩
  · rw [h, Submodule.Quotient.mk_add, map_add, InducedMulSanity.mul_mk_tmul,
      InducedMulSanity.mul_mk_tmul]
    ext <;> simp
  · have h2 := tensorOne_casimir t
    rw [h1, tensorOne_mk_tmul, ht] at h2
    have h3 := congrArg Prod.fst h2
    norm_num at h3

/-- Example of the dependence on the form: for twice the identity of `ℚ` over itself, which
is a Frobenius form, the Casimir element is the class of `1/2 ⊗ 1`, and the multiplication map
sends it to `1/2`. -/
theorem casimir_two_smul_id :
    (∃ t : FrobeniusForm ℚ ℚ, t.toLinearMap = (2 : ℚ) • LinearMap.id) ∧
      ∀ t : FrobeniusForm ℚ ℚ, t.toLinearMap = (2 : ℚ) • LinearMap.id →
        t.casimir = Submodule.Quotient.mk ((1 / 2 : ℚ) ⊗ₜ[ℤ] (1 : ℚ)) ∧
          Induced.mul ℚ ℚ t.casimir = 1 / 2 := by
  refine ⟨⟨{ toLinearMap := (2 : ℚ) • LinearMap.id
             map_mul_smul_one := fun a b => by simp; ring
             projective := inferInstance
             finite := inferInstance
             bijective_frobeniusHat :=
               ⟨fun a c h => by simpa using LinearMap.congr_fun h 1,
                fun f => ⟨f 1 / 2, LinearMap.ext fun a' => by
                  have h := f.map_smul a' 1
                  rw [smul_eq_mul, mul_one] at h
                  rw [LinearMap.frobeniusHat_apply, LinearMap.smul_apply, LinearMap.id_apply, h,
                    smul_eq_mul, smul_eq_mul]
                  ring⟩⟩ }, rfl⟩, fun t ht => ?_⟩
  have h : t.casimir = Submodule.Quotient.mk ((1 / 2 : ℚ) ⊗ₜ[ℤ] (1 : ℚ)) :=
    (eq_casimir_of_forall_tensorOne_smul t _ fun a' => by
      rw [← Submodule.Quotient.mk_smul, smul_tmul', tensorOne_mk_tmul, ht]
      simp
      ring).symm
  refine ⟨h, ?_⟩
  rw [h, InducedMulSanity.mul_mk_tmul, mul_one]

end CasimirSanity

namespace InductionSanity

open TensorProduct Module CategoryTheory

universe u v w

variable {B : Type u} {A : Type v} [Ring B] [Ring A] [Module B A]

/-- The induction functor sends a `B`-module `M` to `A ⊗_B M`, on which `A` acts by left
multiplication on the first factor. -/
theorem smul_mk_tmul [IsScalarTower B A A] (M : ModuleCat.{w} B) (c a : A) (m : M) :
    c • (Submodule.Quotient.mk (a ⊗ₜ[ℤ] m) : (ModuleCat.induction B A).obj M) =
      Submodule.Quotient.mk ((c * a) ⊗ₜ[ℤ] m) :=
  rfl

/-- In `A ⊗_B M` the classes of `a b ⊗ m` and `a ⊗ b m` agree. -/
theorem mk_mul_smul_one_tmul [IsScalarTower B A A] (M : ModuleCat.{w} B) (a : A) (b : B)
    (m : M) :
    (Submodule.Quotient.mk ((a * (b • 1)) ⊗ₜ[ℤ] m) : (ModuleCat.induction B A).obj M) =
      Submodule.Quotient.mk (a ⊗ₜ[ℤ] (b • m)) :=
  (Submodule.Quotient.eq _).2 (Submodule.subset_span ⟨(a, b, m), rfl⟩)

variable [IsScalarTower B A A]

/-- The induction functor sends a `B`-linear map `g` to `a ⊗ m ↦ a ⊗ g(m)`. -/
theorem map_mk_tmul {M N : ModuleCat.{w} B} (g : M ⟶ N) (a : A) (m : M) :
    ((ModuleCat.induction B A).map g).hom (Submodule.Quotient.mk (a ⊗ₜ[ℤ] m)) =
      Submodule.Quotient.mk (a ⊗ₜ[ℤ] g.hom m) :=
  rfl

/-- The bijection between the `A`-linear maps `A ⊗_B M → N` and the `B`-linear maps from `M` to
the restriction of `N`: a map `g` corresponds to `m ↦ g(1 ⊗ m)`. -/
noncomputable def homEquiv (M : ModuleCat.{max v w} B) (N : ModuleCat.{max v w} A) :
    ((ModuleCat.induction B A).obj M ⟶ N) ≃
      (M ⟶ (ModuleCat.restrictScalars (RingHom.smulOneHom : B →+* A)).obj N) where
  toFun g :=
    let g' : Module.Induced B A M →ₗ[A] N := g.hom
    ModuleCat.ofHom (Y := (ModuleCat.restrictScalars (RingHom.smulOneHom : B →+* A)).obj N)
      { toFun := fun m => g' (Submodule.Quotient.mk ((1 : A) ⊗ₜ[ℤ] m))
        map_add' := fun m m' => by
          rw [tmul_add, Submodule.Quotient.mk_add, map_add]
          rfl
        map_smul' := fun b m => by
          change g' (Submodule.Quotient.mk ((1 : A) ⊗ₜ[ℤ] (b • m))) =
            (b • (1 : A)) • g' (Submodule.Quotient.mk ((1 : A) ⊗ₜ[ℤ] m))
          rw [← map_smul, ← Submodule.Quotient.mk_smul, smul_tmul', smul_eq_mul, mul_one]
          congr 1
          have h := mk_mul_smul_one_tmul M (1 : A) b m
          rw [one_mul] at h
          exact h.symm }
  invFun φ :=
    let φ' : M →ₗ[ℤ] N := (φ.hom.toAddMonoidHom : M →+ N).toIntLinearMap
    ModuleCat.ofHom <| Submodule.liftQ _
      (AlgebraTensorModule.lift (LinearMap.toSpanSingleton A (M →ₗ[ℤ] N) φ'))
      (Submodule.span_le.2 <| by
        rintro _ ⟨⟨a, b, m⟩, rfl⟩
        have h : φ' (b • m) = (b • (1 : A)) • φ' m := φ.hom.map_smul b m
        rw [SetLike.mem_coe, LinearMap.mem_ker, map_sub]
        change (a * (b • 1)) • φ' m - a • φ' (b • m) = 0
        rw [h, mul_smul, sub_self])
  left_inv g := ModuleCat.hom_ext <| Submodule.linearMap_qext _ <|
    AlgebraTensorModule.ext fun a m => by
      let g' : Module.Induced B A M →ₗ[A] N := g.hom
      change a • g' (Submodule.Quotient.mk ((1 : A) ⊗ₜ[ℤ] m)) =
        g' (Submodule.Quotient.mk (a ⊗ₜ[ℤ] m))
      rw [← map_smul, ← Submodule.Quotient.mk_smul, smul_tmul', smul_eq_mul, mul_one]
  right_inv φ := ModuleCat.hom_ext <| LinearMap.ext fun m => by
    let φ' : M →ₗ[ℤ] N := (φ.hom.toAddMonoidHom : M →+ N).toIntLinearMap
    change (1 : A) • φ' m = φ' m
    exact one_smul A _

/-- Induction is left adjoint to the restriction of scalars along `b ↦ b • 1`. -/
noncomputable def adjunction :
    ModuleCat.induction.{u, v, max v w} B A ⊣
      ModuleCat.restrictScalars.{max v w} (RingHom.smulOneHom : B →+* A) :=
  Adjunction.mkOfHomEquiv
    { homEquiv := homEquiv
      homEquiv_naturality_left_symm := fun _ _ => ModuleCat.hom_ext <|
        Submodule.linearMap_qext _ <| AlgebraTensorModule.ext fun _ _ => rfl
      homEquiv_naturality_right := fun _ _ => rfl }

/-- Under the adjunction an `A`-linear map `g` on `A ⊗_B M` corresponds to `m ↦ g(1 ⊗ m)`. -/
theorem adjunction_homEquiv_apply {M : ModuleCat.{max v w} B} {N : ModuleCat.{max v w} A}
    (g : (ModuleCat.induction B A).obj M ⟶ N) (m : M) :
    ((adjunction.{u, v, w}.homEquiv M N) g).hom m =
      g.hom (Submodule.Quotient.mk ((1 : A) ⊗ₜ[ℤ] m)) :=
  rfl

/-- The unit of the adjunction sends `m` to `1 ⊗ m`. -/
theorem adjunction_unit_app_apply (M : ModuleCat.{max v w} B) (m : M) :
    (adjunction.{u, v, w}.unit.app M).hom m = Submodule.Quotient.mk ((1 : A) ⊗ₜ[ℤ] m) :=
  rfl

/-- The counit of the adjunction sends `a ⊗ n` to `a n`. -/
theorem adjunction_counit_app_apply (N : ModuleCat.{max v w} A) (a : A) (n : N) :
    ((adjunction.{u, v, w} (B := B) (A := A)).counit.app N).hom (Submodule.Quotient.mk (a ⊗ₜ[ℤ]
      (n : (ModuleCat.restrictScalars (RingHom.smulOneHom : B →+* A)).obj N))) = a • n :=
  rfl

/-- For commutative rings the induction functor is the extension of scalars of Mathlib. -/
theorem nonempty_iso_extendScalars (B : Type u) (A : Type v) [CommRing B] [CommRing A]
    [Algebra B A] :
    Nonempty (ModuleCat.induction.{u, v, max v w} B A ≅
      ModuleCat.extendScalars.{u, v, max v w} (algebraMap B A)) := by
  have adj := adjunction.{u, v, w} (B := B) (A := A)
  rw [RingHom.smulOneHom_eq_algebraMap] at adj
  exact ⟨adj.leftAdjointUniq (ModuleCat.extendRestrictScalarsAdj.{w} (algebraMap B A))⟩

/-- Example: the induction functor sends the `B`-module `B` to a module isomorphic to `A`. -/
theorem nonempty_linearEquiv_obj_self (B : Type u) (A : Type v) [Ring B] [Ring A] [Module B A]
    [IsScalarTower B A A] :
    Nonempty ((ModuleCat.induction B A).obj (ModuleCat.of B B) ≃ₗ[A] A) := by
  let F : Module.Induced B A B →ₗ[A] A := Submodule.liftQ _
    (AlgebraTensorModule.lift (LinearMap.toSpanSingleton A (B →ₗ[ℤ] A)
      (LinearMap.toSpanSingleton B A 1).toAddMonoidHom.toIntLinearMap))
    (Submodule.span_le.2 <| by
      rintro _ ⟨⟨a, b, b'⟩, rfl⟩
      rw [SetLike.mem_coe, LinearMap.mem_ker, map_sub]
      change (a * (b • 1)) * (b' • (1 : A)) - a * ((b • b') • (1 : A)) = 0
      rw [mul_assoc, smul_one_mul, smul_smul, smul_eq_mul, sub_self])
  have hF : ∀ (a : A) (b : B), F (Submodule.Quotient.mk (a ⊗ₜ[ℤ] b)) = a * (b • 1) :=
    fun a b => rfl
  have key : ∀ z : Module.Induced B A B, z = Submodule.Quotient.mk (F z ⊗ₜ[ℤ] (1 : B)) :=
    fun z => by
      refine Submodule.Quotient.induction_on _ z fun x => ?_
      induction x using TensorProduct.induction_on with
      | zero => rw [Submodule.Quotient.mk_zero, map_zero, zero_tmul, Submodule.Quotient.mk_zero]
      | tmul a b =>
        have h := mk_mul_smul_one_tmul (ModuleCat.of B B) a b 1
        rw [smul_eq_mul, mul_one] at h
        rw [hF]
        exact h.symm
      | add x y hx hy =>
        rw [Submodule.Quotient.mk_add, map_add, add_tmul, Submodule.Quotient.mk_add, ← hx, ← hy]
  exact ⟨LinearEquiv.ofBijective F ⟨fun z z' h => by rw [key z, key z', h],
    fun a => ⟨Submodule.Quotient.mk (a ⊗ₜ[ℤ] (1 : B)), by rw [hF, one_smul, mul_one]⟩⟩⟩

/-- Example of a value: induction from `ℤ` to `ℤ/2` kills the nonzero module `ℤ/3`. -/
theorem subsingleton_obj_zmod :
    Subsingleton ((ModuleCat.induction ℤ (ZMod 2)).obj (ModuleCat.of ℤ (ZMod 3))) := by
  refine ⟨fun z z' => ?_⟩
  have key : ∀ z : Module.Induced ℤ (ZMod 2) (ZMod 3), z = 0 := fun z => by
    refine Submodule.Quotient.induction_on _ z fun x => ?_
    induction x using TensorProduct.induction_on with
    | zero => rfl
    | tmul a m =>
      have hm : (4 : ℤ) • m = m := by
        revert m
        decide
      have h4 : (4 : ℤ) • (1 : ZMod 2) = 0 := by decide
      have h := (Submodule.Quotient.eq (Submodule.span (ZMod 2) (Set.range
        fun p : ZMod 2 × ℤ × ZMod 3 =>
          (p.1 * (p.2.1 • 1)) ⊗ₜ[ℤ] p.2.2 - p.1 ⊗ₜ[ℤ] (p.2.1 • p.2.2)))).2
        (Submodule.subset_span ⟨(a, 4, m), rfl⟩)
      rw [hm, h4, mul_zero, zero_tmul, Submodule.Quotient.mk_zero] at h
      exact h.symm
    | add x y hx hy => rw [Submodule.Quotient.mk_add, hx, hy, add_zero]
  exact (key z).trans (key z').symm

/-- For commutative rings the induction functor is linear over `B`: it sends the multiplication
by `b` on `M` to the multiplication by the image of `b` on `A ⊗_B M`. -/
theorem map_smul_id (B : Type u) (A : Type v) [CommRing B] [CommRing A] [Algebra B A]
    (M : ModuleCat.{w} B) (b : B) :
    (ModuleCat.induction B A).map (b • 𝟙 M) =
      algebraMap B A b • 𝟙 ((ModuleCat.induction B A).obj M) :=
  ModuleCat.hom_ext <| Submodule.linearMap_qext _ <| AlgebraTensorModule.ext fun a m => by
    have h := mk_mul_smul_one_tmul M a b m
    rw [← Algebra.algebraMap_eq_smul_one, mul_comm] at h
    exact h.symm

end InductionSanity
