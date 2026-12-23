import Canon.Skein.Graph.SkeinAlgebra
import Mathlib.Algebra.MonoidAlgebra.Basic
import Mathlib.Algebra.MonoidAlgebra.Module

noncomputable section

namespace Skein

variable (R : Type*) [CommRing R]

section Comm

variable (M : Type*) [CommMonoid M]

/-- The relations `X_{ab} = X_a X_b` and `X_1 = 1` on polynomials in the elements of a commutative
monoid `M`, the shape of `unionRel` once union is a monoid on graph classes.
Catalogue: qt-con-product-of-graphs-in-x-and-the-algebra-rg-n-x. -/
def monoidRel (p q : MvPolynomial M R) : Prop :=
  (∃ a b : M, p = .X (a * b) ∧ q = .X a * .X b) ∨ (p = .X 1 ∧ q = 1)

/-- The monoid map `a ↦ [X_a]` from `M` to `MvPolynomial M R / (X_{ab} = X_a X_b, X_1 = 1)`.
Catalogue: qt-con-product-of-graphs-in-x-and-the-algebra-rg-n-x. -/
def monoidRelOf : M →* RingQuot (monoidRel R M) where
  toFun a := RingQuot.mkAlgHom R (monoidRel R M) (.X a)
  map_one' := by
    rw [RingQuot.mkAlgHom_rel R (s := monoidRel R M) (Or.inr ⟨rfl, rfl⟩), map_one]
  map_mul' a b := by
    rw [RingQuot.mkAlgHom_rel R (s := monoidRel R M) (Or.inl ⟨a, b, rfl, rfl⟩), map_mul]

/-- The map `R[M] → MvPolynomial M R / (X_{ab} = X_a X_b, X_1 = 1)` sending `a` to the class
of `X_a`.
Catalogue: qt-con-product-of-graphs-in-x-and-the-algebra-rg-n-x. -/
def monoidRelToQuot : MonoidAlgebra R M →ₐ[R] RingQuot (monoidRel R M) :=
  MonoidAlgebra.lift R _ M (monoidRelOf R M)

/-- The map `MvPolynomial M R / (X_{ab} = X_a X_b, X_1 = 1) → R[M]` sending the class of `X_a`
to `a`.
Catalogue: qt-con-product-of-graphs-in-x-and-the-algebra-rg-n-x. -/
def quotToMonoidAlgebra : RingQuot (monoidRel R M) →ₐ[R] MonoidAlgebra R M :=
  RingQuot.liftAlgHom R ⟨MvPolynomial.aeval fun a ↦ MonoidAlgebra.of R M a, by
    rintro p q (⟨a, b, rfl, rfl⟩ | ⟨rfl, rfl⟩)
    · simp only [MvPolynomial.aeval_X, map_mul]
    · simp only [MvPolynomial.aeval_X, map_one]⟩

/-- `quotToMonoidAlgebra` sends the class of `X_a` to `a`.
Catalogue: qt-con-product-of-graphs-in-x-and-the-algebra-rg-n-x. -/
theorem quotToMonoidAlgebra_mk_X (a : M) :
    quotToMonoidAlgebra R M (RingQuot.mkAlgHom R (monoidRel R M) (.X a)) =
      MonoidAlgebra.of R M a := by
  rw [quotToMonoidAlgebra, RingQuot.liftAlgHom_mkAlgHom_apply]
  exact MvPolynomial.aeval_X _ a

/-- For a commutative monoid `M`, `MvPolynomial M R` modulo `X_{ab} = X_a X_b` and `X_1 = 1` is
the monoid algebra `R[M]`, the class of `X_a` going to `MonoidAlgebra.of R M a`; applied to a
union monoid on `GraphIn X n` it would make `GraphAlgebra X R n` the monoid algebra.
Catalogue: qt-con-product-of-graphs-in-x-and-the-algebra-rg-n-x. -/
def monoidRelAlgEquiv : RingQuot (monoidRel R M) ≃ₐ[R] MonoidAlgebra R M :=
  AlgEquiv.ofAlgHom (quotToMonoidAlgebra R M) (monoidRelToQuot R M)
    ((MonoidAlgebra.lift R _ M).symm.injective <| MonoidHom.ext fun a ↦ by
      change quotToMonoidAlgebra R M (monoidRelToQuot R M (MonoidAlgebra.of R M a)) =
        MonoidAlgebra.of R M a
      rw [monoidRelToQuot, MonoidAlgebra.lift_of]
      exact quotToMonoidAlgebra_mk_X R M a)
    (RingQuot.ringQuot_ext' _ _ _ <| MvPolynomial.algHom_ext fun a ↦ by
      change monoidRelToQuot R M (quotToMonoidAlgebra R M
        (RingQuot.mkAlgHom R (monoidRel R M) (.X a))) = RingQuot.mkAlgHom R (monoidRel R M) (.X a)
      rw [quotToMonoidAlgebra_mk_X, monoidRelToQuot, MonoidAlgebra.lift_of]
      rfl)

/-- Under `monoidRelAlgEquiv`, the class of `X_a` goes to the basis element `a` of `R[M]`.
Catalogue: qt-con-product-of-graphs-in-x-and-the-algebra-rg-n-x. -/
theorem monoidRelAlgEquiv_mk_X (a : M) :
    monoidRelAlgEquiv R M (RingQuot.mkAlgHom R (monoidRel R M) (.X a)) =
      MonoidAlgebra.of R M a :=
  quotToMonoidAlgebra_mk_X R M a

/-- For a commutative monoid `M`, the classes of the `X_a` form an `R`-basis of `MvPolynomial M R`
modulo `X_{ab} = X_a X_b` and `X_1 = 1`, the `a`-th element being the class of `X_a`.
Catalogue: qt-con-product-of-graphs-in-x-and-the-algebra-rg-n-x. -/
theorem exists_basis_monoidRel : ∃ b : Module.Basis M R (RingQuot (monoidRel R M)),
    ∀ a, b a = RingQuot.mkAlgHom R (monoidRel R M) (.X a) := by
  refine ⟨(MonoidAlgebra.basis M R).map (monoidRelAlgEquiv R M).symm.toLinearEquiv,
    fun a ↦ ?_⟩
  rw [Module.Basis.map_apply, MonoidAlgebra.basis_apply]
  apply (monoidRelAlgEquiv R M).injective
  rw [AlgEquiv.toLinearEquiv_apply, AlgEquiv.apply_symm_apply, monoidRelAlgEquiv_mk_X]
  rfl

end Comm

section NonComm

variable (M : Type*) [Monoid M]

/-- The relations `ι(ab) = ι a ι b` and `ι 1 = 1` on the free algebra on a monoid `M`, the shape
of `stackRel` once stacking is a monoid on relative graph classes with unit `E_e`.
Catalogue: qt-con-stacking-product-on-a-relative-skein-module. -/
def freeMonoidRel (p q : FreeAlgebra R M) : Prop :=
  (∃ a b : M, p = FreeAlgebra.ι R (a * b) ∧ q = FreeAlgebra.ι R a * FreeAlgebra.ι R b) ∨
    (p = FreeAlgebra.ι R 1 ∧ q = 1)

/-- The monoid map `a ↦ [ι a]` from `M` to `FreeAlgebra R M / (ι(ab) = ι a ι b, ι 1 = 1)`.
Catalogue: qt-con-stacking-product-on-a-relative-skein-module. -/
def freeMonoidRelOf : M →* RingQuot (freeMonoidRel R M) where
  toFun a := RingQuot.mkAlgHom R (freeMonoidRel R M) (FreeAlgebra.ι R a)
  map_one' := by
    rw [RingQuot.mkAlgHom_rel R (s := freeMonoidRel R M) (Or.inr ⟨rfl, rfl⟩), map_one]
  map_mul' a b := by
    rw [RingQuot.mkAlgHom_rel R (s := freeMonoidRel R M) (Or.inl ⟨a, b, rfl, rfl⟩), map_mul]

/-- The map `FreeAlgebra R M / (ι(ab) = ι a ι b, ι 1 = 1) → R[M]` sending the class of `ι a`
to `a`.
Catalogue: qt-con-stacking-product-on-a-relative-skein-module. -/
def freeQuotToMonoidAlgebra : RingQuot (freeMonoidRel R M) →ₐ[R] MonoidAlgebra R M :=
  RingQuot.liftAlgHom R ⟨FreeAlgebra.lift R fun a ↦ MonoidAlgebra.of R M a, by
    rintro p q (⟨a, b, rfl, rfl⟩ | ⟨rfl, rfl⟩)
    · simp only [FreeAlgebra.lift_ι_apply, map_mul]
    · simp only [FreeAlgebra.lift_ι_apply, map_one]⟩

/-- `freeQuotToMonoidAlgebra` sends the class of `ι a` to `a`.
Catalogue: qt-con-stacking-product-on-a-relative-skein-module. -/
theorem freeQuotToMonoidAlgebra_mk_ι (a : M) :
    freeQuotToMonoidAlgebra R M (RingQuot.mkAlgHom R (freeMonoidRel R M) (FreeAlgebra.ι R a)) =
      MonoidAlgebra.of R M a := by
  rw [freeQuotToMonoidAlgebra, RingQuot.liftAlgHom_mkAlgHom_apply]
  exact FreeAlgebra.lift_ι_apply _ a

/-- For any monoid `M`, the free `R`-algebra on `M` modulo `ι(ab) = ι a ι b` and `ι 1 = 1` is the
monoid algebra `R[M]`, the class of `ι a` going to `MonoidAlgebra.of R M a`; applied to a stacking
monoid on `RelGraphIn X x₀ n` it would make `RelGraphAlgebra X R n x₀` the monoid algebra.
Catalogue: qt-con-stacking-product-on-a-relative-skein-module. -/
def freeMonoidRelAlgEquiv : RingQuot (freeMonoidRel R M) ≃ₐ[R] MonoidAlgebra R M :=
  AlgEquiv.ofAlgHom (freeQuotToMonoidAlgebra R M) (MonoidAlgebra.lift R _ M (freeMonoidRelOf R M))
    ((MonoidAlgebra.lift R _ M).symm.injective <| MonoidHom.ext fun a ↦ by
      change freeQuotToMonoidAlgebra R M
        (MonoidAlgebra.lift R _ M (freeMonoidRelOf R M) (MonoidAlgebra.of R M a)) =
          MonoidAlgebra.of R M a
      rw [MonoidAlgebra.lift_of]
      exact freeQuotToMonoidAlgebra_mk_ι R M a)
    (RingQuot.ringQuot_ext' _ _ _ <| FreeAlgebra.hom_ext <| funext fun a ↦ by
      change MonoidAlgebra.lift R _ M (freeMonoidRelOf R M) (freeQuotToMonoidAlgebra R M
        (RingQuot.mkAlgHom R (freeMonoidRel R M) (FreeAlgebra.ι R a))) =
          RingQuot.mkAlgHom R (freeMonoidRel R M) (FreeAlgebra.ι R a)
      rw [freeQuotToMonoidAlgebra_mk_ι, MonoidAlgebra.lift_of]
      rfl)

/-- For any monoid `M`, the classes of the `ι a` form an `R`-basis of the free algebra on `M`
modulo `ι(ab) = ι a ι b` and `ι 1 = 1`, the `a`-th element being the class of `ι a`.
Catalogue: qt-con-stacking-product-on-a-relative-skein-module. -/
theorem exists_basis_freeMonoidRel : ∃ b : Module.Basis M R (RingQuot (freeMonoidRel R M)),
    ∀ a, b a = RingQuot.mkAlgHom R (freeMonoidRel R M) (FreeAlgebra.ι R a) := by
  refine ⟨(MonoidAlgebra.basis M R).map (freeMonoidRelAlgEquiv R M).symm.toLinearEquiv,
    fun a ↦ ?_⟩
  rw [Module.Basis.map_apply, MonoidAlgebra.basis_apply]
  apply (freeMonoidRelAlgEquiv R M).injective
  rw [AlgEquiv.toLinearEquiv_apply, AlgEquiv.apply_symm_apply]
  exact (freeQuotToMonoidAlgebra_mk_ι R M a).symm

end NonComm

end Skein
