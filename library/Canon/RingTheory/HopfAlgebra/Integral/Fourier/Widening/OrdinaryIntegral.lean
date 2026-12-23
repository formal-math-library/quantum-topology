import Canon.RingTheory.HopfAlgebra.Integral.Basic
import Canon.RingTheory.HopfAlgebra.Integral.Fourier
import Mathlib.Algebra.Category.CoalgCat.ComonEquivalence
import Mathlib.CategoryTheory.Monoidal.Internal.Module
import Mathlib.RingTheory.HopfAlgebra.Basic

universe u

open CategoryTheory MonoidalCategory TensorProduct

namespace CategoryTheory

variable {R : Type u} {H : Type u} [CommRing R] [Ring H] [Bialgebra R H]

/-- The multiplication of `H` as a monoid object of `ModuleCat R`, through Mathlib's
`Mon (ModuleCat R) ≌ AlgCat R`, is `LinearMap.mul'`. -/
theorem mul_monModuleEquivalenceAlgebra_inverse :
    ((ModuleCat.monModuleEquivalenceAlgebra (R := R)).inverse.obj (AlgCat.of R H)).mon.mul =
      ModuleCat.ofHom (LinearMap.mul' R H) :=
  rfl

/-- The counit of `H` as a comonoid object of `ModuleCat R`, through Mathlib's
`CoalgCat R ≌ Comon (ModuleCat R)`, is `Coalgebra.counit`. -/
theorem counit_comonEquivalence_functor :
    ((CoalgCat.comonEquivalence R).functor.obj (CoalgCat.of R H)).comon.counit =
      ModuleCat.ofHom (Coalgebra.counit (R := R) (A := H)) :=
  rfl

/-- LEFT = LEFT. For an ordinary bialgebra (so for every Hopf algebra) `H` over `R`, seen in
`ModuleCat R` with multiplication `mul'` and counit `ε`, a morphism `x : 𝟙_ ⟶ H` is a left
integral in Lyubashenko's monoidal sense (`m (F ⊗ x) = ε ⊗ x`) iff `l = x 1` is a left integral
`h l = ε(h) l` for the character `ε = Bialgebra.counitAlgHom R H`.
Not claimed: anything at `X` other than `𝟙_`; any comparison of `leftIntegralObject` with the
submodule `leftIntegrals`; one assembled bimonoid object (`m`, `ε` are bare). `H` lies in the
universe of `R`.
Ours: an agreement of variants; no printed statement. The nodes:
qt-def-object-of-left-integrals-intl (lyubashenko-invariants-mcg, §2.2, prose;
`CategoryTheory.IsLeftIntegral`, taken at `X = 𝟙_`) and qt-def-integral-in-a-hopf-algebra
(egno-tensor-categories, Definition 6.5.1; the counted `AlgHom.leftIntegrals`). -/
theorem isLeftIntegral_unit_iff_mem_leftIntegrals
    (x : 𝟙_ (ModuleCat.{u} R) ⟶ ModuleCat.of R H) :
    IsLeftIntegral (ModuleCat.ofHom (LinearMap.mul' R H))
        (ModuleCat.ofHom (Coalgebra.counit (R := R) (A := H))) x ↔
      x.hom 1 ∈ (Bialgebra.counitAlgHom R H).leftIntegrals := by
  have hL (h : H) (r : R) : (ModuleCat.of R H ◁ x ≫ ModuleCat.ofHom (LinearMap.mul' R H)).hom
      (h ⊗ₜ r) = r • (h * x.hom 1) := by
    rw [← mul_smul_comm, ← map_smul, smul_eq_mul, mul_one]
    rfl
  have hR (h : H) (r : R) : (ModuleCat.ofHom (Coalgebra.counit (R := R) (A := H)) ▷ _ ≫
      (λ_ _).hom ≫ x).hom (h ⊗ₜ r) = r • (Coalgebra.counit (R := R) h • x.hom 1) := by
    rw [smul_smul, ← map_smul, smul_eq_mul, mul_one, mul_comm]
    rfl
  rw [AlgHom.mem_leftIntegrals]
  constructor
  · intro hx h
    have := LinearMap.congr_fun (ModuleCat.hom_ext_iff.mp hx) (h ⊗ₜ 1)
    rw [hL, hR, one_smul, one_smul] at this
    rw [this, Bialgebra.counitAlgHom_apply]
  · intro hl
    refine ModuleCat.hom_ext (TensorProduct.ext' fun h r => ?_)
    rw [hL, hR, hl h, Bialgebra.counitAlgHom_apply]

/-- The form of the order: a Hopf algebra, with `m` and `ε` read off Mathlib's bundled monoid
and comonoid objects of `ModuleCat R`, and `x` the point `r ↦ r • l` of `l : H`. -/
theorem isLeftIntegral_toSpanSingleton_iff {H : Type u} [Ring H] [HopfAlgebra R H] (l : H) :
    IsLeftIntegral
        ((ModuleCat.monModuleEquivalenceAlgebra (R := R)).inverse.obj (AlgCat.of R H)).mon.mul
        ((CoalgCat.comonEquivalence R).functor.obj (CoalgCat.of R H)).comon.counit
        (ModuleCat.ofHom (LinearMap.toSpanSingleton R H l) : 𝟙_ (ModuleCat.{u} R) ⟶ _) ↔
      l ∈ (Bialgebra.counitAlgHom R H).leftIntegrals := by
  rw [mul_monModuleEquivalenceAlgebra_inverse, counit_comonEquivalence_functor]
  refine (isLeftIntegral_unit_iff_mem_leftIntegrals _).trans ?_
  show (1 : R) • l ∈ _ ↔ _
  rw [one_smul]

end CategoryTheory

#print axioms CategoryTheory.isLeftIntegral_unit_iff_mem_leftIntegrals
#print axioms CategoryTheory.isLeftIntegral_toSpanSingleton_iff
