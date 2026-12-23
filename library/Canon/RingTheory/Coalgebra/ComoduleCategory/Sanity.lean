import Canon.Hopf.FRT.Bialgebra
import Canon.RingTheory.Coalgebra.ComoduleCategory
import Canon.RingTheory.Coalgebra.ComoduleCategory.Monoidal
import Mathlib.Algebra.Field.Rat
import Mathlib.Algebra.Group.TypeTags.Finite
import Mathlib.Algebra.GroupWithZero.Units.Fintype
import Mathlib.Algebra.MonoidAlgebra.Module
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.LinearAlgebra.TensorProduct.Basis
import Mathlib.LinearAlgebra.TensorProduct.RightExactness
import Mathlib.RingTheory.Bialgebra.MonoidAlgebra
import Mathlib.RingTheory.Finiteness.Cardinality
import Mathlib.RingTheory.Finiteness.Finsupp
import Mathlib.RingTheory.Flat.Basic
import Mathlib.Tactic.Linarith

noncomputable section

open CategoryTheory TensorProduct MonoidAlgebra

universe v u w

namespace ComodCatModel

/-- `ℚ[ℤˣ]`, the group algebra of the group `{±1}` of order two. -/
abbrev Cz := MonoidAlgebra ℚ ℤˣ

/-- `ℚ[ℤ]`, the Laurent polynomials (infinite-dimensional over `ℚ`). -/
abbrev Lz := MonoidAlgebra ℚ (Multiplicative ℤ)

/-- The group-like `[1]` of `ℚ[ℤˣ]`. -/
def gOne : GroupLike ℚ Cz := ⟨single 1 1, isGroupLikeElem_single_one 1⟩

/-- The group-like `[-1]` of `ℚ[ℤˣ]`. -/
def gNeg : GroupLike ℚ Cz := ⟨single (-1) 1, isGroupLikeElem_single_one (-1)⟩

/-- The sign character `[±1] ↦ ±1` of `ℚ[ℤˣ]`. -/
def sgn : Cz →ₐ[ℚ] ℚ :=
  MonoidAlgebra.lift ℚ ℚ ℤˣ ((Int.castRingHom ℚ).toMonoidHom.comp (Units.coeHom ℤ))

/-- The trivial character `[g] ↦ 1` of `ℚ[ℤˣ]` (the counit). -/
def triv : Cz →ₐ[ℚ] ℚ := MonoidAlgebra.lift ℚ ℚ ℤˣ 1

/-- The identity of `A`, from the restriction of scalars of the regular `A`-module to `ℚ`. -/
def restrictRegularEquiv (A : Type) [Ring A] [Algebra ℚ A] :
    (ModuleCat.restrictScalars (algebraMap ℚ A)).obj (ModuleCat.of A A) ≃ₗ[ℚ] A where
  toFun x := x
  invFun x := x
  map_add' _ _ := rfl
  map_smul' c x := (Algebra.smul_def c (show A from x)).symm
  left_inv _ := rfl
  right_inv _ := rfl

/-- The one-dimensional `ℚ[ℤˣ]`-module `ℚ` on which `a` acts by the scalar `χ a`. -/
def charMod (χ : Cz →ₐ[ℚ] ℚ) : ModuleCat.{0} Cz :=
  (ModuleCat.restrictScalars χ.toRingHom).obj (ModuleCat.of ℚ ℚ)

/-- The identity of `ℚ`, from the restriction of scalars of `charMod χ` back to `ℚ`. -/
def charModEquiv (χ : Cz →ₐ[ℚ] ℚ) :
    (ModuleCat.restrictScalars (algebraMap ℚ Cz)).obj (charMod χ) ≃ₗ[ℚ] ℚ where
  toFun x := x
  invFun x := x
  map_add' _ _ := rfl
  map_smul' c x := by
    change χ (algebraMap ℚ Cz c) * (show ℚ from x) = c * (show ℚ from x)
    rw [AlgHom.commutes]
    rfl
  left_inv _ := rfl
  right_inv _ := rfl

/-- `ℚ` with the trivial coaction `x ↦ g ⊗ x` along a group-like `g` of `ℚ[ℤˣ]`. -/
def trivObj (g : GroupLike ℚ Cz) : ComodCat.{0, 0, 0} ℚ Cz :=
  ⟨ModuleCat.of ℚ ℚ, LeftComodule.trivial ℚ g⟩

/-- The regular left comodule `ℚ[ℤˣ]`, coaction `Δ` (rank two): the coalgebra as a left
comodule over itself.
See more: egno-tensor-categories, Definition 1.9.2 (p. 12), the definition of a comodule over a
coalgebra. -/
def selfObj : ComodCat.{0, 0, 0} ℚ Cz :=
  ⟨ModuleCat.of ℚ Cz, LeftComodule.self ℚ Cz⟩

/-- The trivial comodule along `[1]` on the infinite-dimensional space `ℚ[ℤ]`. -/
def laurentObj : ComodCat.{0, 0, 0} ℚ Cz :=
  ⟨ModuleCat.of ℚ Lz, LeftComodule.trivial Lz gOne⟩

/-- Left multiplication by `[-1]`, the linear automorphism of `ℚ[ℤˣ]` swapping `[1]` and `[-1]`. -/
def swapMap : Cz →ₗ[ℚ] Cz := LinearMap.mulLeft ℚ (single (-1) 1)

/-- `trivObj g` as an object of `C-comod`. -/
def trivFin (g : GroupLike ℚ Cz) : FinComodCat.{0, 0, 0} ℚ Cz :=
  ⟨trivObj g, show Module.Finite ℚ ℚ from inferInstance⟩

/-- The character module `charMod χ` as an object of `H-mod`. -/
def charFin (χ : Cz →ₐ[ℚ] ℚ) : FinModCat.{0, 0, 0} ℚ Cz :=
  ⟨charMod χ, Module.Finite.equiv (charModEquiv χ).symm⟩

end ComodCatModel

section Tests

open ComodCatModel

/-- The comodule-map condition of `LeftComodule.hom`, unfolded: `π_Q ∘ f = (id ⊗ f) ∘ π_P`. -/
theorem LeftComodule.mem_hom_iff_comp {R C M N : Type*} [CommSemiring R] [AddCommMonoid C]
    [Module R C] [Coalgebra R C] [AddCommMonoid M] [Module R M] [AddCommMonoid N] [Module R N]
    (P : LeftComodule R C M) (Q : LeftComodule R C N) (f : M →ₗ[R] N) :
    f ∈ P.hom Q ↔ Q.coact ∘ₗ f = f.lTensor C ∘ₗ P.coact :=
  Iff.rfl

/-- `sgn (r [g]) = r g`. -/
theorem ComodCatModel.sgn_single (g : ℤˣ) (r : ℚ) : sgn (single g r) = r * ((g : ℤ) : ℚ) := by
  simp [sgn, lift_single]

/-- `triv (r [g]) = r`. -/
theorem ComodCatModel.triv_single (g : ℤˣ) (r : ℚ) : triv (single g r) = r := by
  simp [triv, lift_single]

/-- `ℚ[ℤ]` is not finite-dimensional over `ℚ`: its basis `ℤ` is infinite. -/
theorem ComodCatModel.not_finite_laurent : ¬ Module.Finite ℚ Lz := by
  intro h
  have := Module.Finite.finite_basis (MonoidAlgebra.basis (Multiplicative ℤ) ℚ)
  exact _root_.not_finite (Multiplicative ℤ)

/-- A linear map `g : ℚ → ℚ` intertwining the trivial coactions along `[1]` and `[-1]` is zero. -/
theorem ComodCatModel.trivial_coact_intertwiner_eq_zero (g : ℚ →ₗ[ℚ] ℚ)
    (h : (LeftComodule.trivial ℚ gNeg).coact ∘ₗ g =
      g.lTensor Cz ∘ₗ (LeftComodule.trivial ℚ gOne).coact) : g = 0 := by
  apply LinearMap.ext_ring
  have h1 := congrArg (fun y => TensorProduct.lid ℚ ℚ (sgn.toLinearMap.rTensor ℚ y))
    (LinearMap.congr_fun h 1)
  simp [LeftComodule.trivial, gOne, gNeg, sgn_single] at h1
  simp only [LinearMap.zero_apply]
  linarith

/-- Left multiplication by `[-1]` does not intertwine `Δ` with `id ⊗ (-)` on `ℚ[ℤˣ]`. -/
theorem ComodCatModel.swapMap_not_intertwines
    (h : (LeftComodule.self ℚ Cz).coact ∘ₗ swapMap =
      swapMap.lTensor Cz ∘ₗ (LeftComodule.self ℚ Cz).coact) : False := by
  have h1 := congrArg
    (fun y => LinearMap.mul' ℚ ℚ (TensorProduct.map sgn.toLinearMap sgn.toLinearMap y))
    (LinearMap.congr_fun h (single 1 1))
  simp [LeftComodule.self, swapMap, sgn_single] at h1
  all_goals norm_num at h1

/-- A comodule map from `ℚ` with coaction along `[1]` to `ℚ` with coaction along `[-1]`
is zero (`[-1] ⊗ f x = [1] ⊗ f x` forces `f x = 0`).
Catalogue: qt-not-categories-of-all-modules-and-comodules-over-a-hopf-algebra. -/
theorem ComodCat.hom_trivial_eq_zero (f : trivObj gOne ⟶ trivObj gNeg) : f.1 = 0 :=
  trivial_coact_intertwiner_eq_zero f.1 f.2

/-- Non-instance: the swap `[1] ↔ [-1]` (left multiplication by `[-1]`) is not a comodule
endomorphism of the regular comodule `ℚ[ℤˣ]`: `Δ [-1] = [-1] ⊗ [-1]` but `(1 ⊗ swap) Δ [1] =
[1] ⊗ [-1]`.
Catalogue: qt-not-categories-of-all-modules-and-comodules-over-a-hopf-algebra. -/
theorem ComodCat.not_swap_mem_hom_self (f : selfObj ⟶ selfObj) : f.1 ≠ swapMap := by
  intro hf
  have h := f.2
  rw [hf] at h
  exact swapMap_not_intertwines h

/-- Test (decided both ways): the regular comodule `ℚ[ℤˣ]` is finite over `ℚ`; the trivial
comodule on `ℚ[ℤ]` is not.
Catalogue: qt-not-categories-of-all-modules-and-comodules-over-a-hopf-algebra. -/
theorem ComodCat.isFinite_self_and_not_laurent :
    ComodCat.isFinite ℚ Cz selfObj ∧ ¬ ComodCat.isFinite ℚ Cz laurentObj :=
  ⟨show Module.Finite ℚ Cz from inferInstance, not_finite_laurent⟩

/-- Agreement: on the trivial comodule on `ℚ[ℤ]`, `isFinite` is `Module.Finite` of the underlying
module (not of the coalgebra).
Catalogue: qt-not-categories-of-all-modules-and-comodules-over-a-hopf-algebra. -/
theorem ComodCat.isFinite_trivial_iff :
    ComodCat.isFinite ℚ Cz laurentObj ↔ Module.Finite ℚ Lz :=
  Iff.rfl

/-- In `C-comod`, `Hom(ℚ_[1], ℚ_[-1])` is a subsingleton while `End(ℚ_[1])` has a nonzero
element (the identity).
Catalogue: qt-not-categories-of-all-modules-and-comodules-over-a-hopf-algebra. -/
theorem FinComodCat.hom_trivial :
    Subsingleton (trivFin gOne ⟶ trivFin gNeg) ∧
      ¬ ∀ f : trivFin gOne ⟶ trivFin gOne, f.hom.1 = 0 := by
  refine ⟨⟨fun f g => ObjectProperty.hom_ext _ (Subtype.ext ?_)⟩, fun h => ?_⟩
  · exact (ComodCat.hom_trivial_eq_zero f.hom).trans (ComodCat.hom_trivial_eq_zero g.hom).symm
  · have h1 := LinearMap.congr_fun (h (𝟙 _)) (1 : ℚ)
    have h2 : (1 : ℚ) = 0 := h1
    exact one_ne_zero h2

/-- Non-instance: the infinite-dimensional trivial comodule on `ℚ[ℤ]` is not an object of
`C-comod`.
Catalogue: qt-not-categories-of-all-modules-and-comodules-over-a-hopf-algebra. -/
theorem FinComodCat.obj_ne_laurent (X : FinComodCat.{0, 0, 0} ℚ Cz) :
    X.obj ≠ laurentObj := by
  intro h
  have hX := X.property
  rw [h] at hX
  exact not_finite_laurent hX

/-- Agreement: for the regular module of `H = ℚ[ℤ]`, `isFiniteOver ℚ` is `Module.Finite ℚ` of
`ℚ[ℤ]` (finiteness over `k`, not over `H`).
Catalogue: qt-not-categories-of-all-modules-and-comodules-over-a-hopf-algebra. -/
theorem ModuleCat.isFiniteOver_regular_iff :
    ModuleCat.isFiniteOver ℚ Lz (ModuleCat.of Lz Lz) ↔ Module.Finite ℚ Lz := by
  constructor
  · intro h
    have : Module.Finite ℚ
        ((ModuleCat.restrictScalars (algebraMap ℚ Lz)).obj (ModuleCat.of Lz Lz)) := h
    exact Module.Finite.equiv (restrictRegularEquiv Lz)
  · intro h
    exact Module.Finite.equiv (restrictRegularEquiv Lz).symm

/-- Test (decided both ways): the sign representation of `ℚ[ℤˣ]` is finite over `ℚ`; the
regular module of `ℚ[ℤ]`, though cyclic over `ℚ[ℤ]`, is not.
Catalogue: qt-not-categories-of-all-modules-and-comodules-over-a-hopf-algebra. -/
theorem ModuleCat.isFiniteOver_char_and_not_regular :
    ModuleCat.isFiniteOver ℚ Cz (charMod sgn) ∧
      ¬ ModuleCat.isFiniteOver ℚ Lz (ModuleCat.of Lz Lz) :=
  ⟨Module.Finite.equiv (charModEquiv sgn).symm,
    fun h => not_finite_laurent (ModuleCat.isFiniteOver_regular_iff.1 h)⟩

/-- Every `H`-linear map from the trivial to the sign representation of `ℚ[ℤˣ]` vanishes:
`f x = f ([-1] • x) = [-1] • f x = - f x`.
Catalogue: qt-not-categories-of-all-modules-and-comodules-over-a-hopf-algebra. -/
theorem FinModCat.hom_triv_sgn_apply (f : charFin triv ⟶ charFin sgn)
    (x : (charFin triv).obj) : f.hom.hom x = 0 := by
  have h := map_smul f.hom.hom (single (-1) 1 : Cz) x
  have e1 : ∀ y : (charFin triv).obj, (single (-1) 1 : Cz) • y = y := by
    intro y
    change triv (single (-1) 1) * (show ℚ from y) = (show ℚ from y)
    generalize (show ℚ from y) = q
    rw [triv_single, one_mul]
  have e2 : ∀ y : (charFin sgn).obj, (single (-1) 1 : Cz) • y = -y := by
    intro y
    change sgn (single (-1) 1) * (show ℚ from y) = -(show ℚ from y)
    generalize (show ℚ from y) = q
    rw [sgn_single]
    simp
  rw [e1, e2] at h
  have h2 : (show ℚ from f.hom.hom x) = -(show ℚ from f.hom.hom x) := h
  change (show ℚ from f.hom.hom x) = 0
  generalize (show ℚ from f.hom.hom x) = q at h2 ⊢
  linarith

/-- In `H-mod` for `H = ℚ[ℤˣ]`, `Hom(triv, sgn)` is a subsingleton while `End(triv)` has
a nonzero element (the identity).
Catalogue: qt-not-categories-of-all-modules-and-comodules-over-a-hopf-algebra. -/
theorem FinModCat.hom_triv_sgn :
    Subsingleton (charFin triv ⟶ charFin sgn) ∧
      ¬ ∀ f : charFin triv ⟶ charFin triv, f.hom.hom = 0 := by
  refine ⟨⟨fun f g => ?_⟩, fun h => ?_⟩
  · ext x
    exact (FinModCat.hom_triv_sgn_apply f x).trans (FinModCat.hom_triv_sgn_apply g x).symm
  · have h1 := LinearMap.congr_fun (h (𝟙 _)) (show charMod triv from (1 : ℚ))
    have h2 : (1 : ℚ) = 0 := h1
    exact one_ne_zero h2

/-- Non-instance: the regular module of `H = ℚ[ℤ]` is not an object of `H-mod`.
Catalogue: qt-not-categories-of-all-modules-and-comodules-over-a-hopf-algebra. -/
theorem FinModCat.obj_ne_regular_laurent (X : FinModCat.{0, 0, 0} ℚ Lz) :
    X.obj ≠ ModuleCat.of Lz Lz := by
  intro h
  have hX := X.property
  rw [h] at hX
  exact not_finite_laurent (ModuleCat.isFiniteOver_regular_iff.1 hX)

/-- Degenerate (`H = k`, the source's `k-vect`): over the algebra `k` itself, `isFiniteOver k k`
is `Module.Finite k`, so `FinModCat k k` is the finite `k`-modules.
Catalogue: qt-not-categories-of-all-modules-and-comodules-over-a-hopf-algebra. -/
theorem ModuleCat.isFiniteOver_self_iff (k : Type u) [CommRing k] (M : ModuleCat.{v} k) :
    ModuleCat.isFiniteOver k k M ↔ Module.Finite k M :=
  Iff.rfl

/-- Degenerate (`H = k`, the source's `k-Vect`): over the coalgebra `k` every comodule has the
coaction `x ↦ 1 ⊗ x` (forced by counitality), so `ComodCat k k` is `k`-modules.
Catalogue: qt-not-categories-of-all-modules-and-comodules-over-a-hopf-algebra. -/
theorem ComodCat.coact_eq_one_tmul (k : Type u) [CommRing k] (X : ComodCat.{v} k k) (x : X) :
    X.comodule.coact x = (1 : k) ⊗ₜ[k] x := by
  have h := LinearMap.congr_fun X.comodule.counit_coact x
  have hc : (CoalgebraStruct.counit : k →ₗ[k] k) = LinearMap.id := rfl
  rw [hc, LinearMap.rTensor_id] at h
  simp only [LinearMap.comp_apply, LinearMap.id_apply, LinearEquiv.coe_coe] at h
  apply (TensorProduct.lid k X.carrier).injective
  rw [h, TensorProduct.lid_tmul, one_smul]

/-- Degenerate (zero coalgebra): over a coalgebra `C` with `Subsingleton C` every comodule is the
zero module (counitality factors `id` through `C ⊗ M = 0`).
Catalogue: qt-not-categories-of-all-modules-and-comodules-over-a-hopf-algebra. -/
theorem ComodCat.subsingleton_of_subsingleton (R : Type u) (C : Type w) [CommRing R]
    [AddCommMonoid C] [Module R C] [Coalgebra R C] [Subsingleton C] (X : ComodCat.{v} R C) :
    Subsingleton X := by
  have hε : (CoalgebraStruct.counit : C →ₗ[R] R) = 0 :=
    LinearMap.ext fun c => by rw [Subsingleton.elim c 0, map_zero, LinearMap.zero_apply]
  have key : ∀ z : X, z = 0 := fun z => by
    have h := LinearMap.congr_fun X.comodule.counit_coact z
    rw [hε, LinearMap.rTensor_zero] at h
    simp only [LinearMap.comp_apply, LinearMap.zero_apply, map_zero, LinearMap.id_apply] at h
    exact h.symm
  exact ⟨fun x y => by rw [key x, key y]⟩

/-- Property: morphisms of comodules intertwine the coactions, and composition is composition of
maps. -/
theorem ComodCat.coact_comp_hom (R : Type u) (C : Type w) [CommRing R] [AddCommMonoid C]
    [Module R C] [Coalgebra R C] {X Y : ComodCat.{v} R C} (f : X ⟶ Y) :
    Y.comodule.coact ∘ₗ f.1 = f.1.lTensor C ∘ₗ X.comodule.coact :=
  f.2

/-- Non-example: between comodules along two different group-likes of `ℚ[ℤˣ]` there is only one
morphism, the zero map. -/
theorem ComodCat.subsingleton_hom_trivial {g h : GroupLike ℚ (MonoidAlgebra ℚ ℤˣ)} (hgh : g ≠ h)
    (X Y : ComodCat.{0, 0, 0} ℚ (MonoidAlgebra ℚ ℤˣ))
    (hX : ∀ x, X.comodule.coact x = (g : MonoidAlgebra ℚ ℤˣ) ⊗ₜ[ℚ] x)
    (hY : ∀ y, Y.comodule.coact y = (h : MonoidAlgebra ℚ ℤˣ) ⊗ₜ[ℚ] y) :
    Subsingleton (X ⟶ Y) := by
  have hne : (h : MonoidAlgebra ℚ ℤˣ) - g ≠ 0 := sub_ne_zero.2 fun e => hgh (GroupLike.ext e.symm)
  obtain ⟨φ, hφ⟩ := LinearMap.exists_leftInverse_of_injective
    (LinearMap.toSpanSingleton ℚ _ ((h : MonoidAlgebra ℚ ℤˣ) - g))
    (LinearMap.ker_eq_bot.2 (smul_left_injective ℚ hne))
  have h1 : φ h - φ g = 1 := by
    rw [← map_sub]
    simpa using LinearMap.congr_fun hφ 1
  have key : ∀ w : X ⟶ Y, w.1 = 0 := fun w => LinearMap.ext fun x => by
    have e := congrArg (fun z => TensorProduct.lid ℚ Y.carrier (φ.rTensor Y.carrier z))
      (LinearMap.congr_fun w.2 x)
    change TensorProduct.lid ℚ Y.carrier (φ.rTensor Y.carrier (Y.comodule.coact (w.1 x))) =
      TensorProduct.lid ℚ Y.carrier (φ.rTensor Y.carrier
        (w.1.lTensor (MonoidAlgebra ℚ ℤˣ) (X.comodule.coact x))) at e
    simp only [hY, hX, LinearMap.rTensor_tmul, LinearMap.lTensor_tmul, TensorProduct.lid_tmul] at e
    rw [← sub_eq_zero, ← sub_smul, h1, one_smul] at e
    simpa using e
  exact ⟨fun u v => Subtype.ext ((key u).trans (key v).symm)⟩

/-- The zero map is a morphism: there is one between lines along any two group-likes. -/
theorem ComodCat.nonempty_hom_trivial (g h : GroupLike ℚ (MonoidAlgebra ℚ ℤˣ))
    (X Y : ComodCat.{0, 0, 0} ℚ (MonoidAlgebra ℚ ℤˣ))
    (_hX : ∀ x, X.comodule.coact x = (g : MonoidAlgebra ℚ ℤˣ) ⊗ₜ[ℚ] x)
    (_hY : ∀ y, Y.comodule.coact y = (h : MonoidAlgebra ℚ ℤˣ) ⊗ₜ[ℚ] y) :
    Nonempty (X ⟶ Y) :=
  ⟨⟨0, zero_mem (X.comodule.hom Y.comodule)⟩⟩

/-- Example: there are comodules of infinite dimension, such as the trivial one on the Laurent
polynomials. -/
theorem ComodCat.exists_not_finite :
    ∃ X : ComodCat.{0, 0, 0} ℚ (MonoidAlgebra ℚ ℤˣ), ¬ Module.Finite ℚ X.carrier :=
  ⟨⟨ModuleCat.of ℚ Lz, LeftComodule.trivial Lz gOne⟩, not_finite_laurent⟩

end Tests

namespace ComodCatModel

section Vector

variable {k : Type} [CommRing k] {ι : Type} [Fintype ι] [DecidableEq ι]
  (R : Matrix (ι × ι) (ι × ι) k)

/-- The vector comodule over `A(R)`: `k^ι` with `e_i ↦ ∑ j, t i j ⊗ e_j`. -/
def vectorObj : ComodCat.{0, 0, 0} k (FRTBialgebra R) :=
  ⟨ModuleCat.of k (ι → k),
    { coact := (Pi.basisFun k ι).constr k
        fun i => ∑ j, FRTBialgebra.gen R i j ⊗ₜ[k] Pi.basisFun k ι j
      coassoc := (Pi.basisFun k ι).ext fun i => by
        simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, Module.Basis.constr_basis, map_sum,
          LinearMap.rTensor_tmul, LinearMap.lTensor_tmul, FRTBialgebra.comul_gen, sum_tmul,
          tmul_sum, TensorProduct.assoc_tmul]
        rw [Finset.sum_comm]
      counit_coact := (Pi.basisFun k ι).ext fun i => by
        simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, Module.Basis.constr_basis, map_sum,
          LinearMap.rTensor_tmul, FRTBialgebra.counit_gen, TensorProduct.lid_tmul, ite_smul,
          one_smul, zero_smul, Finset.sum_ite_eq, Finset.mem_univ, if_true, LinearMap.id_apply] }⟩

/-- The coordinate vectors, as a basis of the vector comodule. -/
def vectorBasis : Module.Basis ι k (vectorObj R).carrier := Pi.basisFun k ι

theorem coact_vectorObj (i : ι) :
    (vectorObj R).comodule.coact (vectorBasis R i) =
      ∑ j, FRTBialgebra.gen R i j ⊗ₜ[k] vectorBasis R j :=
  (Pi.basisFun k ι).constr_basis k (fun i => ∑ j, FRTBialgebra.gen R i j ⊗ₜ[k] Pi.basisFun k ι j) i

end Vector

section Action

variable {R : Type u} {C : Type w} [CommRing R] [AddCommMonoid C] [Module R C] [Coalgebra R C]

/-- The action of the dual algebra on a left comodule: `ξ` sends `x` to `∑ ξ x₋₁ • x₀`. -/
def act (X : ComodCat.{v} R C) (ξ : C →ₗ[R] R) : X.carrier →ₗ[R] X.carrier :=
  (TensorProduct.lid R X.carrier).toLinearMap ∘ₗ ξ.rTensor X.carrier ∘ₗ X.comodule.coact

end Action

end ComodCatModel

section Tests

open ComodCatModel

/-- Example: over `A(R)`, whose coproduct is not cocommutative in general, the vectors form a
comodule with coaction `e_i ↦ ∑ j, t i j ⊗ e_j`. -/
theorem ComodCat.exists_vector {k : Type} [CommRing k] {ι : Type} [Fintype ι] [DecidableEq ι]
    (R : Matrix (ι × ι) (ι × ι) k) :
    ∃ (X : ComodCat.{0, 0, 0} k (FRTBialgebra R)) (b : Module.Basis ι k X.carrier),
      ∀ i, X.comodule.coact (b i) = ∑ j, FRTBialgebra.gen R i j ⊗ₜ[k] b j :=
  ⟨vectorObj R, vectorBasis R, coact_vectorObj R⟩

/-- Non-example: with the indices of the generators transposed the vectors are no left comodule.
Both sides of coassociativity, paired with the characters `t ↦ E₀₁` and `t ↦ E₁₀` of the free
algebra, would give `E₀₁ E₁₀ = E₁₀ E₀₁` on the first vector. -/
theorem ComodCat.not_exists_transposed :
    ¬ ∃ (X : ComodCat.{0, 0, 0} ℚ (FRTBialgebra (0 : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℚ)))
      (v : Fin 2 → X.carrier), v 0 ≠ 0 ∧
        ∀ i, X.comodule.coact (v i) = ∑ j, FRTBialgebra.gen 0 j i ⊗ₜ[ℚ] v j := by
  rintro ⟨X, v, hv, h⟩
  have hR : ∀ Y : Matrix (Fin 2) (Fin 2) ℚ,
      Bialgebra.FRT.IsRTT (0 : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℚ) Y :=
    fun Y i j m l => by simp
  let χ : Matrix (Fin 2) (Fin 2) ℚ →
      (FRTBialgebra (0 : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℚ) →ₗ[ℚ] ℚ) :=
    fun Y => (FRTBialgebra.lift Y (hR Y)).toLinearMap
  have hχ : ∀ Y i j, χ Y (FRTBialgebra.gen 0 i j) = Y i j :=
    fun Y i j => FRTBialgebra.lift_gen Y (hR Y) i j
  have h1 := congrArg
    (fun z => TensorProduct.lid ℚ X.carrier (TensorProduct.map (χ !![0, 1; 0, 0])
      ((TensorProduct.lid ℚ X.carrier).toLinearMap ∘ₗ (χ !![0, 0; 1, 0]).rTensor X.carrier) z))
    (LinearMap.congr_fun X.comodule.coassoc (v 0))
  simp [h, FRTBialgebra.comul_gen, Fin.sum_univ_two, hχ, tmul_add, add_tmul] at h1
  exact hv h1

/-- Property: a coaction is injective, as the counit recovers the vector. -/
theorem ComodCat.coact_injective {R : Type u} {C : Type w} [CommRing R] [AddCommMonoid C]
    [Module R C] [Coalgebra R C] (X : ComodCat.{v} R C) :
    Function.Injective X.comodule.coact := fun x y e => by
  have hx := LinearMap.congr_fun X.comodule.counit_coact x
  have hy := LinearMap.congr_fun X.comodule.counit_coact y
  simp only [LinearMap.comp_apply, LinearMap.id_apply] at hx hy
  rw [← hx, e, hy]

/-- Property: the counit acts on a comodule as the identity. -/
theorem ComodCat.act_counit {R : Type u} {C : Type w} [CommRing R] [AddCommMonoid C] [Module R C]
    [Coalgebra R C] (X : ComodCat.{v} R C) : act X CoalgebraStruct.counit = LinearMap.id :=
  X.comodule.counit_coact

/-- Property: a left comodule is a right module over the convolution algebra `C*`: acting by `ξ`
and then by `η` is acting by `ξ * η`, which is `c ↦ ∑ ξ c₍₁₎ η c₍₂₎`. -/
theorem ComodCat.act_act {R : Type u} {C : Type w} [CommRing R] [AddCommMonoid C] [Module R C]
    [Coalgebra R C] (X : ComodCat.{v} R C) (ξ η : C →ₗ[R] R) :
    act X η ∘ₗ act X ξ =
      act X (LinearMap.mul' R R ∘ₗ TensorProduct.map ξ η ∘ₗ CoalgebraStruct.comul) := by
  let G : C ⊗[R] (C ⊗[R] X.carrier) →ₗ[R] X.carrier :=
    (TensorProduct.lid R X.carrier).toLinearMap ∘ₗ TensorProduct.map ξ
      ((TensorProduct.lid R X.carrier).toLinearMap ∘ₗ η.rTensor X.carrier)
  have hl : ∀ z : C ⊗[R] X.carrier, act X η (TensorProduct.lid R X.carrier
      (ξ.rTensor X.carrier z)) = G (X.comodule.coact.lTensor C z) := by
    intro z
    induction z using TensorProduct.induction_on with
    | zero => simp
    | add a b ha hb => simp only [map_add, ha, hb]
    | tmul c x =>
      simp only [LinearMap.rTensor_tmul, LinearMap.lTensor_tmul, TensorProduct.lid_tmul, map_smul]
      simp [G, act]
  have hr : ∀ z : C ⊗[R] X.carrier,
      G (TensorProduct.assoc R C C X.carrier ((CoalgebraStruct.comul (R := R)).rTensor X.carrier z)) =
        TensorProduct.lid R X.carrier ((LinearMap.mul' R R ∘ₗ TensorProduct.map ξ η ∘ₗ
          CoalgebraStruct.comul).rTensor X.carrier z) := by
    intro z
    induction z using TensorProduct.induction_on with
    | zero => simp
    | add a b ha hb => simp only [map_add, ha, hb]
    | tmul c x =>
      simp only [LinearMap.rTensor_tmul, LinearMap.comp_apply, TensorProduct.lid_tmul]
      induction CoalgebraStruct.comul (R := R) c using TensorProduct.induction_on with
      | zero => simp
      | add a b ha hb => simp only [map_add, add_tmul, add_smul, ha, hb]
      | tmul a b => simp [G, mul_smul, smul_comm (ξ a) (η b)]
  ext x
  have hc := LinearMap.congr_fun X.comodule.coassoc x
  simp only [LinearMap.comp_apply, LinearEquiv.coe_coe] at hc
  exact (hl _).trans ((congrArg G hc.symm).trans (hr _))

/-- Agreement: over a field the morphisms of comodules are the linear maps that commute with the
action of every linear form on the coalgebra. -/
theorem ComodCat.mem_hom_iff_act {k : Type u} {C : Type w} [Field k] [AddCommGroup C] [Module k C]
    [Coalgebra k C] (X Y : ComodCat.{v} k C) (f : X.carrier →ₗ[k] Y.carrier) :
    (∃ g : X ⟶ Y, g.1 = f) ↔ ∀ ξ x, f (act X ξ x) = act Y ξ (f x) := by
  classical
  have key : ∀ (ξ : C →ₗ[k] k) (z : C ⊗[k] X.carrier),
      f (TensorProduct.lid k X.carrier (ξ.rTensor X.carrier z)) =
        TensorProduct.lid k Y.carrier (ξ.rTensor Y.carrier (f.lTensor C z)) := by
    intro ξ z
    induction z using TensorProduct.induction_on with
    | zero => simp
    | add a b ha hb => simp only [map_add, ha, hb]
    | tmul c x => simp
  constructor
  · rintro ⟨⟨f, hf⟩, rfl⟩ ξ x
    refine (key ξ _).trans (congrArg (fun z => TensorProduct.lid k Y.carrier
      (ξ.rTensor Y.carrier z)) ?_)
    exact (LinearMap.congr_fun hf x).symm
  · intro hf
    refine ⟨⟨f, LinearMap.ext fun x => ?_⟩, rfl⟩
    let b := Module.Basis.ofVectorSpace k C
    apply (TensorProduct.equivFinsuppOfBasisLeft b).injective
    ext i
    rw [TensorProduct.equivFinsuppOfBasisLeft_apply, TensorProduct.equivFinsuppOfBasisLeft_apply]
    exact ((key (b.coord i) _).symm.trans (hf (b.coord i) x)).symm

/-- Property (local finiteness): over a field every vector of a comodule lies in the image of an
injective morphism from a finite-dimensional comodule. -/
theorem ComodCat.exists_finite_hom_mem {k : Type u} {C : Type w} [Field k] [AddCommGroup C]
    [Module k C] [Coalgebra k C] (X : ComodCat.{v} k C) (x : X.carrier) :
    ∃ (Y : ComodCat.{v} k C) (f : Y ⟶ X), Module.Finite k Y.carrier ∧
      Function.Injective f.1 ∧ x ∈ LinearMap.range f.1 := by
  classical
  let b := Module.Basis.ofVectorSpace k C
  let orb : (C →ₗ[k] k) →ₗ[k] X.carrier :=
    { toFun := fun ξ => act X ξ x
      map_add' := fun ξ η => by simp [act, LinearMap.rTensor_add]
      map_smul' := fun r ξ => by simp [act, LinearMap.rTensor_smul] }
  let W := LinearMap.range orb
  let c := TensorProduct.equivFinsuppOfBasisLeft b (X.comodule.coact x)
  have hfin : Module.Finite k W := by
    have hc : X.comodule.coact x = c.sum fun i y => b i ⊗ₜ[k] y := by
      rw [← TensorProduct.equivFinsuppOfBasisLeft_symm_apply, LinearEquiv.symm_apply_apply]
    have hle : W ≤ Submodule.span k (c.support.image c : Set X.carrier) := by
      rintro y ⟨ξ, rfl⟩
      show act X ξ x ∈ _
      rw [act, LinearMap.comp_apply, LinearMap.comp_apply, hc, Finsupp.sum, map_sum, map_sum]
      refine Submodule.sum_mem _ fun i hi => ?_
      simp only [LinearMap.rTensor_tmul, LinearEquiv.coe_coe, TensorProduct.lid_tmul]
      exact Submodule.smul_mem _ _ (Submodule.subset_span (Finset.mem_image_of_mem c hi))
    have := Module.Finite.span_finset k (c.support.image c)
    exact Module.Finite.of_injective (Submodule.inclusion hle) (Submodule.inclusion_injective hle)
  have hx : x ∈ W := ⟨CoalgebraStruct.counit, LinearMap.congr_fun (ComodCat.act_counit X) x⟩
  have hinj : Function.Injective (W.subtype.lTensor C) :=
    Module.Flat.lTensor_preserves_injective_linearMap _ W.injective_subtype
  have hW : ∀ w : W, X.comodule.coact w ∈ LinearMap.range (W.subtype.lTensor C) := by
    rintro ⟨w, ξ, rfl⟩
    let d := TensorProduct.equivFinsuppOfBasisLeft b (X.comodule.coact (orb ξ))
    have hd : X.comodule.coact (orb ξ) = d.sum fun i y => b i ⊗ₜ[k] y := by
      rw [← TensorProduct.equivFinsuppOfBasisLeft_symm_apply, LinearEquiv.symm_apply_apply]
    rw [hd]
    refine Submodule.sum_mem _ fun i _ => ⟨b i ⊗ₜ[k] ⟨d i, ?_⟩, rfl⟩
    refine ⟨LinearMap.mul' k k ∘ₗ TensorProduct.map ξ (b.coord i) ∘ₗ CoalgebraStruct.comul, ?_⟩
    refine ((LinearMap.congr_fun (ComodCat.act_act X ξ (b.coord i)) x).symm.trans ?_)
    exact (TensorProduct.equivFinsuppOfBasisLeft_apply b _ i).symm
  let ρ : W →ₗ[k] C ⊗[k] W := (LinearEquiv.ofInjective _ hinj).symm.toLinearMap ∘ₗ
    (X.comodule.coact ∘ₗ W.subtype).codRestrict _ hW
  have hρ : ∀ w : W, W.subtype.lTensor C (ρ w) = X.comodule.coact w := fun w =>
    congrArg Subtype.val ((LinearEquiv.ofInjective _ hinj).apply_symm_apply _)
  let Q : LeftComodule k C W :=
    { coact := ρ
      coassoc := by
        ext w
        apply Module.Flat.lTensor_preserves_injective_linearMap (M := C) _ hinj
        have h1 : ∀ z : C ⊗[k] W, (W.subtype.lTensor C).lTensor C (TensorProduct.assoc k C C W
            ((CoalgebraStruct.comul (R := k)).rTensor W z)) = TensorProduct.assoc k C C X.carrier
              ((CoalgebraStruct.comul (R := k)).rTensor X.carrier (W.subtype.lTensor C z)) := by
          intro z
          induction z using TensorProduct.induction_on with
          | zero => simp
          | add a b ha hb => simp only [map_add, ha, hb]
          | tmul a y =>
            simp only [LinearMap.rTensor_tmul, LinearMap.lTensor_tmul]
            induction CoalgebraStruct.comul (R := k) a using TensorProduct.induction_on with
            | zero => simp
            | add a b ha hb => simp only [map_add, add_tmul, ha, hb]
            | tmul a b => simp
        have h2 : ∀ z : C ⊗[k] W, (W.subtype.lTensor C).lTensor C (ρ.lTensor C z) =
            X.comodule.coact.lTensor C (W.subtype.lTensor C z) := by
          intro z
          induction z using TensorProduct.induction_on with
          | zero => simp
          | add a b ha hb => simp only [map_add, ha, hb]
          | tmul a y => simp only [LinearMap.lTensor_tmul, hρ, Submodule.subtype_apply]
        simp only [LinearMap.comp_apply, LinearEquiv.coe_coe]
        rw [h1, h2, hρ]
        exact LinearMap.congr_fun X.comodule.coassoc _
      counit_coact := by
        ext w
        have h1 : ∀ z : C ⊗[k] W, (TensorProduct.lid k W
            ((CoalgebraStruct.counit (R := k)).rTensor W z) : X.carrier) = TensorProduct.lid k
              X.carrier ((CoalgebraStruct.counit (R := k)).rTensor X.carrier
                (W.subtype.lTensor C z)) := by
          intro z
          induction z using TensorProduct.induction_on with
          | zero => simp
          | add a b ha hb => simp only [map_add, Submodule.coe_add, ha, hb]
          | tmul a y => simp
        simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, LinearMap.id_apply]
        rw [h1, hρ]
        exact LinearMap.congr_fun X.comodule.counit_coact _ }
  exact ⟨⟨ModuleCat.of k W, Q⟩,
    ⟨W.subtype, LinearMap.ext fun w => (hρ w).symm⟩, hfin, W.injective_subtype, ⟨x, hx⟩, rfl⟩

/-- Example: the actions of the dual algebra need not commute: on the vector comodule over the
free matrix bialgebra of size two they are the matrix units. -/
theorem ComodCat.exists_act_noncomm :
    ∃ (X : ComodCat.{0, 0, 0} ℚ (FRTBialgebra (0 : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℚ)))
      (ξ η : FRTBialgebra (0 : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℚ) →ₗ[ℚ] ℚ),
      act X η ∘ₗ act X ξ ≠ act X ξ ∘ₗ act X η := by
  let hR : ∀ Y : Matrix (Fin 2) (Fin 2) ℚ,
      Bialgebra.FRT.IsRTT (0 : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℚ) Y :=
    fun Y i j m l => by simp
  refine ⟨vectorObj 0, (FRTBialgebra.lift !![0, 1; 0, 0] (hR _)).toLinearMap,
    (FRTBialgebra.lift !![0, 0; 1, 0] (hR _)).toLinearMap, fun e => ?_⟩
  have h1 := LinearMap.congr_fun e (vectorBasis 0 0)
  simp only [act, LinearMap.comp_apply, LinearEquiv.coe_coe, coact_vectorObj, Fin.sum_univ_two,
    map_add, LinearMap.rTensor_tmul, TensorProduct.lid_tmul, AlgHom.toLinearMap_apply,
    FRTBialgebra.lift_gen, map_smul] at h1
  simp at h1
  exact (vectorBasis (k := ℚ) (ι := Fin 2) 0).ne_zero 0 h1

end Tests

namespace ComodCatModel

section Structure

variable {k : Type u} {C : Type w} [Field k] [AddCommGroup C] [Module k C] [Coalgebra k C]

/-- Extensions of group-likes: there is a comodule with a basis `v₀, v₁`, `v₀ ↦ g ⊗ v₀` and
`v₁ ↦ h ⊗ v₁ + x ⊗ v₀` exactly when `x` is skew-primitive of type `(h, g)`. -/
theorem exists_extension_iff_isSkewPrimitiveElem (g h : GroupLike k C) (x : C) :
    (∃ (X : ComodCat.{u} k C) (b : Module.Basis (Fin 2) k X.carrier),
        X.comodule.coact (b 0) = (g : C) ⊗ₜ[k] b 0 ∧
          X.comodule.coact (b 1) = (h : C) ⊗ₜ[k] b 1 + x ⊗ₜ[k] b 0) ↔
      IsSkewPrimitiveElem k h g x := by
  have hg := g.isGroupLikeElem_val.comul_eq_tmul_self
  have hh := h.isGroupLikeElem_val.comul_eq_tmul_self
  constructor
  · rintro ⟨X, b, h0, h1⟩
    have e := congrArg (fun z => TensorProduct.rid k (C ⊗[k] C)
        ((b.coord 0).lTensor (C ⊗[k] C) ((TensorProduct.assoc k C C X.carrier).symm z)))
      (LinearMap.congr_fun X.comodule.coassoc (b 1))
    simpa [IsSkewPrimitiveElem, h0, h1, hg, hh, tmul_add] using e
  · intro hx
    change CoalgebraStruct.comul (R := k) x = _ at hx
    have hε : CoalgebraStruct.counit (R := k) x = 0 := by
      have e := congrArg (TensorProduct.lid k C) (Coalgebra.rTensor_counit_comul (R := k) x)
      simp only [hx, map_add, LinearMap.rTensor_tmul, TensorProduct.lid_tmul,
        h.isGroupLikeElem_val.counit_eq_one, one_smul, add_eq_left] at e
      have e' := congrArg (CoalgebraStruct.counit (R := k)) e
      simpa [g.isGroupLikeElem_val.counit_eq_one] using e'
    let b := Pi.basisFun k (Fin 2)
    let c := b.constr k ![(g : C) ⊗ₜ[k] b 0, (h : C) ⊗ₜ[k] b 1 + x ⊗ₜ[k] b 0]
    have c0 : c (b 0) = (g : C) ⊗ₜ[k] b 0 := by simp [c]
    have c1 : c (b 1) = (h : C) ⊗ₜ[k] b 1 + x ⊗ₜ[k] b 0 := by simp [c]
    refine ⟨⟨ModuleCat.of k (Fin 2 → k),
      { coact := c
        coassoc := b.ext fun i => ?_
        counit_coact := b.ext fun i => ?_ }⟩, b, c0, c1⟩
    · fin_cases i
      · simp [c0, hg]
      · simp [c0, c1, hh, hx, add_tmul, tmul_add, add_assoc]
    · fin_cases i
      · simp [c0, g.isGroupLikeElem_val.counit_eq_one]
      · simp [c1, hε, h.isGroupLikeElem_val.counit_eq_one]

/-- Such an extension splits exactly when its skew-primitive element is trivial. -/
theorem extension_split_iff (g h : GroupLike k C) (x : C) (X : ComodCat.{v} k C)
    (b : Module.Basis (Fin 2) k X.carrier) (h0 : X.comodule.coact (b 0) = (g : C) ⊗ₜ[k] b 0)
    (h1 : X.comodule.coact (b 1) = (h : C) ⊗ₜ[k] b 1 + x ⊗ₜ[k] b 0) :
    (∃ a : k, X.comodule.coact (b 1 + a • b 0) = (h : C) ⊗ₜ[k] (b 1 + a • b 0)) ↔
      IsTrivialSkewPrimitiveElem k h g x := by
  refine exists_congr fun a => ⟨fun e => ?_, fun e => ?_⟩
  · have e' := congrArg (fun z => TensorProduct.rid k C ((b.coord 0).lTensor C z)) e
    simp [h0, h1, tmul_add] at e'
    rw [smul_sub, sub_eq_iff_eq_add]
    exact e'.symm
  · subst e
    simp only [map_add, map_smul, h0, h1, tmul_add, tmul_smul, smul_tmul', sub_tmul, smul_sub]
    abel

/-- Kernels: over a field the kernel of a morphism is a comodule, with the universal property. -/
theorem exists_kernel {X Y : ComodCat.{v} k C} (f : X ⟶ Y) :
    ∃ (K : ComodCat.{v} k C) (ι : K ⟶ X), Function.Injective ι.1 ∧
      LinearMap.range ι.1 = LinearMap.ker f.1 ∧
      ∀ (Z : ComodCat.{v} k C) (p : Z ⟶ X), f.1 ∘ₗ p.1 = 0 → ∃! q : Z ⟶ K, q ≫ ι = p := by
  have hinj := Module.Flat.lTensor_preserves_injective_linearMap (M := C)
    (LinearMap.ker f.1).subtype (LinearMap.ker f.1).injective_subtype
  have hex := Module.Flat.lTensor_exact C (LinearMap.exact_subtype_ker_map f.1)
  have hmem : ∀ x : LinearMap.ker f.1, X.comodule.coact x ∈
      LinearMap.range ((LinearMap.ker f.1).subtype.lTensor C) := fun x =>
    (hex _).1 ((LinearMap.congr_fun f.2 (x : X.carrier)).symm.trans
      ((congrArg Y.comodule.coact x.2).trans (map_zero _)))
  let ρ : LinearMap.ker f.1 →ₗ[k] C ⊗[k] LinearMap.ker f.1 :=
    (LinearEquiv.ofInjective _ hinj).symm.toLinearMap ∘ₗ
      (X.comodule.coact ∘ₗ (LinearMap.ker f.1).subtype).codRestrict _ hmem
  have hρ : (LinearMap.ker f.1).subtype.lTensor C ∘ₗ ρ =
      X.comodule.coact ∘ₗ (LinearMap.ker f.1).subtype :=
    LinearMap.ext fun x => congrArg Subtype.val
      ((LinearEquiv.ofInjective _ hinj).apply_symm_apply _)
  obtain ⟨Q, hQ⟩ : ∃ Q : LeftComodule k C (LinearMap.ker f.1),
      (LinearMap.ker f.1).subtype ∈ Q.hom X.comodule :=
    ⟨{ coact := ρ
       coassoc := by
        apply LinearMap.ext fun x => ?_
        apply Module.Flat.lTensor_preserves_injective_linearMap (M := C) _ hinj
        have h1 := LinearMap.congr_fun X.comodule.coassoc (x : X.carrier)
        have h2 : ∀ z : C ⊗[k] LinearMap.ker f.1,
            ((LinearMap.ker f.1).subtype.lTensor C).lTensor C (TensorProduct.assoc k C C _
              ((CoalgebraStruct.comul (R := k)).rTensor _ z)) =
            TensorProduct.assoc k C C X.carrier ((CoalgebraStruct.comul (R := k)).rTensor _
              ((LinearMap.ker f.1).subtype.lTensor C z)) := fun z => by
          induction z using TensorProduct.induction_on with
          | zero => simp
          | add a b ha hb => simp only [map_add, ha, hb]
          | tmul a y =>
            simp only [LinearMap.rTensor_tmul, LinearMap.lTensor_tmul]
            induction CoalgebraStruct.comul (R := k) a using TensorProduct.induction_on with
            | zero => simp
            | add a b ha hb => simp only [map_add, add_tmul, ha, hb]
            | tmul a b => simp
        simp only [LinearMap.comp_apply, LinearEquiv.coe_coe] at h1 ⊢
        rw [h2, ← LinearMap.lTensor_comp_apply, hρ, LinearMap.lTensor_comp_apply,
          ← LinearMap.comp_apply (LinearMap.lTensor C _) ρ, hρ]
        exact h1
       counit_coact := LinearMap.ext fun x => Subtype.ext (by
        have h1 := LinearMap.congr_fun X.comodule.counit_coact (x : X.carrier)
        have h2 : ∀ z : C ⊗[k] LinearMap.ker f.1,
            ((TensorProduct.lid k (LinearMap.ker f.1)
              ((CoalgebraStruct.counit (R := k)).rTensor (LinearMap.ker f.1) z) :
                LinearMap.ker f.1) : X.carrier) =
            TensorProduct.lid k X.carrier ((CoalgebraStruct.counit (R := k)).rTensor _
              ((LinearMap.ker f.1).subtype.lTensor C z)) := fun z => by
          induction z using TensorProduct.induction_on with
          | zero => simp
          | add a b ha hb => simp only [map_add, Submodule.coe_add, ha, hb]
          | tmul a y => simp
        simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, LinearMap.id_apply] at h1 ⊢
        rw [h2, ← LinearMap.comp_apply (LinearMap.lTensor C _) ρ, hρ]
        exact h1) }, hρ.symm⟩
  refine ⟨⟨ModuleCat.of k (LinearMap.ker f.1), Q⟩, ⟨_, hQ⟩,
    Submodule.injective_subtype _, Submodule.range_subtype _, fun Z p hp => ?_⟩
  let q : Z.carrier →ₗ[k] LinearMap.ker f.1 := p.1.codRestrict _ (LinearMap.congr_fun hp)
  have hq : (LinearMap.ker f.1).subtype ∘ₗ q = p.1 := LinearMap.subtype_comp_codRestrict _ _ _
  have hqh : q ∈ Z.comodule.hom Q := LinearMap.ext fun z => hinj
    ((LinearMap.congr_fun hQ (q z)).symm.trans ((LinearMap.congr_fun p.2 z).trans
      (by rw [← hq]; exact LinearMap.lTensor_comp_apply C _ _ _)))
  refine ⟨⟨q, hqh⟩, Subtype.ext hq, fun r hr => Subtype.ext (LinearMap.ext fun z => ?_)⟩
  exact Submodule.injective_subtype _
    ((LinearMap.congr_fun (congrArg Subtype.val hr) z).trans (LinearMap.congr_fun hq z).symm)

end Structure

section Cokernel

variable {R : Type u} {C : Type w} [CommRing R] [AddCommGroup C] [Module R C] [Coalgebra R C]

/-- Cokernels: the cokernel of a morphism is a comodule, with the universal property. -/
theorem exists_cokernel {X Y : ComodCat.{v} R C} (f : X ⟶ Y) :
    ∃ (Q : ComodCat.{v} R C) (π : Y ⟶ Q), Function.Surjective π.1 ∧
      LinearMap.ker π.1 = LinearMap.range f.1 ∧
      ∀ (Z : ComodCat.{v} R C) (p : Y ⟶ Z), p.1 ∘ₗ f.1 = 0 → ∃! q : Q ⟶ Z, π ≫ q = p := by
  let π := (LinearMap.range f.1).mkQ
  have h0 : LinearMap.range f.1 ≤ LinearMap.ker (π.lTensor C ∘ₗ Y.comodule.coact) := by
    rintro _ ⟨x, rfl⟩
    have hπf : π ∘ₗ f.1 = 0 := LinearMap.range_le_ker_iff.1 (Submodule.ker_mkQ _).ge
    refine (congrArg (π.lTensor C) (LinearMap.congr_fun f.2 x)).trans ?_
    change π.lTensor C (f.1.lTensor C (X.comodule.coact x)) = 0
    rw [← LinearMap.lTensor_comp_apply, hπf, LinearMap.lTensor_zero, LinearMap.zero_apply]
  let ρ := (LinearMap.range f.1).liftQ _ h0
  have hsurj : Function.Surjective π := Submodule.mkQ_surjective _
  obtain ⟨Q, hQ⟩ : ∃ Q : LeftComodule R C (Y.carrier ⧸ LinearMap.range f.1),
      π ∈ Y.comodule.hom Q :=
    ⟨{ coact := ρ
       coassoc := by
        refine LinearMap.ext fun z => ?_
        obtain ⟨y, rfl⟩ := hsurj z
        have h1 := congrArg ((π.lTensor C).lTensor C) (LinearMap.congr_fun Y.comodule.coassoc y)
        have h2 : ∀ z : C ⊗[R] Y.carrier,
            (π.lTensor C).lTensor C (TensorProduct.assoc R C C Y.carrier
              ((CoalgebraStruct.comul (R := R)).rTensor _ z)) =
            TensorProduct.assoc R C C _ ((CoalgebraStruct.comul (R := R)).rTensor _
              (π.lTensor C z)) := fun z => by
          induction z using TensorProduct.induction_on with
          | zero => simp
          | add a b ha hb => simp only [map_add, ha, hb]
          | tmul a y =>
            simp only [LinearMap.rTensor_tmul, LinearMap.lTensor_tmul]
            induction CoalgebraStruct.comul (R := R) a using TensorProduct.induction_on with
            | zero => simp
            | add a b ha hb => simp only [map_add, add_tmul, ha, hb]
            | tmul a b => simp
        simp only [LinearMap.comp_apply, LinearEquiv.coe_coe] at h1 ⊢
        rw [h2, ← LinearMap.lTensor_comp_apply] at h1
        show _ = ρ.lTensor C (π.lTensor C (Y.comodule.coact y))
        rw [← LinearMap.lTensor_comp_apply C ρ π]
        exact h1
       counit_coact := by
        refine LinearMap.ext fun z => ?_
        obtain ⟨y, rfl⟩ := hsurj z
        have h1 := congrArg π (LinearMap.congr_fun Y.comodule.counit_coact y)
        have h2 : ∀ z : C ⊗[R] Y.carrier,
            π (TensorProduct.lid R Y.carrier ((CoalgebraStruct.counit (R := R)).rTensor _ z)) =
              TensorProduct.lid R _ ((CoalgebraStruct.counit (R := R)).rTensor _
                (π.lTensor C z)) := fun z => by
          induction z using TensorProduct.induction_on with
          | zero => simp
          | add a b ha hb => simp only [map_add, ha, hb]
          | tmul a y => simp
        simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, LinearMap.id_apply] at h1 ⊢
        rw [h2] at h1
        exact h1 }, LinearMap.ext fun _ => rfl⟩
  refine ⟨⟨ModuleCat.of R (Y.carrier ⧸ LinearMap.range f.1), Q⟩, ⟨π, hQ⟩, hsurj,
    Submodule.ker_mkQ _, fun Z p hp => ?_⟩
  let q := (LinearMap.range f.1).liftQ p.1 (LinearMap.range_le_ker_iff.2 hp)
  have hqπ : q ∘ₗ π = p.1 := Submodule.liftQ_mkQ _ _ _
  have hqh : q ∈ Q.hom Z.comodule := LinearMap.ext fun z => by
    obtain ⟨y, rfl⟩ := hsurj z
    refine ((LinearMap.congr_fun p.2 y).trans ?_).trans
      (congrArg (q.lTensor C) (LinearMap.congr_fun hQ y)).symm
    rw [← hqπ]
    exact LinearMap.lTensor_comp_apply C _ _ _
  refine ⟨⟨q, hqh⟩, Subtype.ext hqπ, fun r hr => Subtype.ext (LinearMap.ext fun z => ?_)⟩
  obtain ⟨y, rfl⟩ := hsurj z
  exact (LinearMap.congr_fun (congrArg Subtype.val hr) y).trans (LinearMap.congr_fun hqπ y).symm

/-- Pushforward: along a coalgebra map `f : C → D` the regular comodule of `D` is a quotient of a
pushed forward comodule exactly when `f` is surjective. -/
theorem exists_surjective_pushforward_iff {D : Type w} [AddCommGroup D] [Module R D]
    [Coalgebra R D] (f : C →ₗc[R] D) :
    (∃ (X : ComodCat.{w} R C) (π : X.carrier →ₗ[R] D), Function.Surjective π ∧
        π ∈ (X.comodule.corestrict f).hom (LeftComodule.self R D)) ↔
      Function.Surjective f := by
  constructor
  · rintro ⟨X, π, hπ, hπh⟩ d
    obtain ⟨x, rfl⟩ := hπ d
    have e := congrArg (fun z => TensorProduct.rid R D
      ((CoalgebraStruct.counit (R := R)).lTensor D z)) (LinearMap.congr_fun hπh x)
    have h1 : TensorProduct.rid R D ((CoalgebraStruct.counit (R := R)).lTensor D
        (CoalgebraStruct.comul (R := R) (π x))) = π x := by simp
    have h2 : ∀ z : C ⊗[R] X.carrier, TensorProduct.rid R D
        ((CoalgebraStruct.counit (R := R)).lTensor D (π.lTensor D
          ((f : C →ₗ[R] D).rTensor X.carrier z))) =
        f (TensorProduct.rid R C ((CoalgebraStruct.counit (R := R) ∘ₗ π).lTensor C z)) :=
      fun z => by
        induction z using TensorProduct.induction_on with
        | zero => simp
        | add a b ha hb => simp only [map_add, ha, hb]
        | tmul a y => simp
    exact ⟨_, (h2 _).symm.trans (e.symm.trans h1)⟩
  · intro hf
    refine ⟨⟨ModuleCat.of R C, LeftComodule.self R C⟩, (f : C →ₗ[R] D), hf,
      LinearMap.ext fun c => ?_⟩
    refine (CoalgHomClass.map_comp_comul_apply f c).symm.trans ?_
    change TensorProduct.map (f : C →ₗ[R] D) (f : C →ₗ[R] D) _ =
      (f : C →ₗ[R] D).lTensor D ((f : C →ₗ[R] D).rTensor C (CoalgebraStruct.comul (R := R) c))
    rw [← LinearMap.comp_apply (LinearMap.lTensor D _) (LinearMap.rTensor C _),
      LinearMap.lTensor_comp_rTensor]

end Cokernel

/-- Braiding: over a commutative bialgebra, which is coquasitriangular for `ε ⊗ ε`, the flip is a
morphism between the two tensor products of two comodules. -/
theorem flip_mem_hom {k H : Type u} [CommRing k] [CommRing H] [Bialgebra k H]
    (P Q : ComodCat.{u} k H) :
    (TensorProduct.comm k P.carrier Q.carrier).toLinearMap ∈
      (P.comodule.tensor Q.comodule).hom (Q.comodule.tensor P.comodule) :=
  TensorProduct.ext' fun x y => by
    show ComoduleBraiding.mulTensor (Q.comodule.coact y ⊗ₜ P.comodule.coact x) =
      (TensorProduct.comm k P.carrier Q.carrier).toLinearMap.lTensor H
        (ComoduleBraiding.mulTensor (P.comodule.coact x ⊗ₜ Q.comodule.coact y))
    induction P.comodule.coact x using TensorProduct.induction_on with
    | zero => simp
    | add u v hu hv => simp only [add_tmul, tmul_add, map_add, hu, hv]
    | tmul a p =>
      induction Q.comodule.coact y using TensorProduct.induction_on with
      | zero => simp
      | add u v hu hv => simp only [add_tmul, tmul_add, map_add, hu, hv]
      | tmul b q => simp [mul_comm]

/-- Cosemisimplicity: over a group algebra every comodule is the sum of its lines, a vector being
a finite sum of vectors on each of which the coaction is a group element. -/
theorem exists_grading {k : Type u} [Field k] {G : Type u} [Monoid G]
    (X : ComodCat.{v} k (MonoidAlgebra k G)) (x : X.carrier) :
    ∃ c : G →₀ X.carrier, (∀ g, X.comodule.coact (c g) = single g (1 : k) ⊗ₜ[k] c g) ∧
      (c.sum fun _ y => y) = x := by
  classical
  let B := MonoidAlgebra.basis G k
  let E := TensorProduct.equivFinsuppOfBasisLeft (N := X.carrier) B
  let c := E (X.comodule.coact x)
  have hc : X.comodule.coact x = c.sum fun g y => B g ⊗ₜ[k] y := by
    rw [← TensorProduct.equivFinsuppOfBasisLeft_symm_apply, LinearEquiv.symm_apply_apply]
  refine ⟨c, fun g => ?_, ?_⟩
  · have e := congrArg (fun z => TensorProduct.lid k (MonoidAlgebra k G ⊗[k] X.carrier)
      ((B.coord g).rTensor _ z)) (LinearMap.congr_fun X.comodule.coassoc x)
    simp only [LinearMap.comp_apply, LinearEquiv.coe_coe] at e
    rw [hc, Finsupp.sum, map_sum, map_sum, map_sum, map_sum, map_sum, map_sum, map_sum] at e
    simp only [LinearMap.rTensor_tmul, LinearMap.lTensor_tmul, B, MonoidAlgebra.basis_apply,
      CoalgebraStruct.comul, TensorProduct.lid_tmul] at e
    simp [MonoidAlgebra.basis, Finsupp.single_apply, ite_smul, Finset.sum_ite_eq'] at e
    by_cases hg : c g = 0
    · simp [hg]
    · simpa [hg] using e.symm
  · have e := LinearMap.congr_fun X.comodule.counit_coact x
    simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, LinearMap.id_apply] at e
    rw [hc, Finsupp.sum, map_sum, map_sum] at e
    refine Eq.trans (Finset.sum_congr rfl fun g _ => ?_) e
    simp [B, MonoidAlgebra.basis_apply]

/-- Non-example: coassociativity fails for the coaction `v₁ ↦ 1 ⊗ v₁ + ([-1] - 1) ⊗ v₀`, as
`[-1] - 1` is not primitive. -/
theorem not_exists_extension_sign :
    ¬ ∃ (X : ComodCat.{0, 0, 0} ℚ (MonoidAlgebra ℚ ℤˣ)) (b : Module.Basis (Fin 2) ℚ X.carrier),
      X.comodule.coact (b 0) = (single 1 1 : MonoidAlgebra ℚ ℤˣ) ⊗ₜ[ℚ] b 0 ∧
        X.comodule.coact (b 1) = (single 1 1 : MonoidAlgebra ℚ ℤˣ) ⊗ₜ[ℚ] b 1 +
          (single (-1) 1 - single 1 1 : MonoidAlgebra ℚ ℤˣ) ⊗ₜ[ℚ] b 0 := by
  intro h
  have e : CoalgebraStruct.comul (R := ℚ) (single (-1) 1 - single 1 1 : Cz) = _ :=
    (exists_extension_iff_isSkewPrimitiveElem gOne gOne _).1 h
  have e' := congrArg (fun z => LinearMap.mul' ℚ ℚ
    (TensorProduct.map sgn.toLinearMap sgn.toLinearMap z)) e
  simp [gOne, sgn_single, tmul_sub, sub_tmul] at e'
  norm_num at e'

/-- Non-example: by counitality no nonzero vector of a comodule has coaction zero. -/
theorem not_exists_coact_eq_zero :
    ¬ ∃ (X : ComodCat.{0, 0, 0} ℚ (MonoidAlgebra ℚ ℤˣ)) (x : X.carrier),
      x ≠ 0 ∧ X.comodule.coact x = 0 :=
  fun ⟨X, _, hx, h⟩ => hx (ComodCat.coact_injective X (h.trans (map_zero _).symm))

/-- Counitality in the category alone: over the coalgebra `ℚ` two lines have a non-zero morphism
between them. -/
theorem not_subsingleton_hom_lines (X Y : ComodCat.{0, 0, 0} ℚ ℚ)
    (hX : Module.finrank ℚ X.carrier = 1) (hY : Module.finrank ℚ Y.carrier = 1) :
    ¬ Subsingleton (X ⟶ Y) := by
  have := Module.finite_of_finrank_eq_succ hX
  have := Module.finite_of_finrank_eq_succ hY
  have := Module.nontrivial_of_finrank_eq_succ hX
  let e := LinearEquiv.ofFinrankEq X.carrier Y.carrier (hX.trans hY.symm)
  have he : e.toLinearMap ∈ X.comodule.hom Y.comodule := LinearMap.ext fun x => by
    simp [ComodCat.coact_eq_one_tmul]
  intro h
  obtain ⟨x, hx⟩ := exists_ne (0 : X.carrier)
  have h0 := congrArg Subtype.val
    (h.elim (⟨e.toLinearMap, he⟩ : X ⟶ Y) ⟨0, zero_mem (X.comodule.hom Y.comodule)⟩)
  exact hx (e.injective ((LinearMap.congr_fun h0 x).trans (map_zero e).symm))

/-- Coassociativity in the category alone: over `ℚ[ℤˣ]` every non-zero comodule receives a
non-zero morphism from a line. -/
theorem exists_line_hom (X : ComodCat.{0, 0, 0} ℚ (MonoidAlgebra ℚ ℤˣ))
    (hX : ¬ Subsingleton X.carrier) :
    ∃ L : ComodCat.{0, 0, 0} ℚ (MonoidAlgebra ℚ ℤˣ),
      Module.finrank ℚ L.carrier = 1 ∧ ¬ Subsingleton (L ⟶ X) := by
  have := not_subsingleton_iff_nontrivial.1 hX
  obtain ⟨x, hx⟩ := exists_ne (0 : X.carrier)
  obtain ⟨c, hc, hsum⟩ := exists_grading X x
  obtain ⟨g, hg⟩ : ∃ g, c g ≠ 0 := by
    by_contra h
    exact hx (hsum.symm.trans (Finset.sum_eq_zero fun g _ => not_not.1 fun hn => h ⟨g, hn⟩))
  let L : ComodCat.{0, 0, 0} ℚ (MonoidAlgebra ℚ ℤˣ) :=
    ⟨ModuleCat.of ℚ ℚ, LeftComodule.trivial ℚ ⟨single g 1, isGroupLikeElem_single_one g⟩⟩
  have hf : LinearMap.toSpanSingleton ℚ X.carrier (c g) ∈ L.comodule.hom X.comodule :=
    LinearMap.ext_ring (by simp [L, LeftComodule.trivial, hc g])
  refine ⟨L, Module.finrank_self ℚ, fun h => hg ?_⟩
  have h0 := congrArg Subtype.val
    (h.elim (⟨_, hf⟩ : L ⟶ X) ⟨0, zero_mem (L.comodule.hom X.comodule)⟩)
  exact (LinearMap.toSpanSingleton_apply_one ℚ X.carrier (c g)).symm.trans
    (LinearMap.congr_fun h0 1)

end ComodCatModel
