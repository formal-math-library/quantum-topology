import Mathlib.Data.Complex.Basic
import Mathlib.LinearAlgebra.BilinearForm.IsometryEquiv
import Mathlib.LinearAlgebra.BilinearForm.Properties
import Mathlib.LinearAlgebra.Charpoly.Basic
import Mathlib.LinearAlgebra.Trace
import Mathlib.FieldTheory.Separable
import Mathlib.RepresentationTheory.Irreducible

universe u

/-- A symplectic space of rank `n` over a field `K`: a finite-dimensional `K`-vector space of
dimension `2n` with a nondegenerate alternating bilinear form. The rank `0` space is the zero space.
See more: Lusztig, *Hecke algebras with unequal parameters*, §0.5.
Catalogue: rt-con-functorial-unipotent-cuspidal-module-symplectic-groups. -/
structure SymplecticSpaceOfRank (K : Type*) [Field K] (n : ℕ) where
  /-- The underlying vector space. -/
  carrier : Type u
  [addCommGroup : AddCommGroup carrier]
  [module : Module K carrier]
  [finiteDimensional : FiniteDimensional K carrier]
  /-- The symplectic form. -/
  form : LinearMap.BilinForm K carrier
  isAlt : form.IsAlt
  nondegenerate : form.Nondegenerate
  finrank_eq : Module.finrank K carrier = 2 * n

namespace SymplecticSpaceOfRank

attribute [instance] addCommGroup module finiteDimensional

variable {K : Type*} [Field K] {n : ℕ}

instance : CoeSort (SymplecticSpaceOfRank.{u} K n) (Type u) := ⟨carrier⟩

variable (U : SymplecticSpaceOfRank.{u} K n)

/-- The symplectic group `Sp(U)`: the `K`-linear automorphisms `g` of `U` with
`ω(g x, g y) = ω(x, y)`; for `U` over `F_q` this is the group `G^F` of the source.
See more: Lusztig, *Hecke algebras with unequal parameters*, §0.5.
Catalogue: rt-con-functorial-unipotent-cuspidal-module-symplectic-groups. -/
def symplecticGroup : Subgroup (U ≃ₗ[K] U) where
  carrier := {g | ∀ x y, U.form (g x) (g y) = U.form x y}
  one_mem' := fun _ _ ↦ rfl
  mul_mem' := fun {g h} hg hh x y ↦ (hg (h x) (h y)).trans (hh x y)
  inv_mem' := fun {g} hg x y ↦ by
    simpa only [LinearEquiv.coe_inv, LinearEquiv.apply_symm_apply] using
      (hg (g⁻¹ x) (g⁻¹ y)).symm

/-- An automorphism of `U` is regular semisimple if its characteristic polynomial is separable,
i.e. its `2n` eigenvalues in an algebraic closure are distinct. For `g ∈ Sp(U)` these are the
regular elements of the (unique) maximal torus `T^F = C_{Sp(U)}(g)` containing `g`.
See more: Lusztig, *Hecke algebras with unequal parameters*, §0.5.
Catalogue: rt-con-functorial-unipotent-cuspidal-module-symplectic-groups. -/
def IsRegularSemisimple (g : U ≃ₗ[K] U) : Prop :=
  (LinearMap.charpoly (g : U →ₗ[K] U)).Separable

/-- An automorphism `g` of `U` lies in a proper `K`-rational parabolic subgroup of `Sp(U)`: it
stabilises a nonzero isotropic subspace `W` (the proper parabolics are the stabilisers of
nonzero isotropic flags). For regular semisimple `g` this says the maximal torus `C(g)` lies in a
proper `F`-stable parabolic.
See more: Lusztig, *Hecke algebras with unequal parameters*, §0.5.
Catalogue: rt-con-functorial-unipotent-cuspidal-module-symplectic-groups. -/
def IsInProperParabolic (g : U ≃ₗ[K] U) : Prop :=
  ∃ W : Submodule K U, W ≠ ⊥ ∧ (∀ x ∈ W, ∀ y ∈ W, U.form x y = 0) ∧ ∀ w ∈ W, g w ∈ W

/-- A complex representation `E` of `Sp(U)` is unipotent cuspidal (Lusztig §0.2, `q` large): it
is irreducible; its character is constant, equal to an integer `c_T`, on the regular elements of
each maximal torus `T^F = C(s)` (`s` regular semisimple); and `c_T = 0` when `T` lies in a
proper parabolic.
See more: Lusztig, *Hecke algebras with unequal parameters*, §0.5.
Catalogue: rt-con-functorial-unipotent-cuspidal-module-symplectic-groups. -/
def IsUnipotentCuspidal {E : Type*} [AddCommGroup E] [Module ℂ E]
    (ρ : Representation ℂ (symplecticGroup U) E) : Prop :=
  ρ.IsIrreducible ∧
  (∀ s : symplecticGroup U, U.IsRegularSemisimple s.1 → ∃ c : ℤ, ∀ t : symplecticGroup U,
    t * s = s * t → U.IsRegularSemisimple t.1 → LinearMap.trace ℂ E (ρ t) = c) ∧
  ∀ s : symplecticGroup U, U.IsRegularSemisimple s.1 → U.IsInProperParabolic s.1 →
    LinearMap.trace ℂ E (ρ s) = 0

variable (K n)

/-- A functor from the groupoid of rank-`n` symplectic `K`-spaces and their isometries to
finite-dimensional complex vector spaces: it attaches to each symplectic space a
finite-dimensional `ℂ`-vector space, and to each isometry an isomorphism between the attached
spaces.
See more: Lusztig, *Hecke algebras with unequal parameters*, §0.5.
Catalogue: rt-con-functorial-unipotent-cuspidal-module-symplectic-groups. -/
structure ModuleFunctor where
  /-- The vector space attached to a symplectic space. -/
  obj : SymplecticSpaceOfRank.{u} K n → Type u
  [addCommGroup : ∀ U, AddCommGroup (obj U)]
  [module : ∀ U, Module ℂ (obj U)]
  [finiteDimensional : ∀ U, FiniteDimensional ℂ (obj U)]
  /-- The isomorphism attached to an isometry. -/
  map {U U' : SymplecticSpaceOfRank.{u} K n} : U.form.IsometryEquiv U'.form → (obj U ≃ₗ[ℂ] obj U')
  map_refl (U : SymplecticSpaceOfRank.{u} K n) :
    map (LinearMap.BilinForm.IsometryEquiv.refl U.form) = LinearEquiv.refl ℂ (obj U)
  map_trans {U U' U'' : SymplecticSpaceOfRank.{u} K n} (e : U.form.IsometryEquiv U'.form)
    (e' : U'.form.IsometryEquiv U''.form) : map (e.trans e') = (map e).trans (map e')

namespace ModuleFunctor

attribute [instance] addCommGroup module finiteDimensional

variable {K n} (F : ModuleFunctor.{u} K n) (U : SymplecticSpaceOfRank.{u} K n)

/-- The representation of `Sp(U) = Aut(U)` on `F(U)` given by functoriality: `g ↦ F(g)`.
See more: Lusztig, *Hecke algebras with unequal parameters*, §0.5.
Catalogue: rt-con-functorial-unipotent-cuspidal-module-symplectic-groups. -/
def rep : Representation ℂ (symplecticGroup U) (F.obj U) where
  toFun g := (F.map { toLinearEquiv := g.1, map_app' := g.2 }).toLinearMap
  map_one' := by
    change (F.map (LinearMap.BilinForm.IsometryEquiv.refl U.form)).toLinearMap = _
    rw [F.map_refl]; rfl
  map_mul' g h := by
    change (F.map ((⟨h.1, h.2⟩ : U.form.IsometryEquiv U.form).trans ⟨g.1, g.2⟩)).toLinearMap = _
    rw [F.map_trans]; rfl

/-- `Sp(U)` acts on `F(U)` through the isomorphisms `F(g)`.
See more: Lusztig, *Hecke algebras with unequal parameters*, §0.5.
Catalogue: rt-con-functorial-unipotent-cuspidal-module-symplectic-groups. -/
@[simp]
lemma rep_apply (g : symplecticGroup U) :
    F.rep U g = (F.map { toLinearEquiv := g.1, map_app' := g.2 }).toLinearMap := rfl

end ModuleFunctor

end SymplecticSpaceOfRank

/-- Lusztig's functor `U ↦ D_k(U)`: a functor from symplectic `K`-spaces of dimension `2k² + 2k`
(with isometries) to finite-dimensional complex vector spaces such that, for every such `U`, the
`Sp(U)`-module `D_k(U)` is unipotent cuspidal. Intended for `K = F_q` finite with `q` large.
See more: Lusztig, *Hecke algebras with unequal parameters*, §0.5.
Catalogue: rt-con-functorial-unipotent-cuspidal-module-symplectic-groups. -/
structure FunctorialUnipotentCuspidalModule (K : Type*) [Field K] [Finite K] (k : ℕ) where
  /-- The underlying functor `D_k`. -/
  toFunctor : SymplecticSpaceOfRank.ModuleFunctor.{u} K (k ^ 2 + k)
  isUnipotentCuspidal (U : SymplecticSpaceOfRank.{u} K (k ^ 2 + k)) :
    U.IsUnipotentCuspidal (toFunctor.rep U)
