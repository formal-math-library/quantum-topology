/-
Tests for pure tensors of module categories.
-/
import Canon.Lemmas.Links3.ModuleCategory.FunctionHom
import Canon.Lemmas.TensorCat.Dual.CompositeUniversal
import Canon.Published3.ModuleCategory.PureTensor

/-!
# Tests for pure tensors of module categories

The underlying object and the action of the pure tensor `m ⊠ n`.  The pure tensors are balanced, and
`m ⊠ q` is the free module on `m`.  Under the usual hypotheses the functor of pure tensors is the
universal balanced functor, that is the relative Deligne tensor product of the library.  For a
monoidal category that acts on itself from both sides, with `q` the unit object, `m ⊠ n` is the
tensor product `m ⊗ n`; for sets and any `q` it is the product of `m` and the set of functions from
`q` to `n`.
-/

namespace Published3.PureTensorSanity

open CategoryTheory CategoryTheory.Limits MonoidalCategory TensorCat
open scoped MonoidalLeftAction MonoidalRightAction

universe w v u

section General

variable {B : Type (max u v)} [Category.{v} B] [MonoidalCategory B]
  {M : Type (max u v)} [Category.{v} M] [MonoidalRightAction B M]
  {N : Type (max u v)} [Category.{v} N] [MonoidalLeftAction B N] {q : N}

/-- The pure tensor `m ⊠ n` is the object `m ⊙ᵣ Hom(q, n)`. -/
theorem pureTensor_A (ih : ∀ n : N, InternalHom B q n) (m : M) (n : N) :
    (((pureTensor ih).obj m).obj n).A = m ⊙ᵣ (ih n).obj :=
  rfl

/-- The endomorphisms of `q` act on `m ⊠ n` through the composition of internal Homs. -/
theorem pureTensor_a (ih : ∀ n : N, InternalHom B q n) (m : M) (n : N) :
    (((pureTensor ih).obj m).obj n).a =
      (αᵣ m (ih n).obj (ih q).obj).inv ≫ m ⊴ᵣ (ih q).comp (ih n) (ih n) :=
  rfl

/-- The pure tensor `m ⊠ q` is the free module on `m`. -/
theorem nonempty_pureTensor_iso_free (ih : ∀ n : N, InternalHom B q n) (m : M) :
    Nonempty (((pureTensor ih).obj m).obj q ≅ (CompositeModel.monad M ih).free.obj m) :=
  ⟨Iso.refl _⟩

/-- The pure tensors are balanced: `(m ⊙ b) ⊠ n` is isomorphic to `m ⊠ (b ⊙ n)`. -/
theorem nonempty_balancing_iso [RigidCategory B] (ih : ∀ n : N, InternalHom B q n) (m : M) (b : B)
    (n : N) : Nonempty (((pureTensor ih).obj (m ⊙ᵣ b)).obj n ≅
      ((pureTensor ih).obj m).obj (b ⊙ₗ n)) :=
  ⟨CompositeModel.balancingIso ih m b n⟩

end General

section Universal

variable {k : Type w} [Field k]
  {B : Type (max u v)} [Category.{v} B] [MonoidalCategory B] [Abelian B] [RigidCategory B]
  [Linear k B]
  {M : Type (max u v)} [Category.{v} M] [Abelian M] [Linear k M] [MonoidalRightAction B M]
  {N : Type (max u v)} [Category.{v} N] [Abelian N] [Linear k N] [MonoidalLeftAction B N]
  {q : N}

attribute [local instance] CompositeModel.monObj MonadAlgebra.linear

/-- The functor of pure tensors, with a balancing, is the relative Deligne tensor product of `M` and
`N` over `B`, when `q` is a projective separator and the actions are right exact. -/
theorem exists_isRelativeDeligneProduct (ih : ∀ n : N, InternalHom B q n)
    [Functor.Additive (CompositeModel.monad M ih : M ⥤ M)]
    [Functor.Linear k (CompositeModel.monad M ih : M ⥤ M)]
    [PreservesFiniteColimits (CompositeModel.monad M ih : M ⥤ M)] [Projective q]
    (hM : IsRightExactBilinear k (MonoidalRightAction.curriedAction B M))
    (hN : IsRightExactLinear k (Ostrik.ihom ih)) (hq : IsSeparator q) :
    ∃ F : BalancedFunctor k B M N (CompositeModel.monad M ih).Algebra,
      F.functor = pureTensor ih ∧ IsRelativeDeligneProduct k F :=
  ⟨CompositeModel.balancedFunctor ih hM hN, rfl,
    CompositeModel.isRelativeDeligneProduct_balancedFunctor ih hM hN hq⟩

end Universal

section Regular

/-- In a monoidal category acting on itself, an object `n` is an internal Hom from the unit object
to itself. -/
def unitHom {B : Type (max u v)} [Category.{v} B] [MonoidalCategory B] (n : B) :
    InternalHom B (𝟙_ B) n where
  obj := n
  homEquiv Z := (ρ_ Z).homCongr (Iso.refl n)
  homEquiv_naturality f g := by simp [Iso.homCongr]

/-- For a monoidal category that acts on itself, the pure tensor `m ⊠ n` is `m ⊗ n`. -/
theorem pureTensor_unitHom : ∀ (B : Type (max u v)) [Category.{v} B] [MonoidalCategory B] (m n : B),
    (((pureTensor (M := B) unitHom).obj m).obj n).A = m ⊗ n := by
  intro B _ _ m n
  rfl

/-- For the category of sets acting on itself, the pure tensor `m ⊠ n` is the product of `m` with
the set of functions from `q` to `n`. -/
theorem pureTensor_functionHom : ∀ q m n : Type,
    (((pureTensor (M := Type) (functionHom q)).obj m).obj n).A = (m × (q → n)) := by
  intro q m n
  rfl

end Regular

end Published3.PureTensorSanity
