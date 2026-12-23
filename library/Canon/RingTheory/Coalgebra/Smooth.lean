import Mathlib.Algebra.Category.CoalgCat.Basic
import Mathlib.Algebra.DirectSum.Module
import Mathlib.LinearAlgebra.SymmetricAlgebra.Basic
import Mathlib.LinearAlgebra.TensorPower.Basic
import Mathlib.LinearAlgebra.TensorPower.Symmetric
import Mathlib.RingTheory.Spectrum.Prime.FreeLocus

open Coalgebra TensorProduct CategoryTheory DirectSum

universe u v

/-- The category `cCAlg^♭_R` of flat commutative coalgebras over `R`: the full subcategory of
Mathlib's category `CoalgCat R` of `R`-coalgebras spanned by the cocommutative coalgebras whose
underlying module is flat; its morphisms are the coalgebra homomorphisms `f` with `ε ∘ f = ε` and
`Δ ∘ f = (f ⊗ f) ∘ Δ`.
See more: Lurie, Elliptic cohomology II: orientations, Definition 1.1.1, p. 17.
Catalogue: ht-def-cocommutative-coalgebra. -/
abbrev FlatCocommCoalgCat (R : Type u) [CommRing R] : Type _ :=
  ObjectProperty.FullSubcategory fun C : CoalgCat.{v} R => Module.Flat R C ∧ IsCocomm R C

namespace Coalgebra

variable (R : Type u) {C : Type v} [CommSemiring R] [AddCommMonoid C] [Module R C]
  [CoalgebraStruct R C]

/-- The `η`-primitive elements `Prim_η(C) = {x ∈ C | Δ x = η ⊗ x + x ⊗ η}` of a coalgebra `C`, as
the submodule on which the comultiplication agrees with `x ↦ η ⊗ x + x ⊗ η`.
See more: Lurie, Elliptic cohomology II: orientations, Remark 1.1.7, p. 18.
Catalogue: ht-def-primitive-element-of-a-coalgebra. -/
def primitives (η : C) : Submodule R C :=
  LinearMap.eqLocus (comul : C →ₗ[R] C ⊗[R] C)
    (TensorProduct.mk R C C η + (TensorProduct.mk R C C).flip η)

end Coalgebra

namespace TensorPower

variable (R : Type u) (n : ℕ) (M : Type v) [CommSemiring R] [AddCommMonoid M] [Module R M]

/-- `Γ^n_R(M)`: the submodule of `M^{⊗n}` of symmetric tensors, i.e. tensors fixed by every
permutation `σ` of `Fin n` acting on `M^{⊗n}` by reindexing the tensor factors.
See more: Lurie, Elliptic cohomology II: orientations, Notation 1.1.9, p. 18.
Catalogue: ht-not-divided-power-algebra-symmetric-power. -/
def symmetricTensors : Submodule R (⨂[R]^n M) :=
  ⨅ σ : Equiv.Perm (Fin n), LinearMap.eqLocus
    ((PiTensorProduct.reindex R (fun _ : Fin n => M) σ : ⨂[R]^n M ≃ₗ[R] ⨂[R]^n M) :
      ⨂[R]^n M →ₗ[R] ⨂[R]^n M) LinearMap.id

end TensorPower

/-- `Γ*_R(M) = ⨁_{n ≥ 0} Γ^n_R(M)`, the graded module of symmetric tensors, the underlying module of
the divided power coalgebra of `M`.
See more: Lurie, Elliptic cohomology II: orientations, Notation 1.1.9, p. 18.
See more: Lurie, Elliptic cohomology II: orientations, Construction 1.1.11, p. 19.
Catalogue: ht-not-divided-power-algebra-symmetric-power. -/
abbrev DividedPowerCoalgebra (R : Type u) (M : Type v) [CommSemiring R] [AddCommMonoid M]
    [Module R M] : Type _ :=
  ⨁ n, TensorPower.symmetricTensors R n M

namespace DividedPowerCoalgebra

variable (R : Type u) (M : Type v) [CommSemiring R] [AddCommMonoid M] [Module R M]

/-- The component `Γ*_R(M) ⊗ Γ*_R(M) → M^{⊗a} ⊗ M^{⊗b}` in bidegree `(a, b)`: project both factors
to their degree `a` and `b` parts and include symmetric tensors into tensor powers.
See more: Lurie, Elliptic cohomology II: orientations, Construction 1.1.11, p. 19.
Catalogue: ht-con-divided-power-coalgebra. -/
def toTensorPower (a b : ℕ) :
    DividedPowerCoalgebra R M ⊗[R] DividedPowerCoalgebra R M →ₗ[R] ⨂[R]^a M ⊗[R] ⨂[R]^b M :=
  TensorProduct.map
    ((TensorPower.symmetricTensors R a M).subtype ∘ₗ component R ℕ _ a)
    ((TensorPower.symmetricTensors R b M).subtype ∘ₗ component R ℕ _ b)

/-- The divided power coalgebra `Γ*_R(M)`: linear maps `δ : Γ* → Γ* ⊗ Γ*` and `ε : Γ* → R` are its
comultiplication and counit when the bidegree `(a, b)` component of `δ` on `Γ^{a+b}` is
deconcatenation `M^{⊗(a+b)} ≅ M^{⊗a} ⊗ M^{⊗b}` (the source's `μ^{a,b}` composed with the diagonal
`M → M ⊕ M`), the other components vanish, and `ε` is `Γ^0 ≅ R` in degree `0` and zero otherwise.
See more: Lurie, Elliptic cohomology II: orientations, Construction 1.1.11, p. 19.
Catalogue: ht-con-divided-power-coalgebra. -/
structure IsComulCounit (δ : DividedPowerCoalgebra R M →ₗ[R]
    DividedPowerCoalgebra R M ⊗[R] DividedPowerCoalgebra R M)
    (ε : DividedPowerCoalgebra R M →ₗ[R] R) : Prop where
  /-- On `Γ^{a+b}` the bidegree `(a, b)` component of `δ` is deconcatenation. -/
  comul_lof (a b : ℕ) (x : TensorPower.symmetricTensors R (a + b) M) :
    toTensorPower R M a b (δ (lof R ℕ _ (a + b) x)) =
      (TensorPower.mulEquiv (R := R) (M := M)).symm (x : ⨂[R]^(a + b) M)
  /-- On `Γ^n` the bidegree `(a, b)` component of `δ` vanishes unless `a + b = n`. -/
  comul_lof_of_ne (n a b : ℕ) (h : a + b ≠ n) (x : TensorPower.symmetricTensors R n M) :
    toTensorPower R M a b (δ (lof R ℕ _ n x)) = 0
  /-- On `Γ^0 = M^{⊗0}` the counit is the identification with `R`. -/
  counit_lof_zero (x : TensorPower.symmetricTensors R 0 M) :
    ε (lof R ℕ _ 0 x) = PiTensorProduct.isEmptyEquiv (Fin 0) (x : ⨂[R]^0 M)
  /-- The counit vanishes in positive degree. -/
  counit_lof_of_ne (n : ℕ) (h : n ≠ 0) (x : TensorPower.symmetricTensors R n M) :
    ε (lof R ℕ _ n x) = 0

/-- A linear isomorphism `e : C ≅ Γ*_R(M)` is an isomorphism of coalgebras onto the divided power
coalgebra: transporting `Δ_C` and `ε_C` along `e` gives the structure maps of `Γ*_R(M)`.
See more: Lurie, Elliptic cohomology II: orientations, Construction 1.1.11, p. 19.
Catalogue: ht-con-divided-power-coalgebra. -/
def IsCoalgEquiv {C : Type*} [AddCommMonoid C] [Module R C] [CoalgebraStruct R C]
    (e : C ≃ₗ[R] DividedPowerCoalgebra R M) : Prop :=
  IsComulCounit R M (TensorProduct.map (e : C →ₗ[R] _) (e : C →ₗ[R] _) ∘ₗ comul ∘ₗ
    (e.symm : DividedPowerCoalgebra R M →ₗ[R] C))
    (counit ∘ₗ (e.symm : DividedPowerCoalgebra R M →ₗ[R] C))

end DividedPowerCoalgebra

namespace Coalgebra

variable (R : Type u) (C : Type v) [CommRing R] [AddCommGroup C] [Module R C] [Coalgebra R C]

/-- A coalgebra `C` over `R` is *smooth* if it is isomorphic, as a coalgebra, to a divided power
coalgebra `Γ*_R(M)` with `M` a finitely generated projective `R`-module (projective of finite rank).
See more: Lurie, Elliptic cohomology II: orientations, Definition 1.1.14, p. 19.
Catalogue: ht-def-smooth-coalgebra. -/
def IsSmooth : Prop :=
  ∃ (M : Type u) (_ : AddCommGroup M) (_ : Module R M) (_ : Module.Projective R M)
    (_ : Module.Finite R M) (e : C ≃ₗ[R] DividedPowerCoalgebra R M),
    DividedPowerCoalgebra.IsCoalgEquiv R M e

/-- A coalgebra `C` over `R` is *smooth of dimension `r`* if it is isomorphic, as a coalgebra, to
`Γ*_R(M)` with `M` finitely generated projective of constant rank `r` (rank `r` at every prime).
See more: Lurie, Elliptic cohomology II: orientations, Definition 1.1.14, p. 19.
Catalogue: ht-def-smooth-coalgebra. -/
def IsSmoothOfDim (r : ℕ) : Prop :=
  ∃ (M : Type u) (_ : AddCommGroup M) (_ : Module R M) (_ : Module.Projective R M)
    (_ : Module.Finite R M) (_ : Module.rankAtStalk (R := R) M = fun _ => r)
    (e : C ≃ₗ[R] DividedPowerCoalgebra R M), DividedPowerCoalgebra.IsCoalgEquiv R M e

/-- A coalgebra `C` over `R` is standard smooth if, for some `n`, it is isomorphic as a coalgebra
to the divided power coalgebra `Γ*_R(Rⁿ)` of a free module of finite rank.
See more: Lurie, Elliptic cohomology II: orientations, Definition 1.4.8, p. 45.
Catalogue: ht-def-standard-smooth-coalgebra. -/
def IsStandardSmooth : Prop :=
  ∃ (n : ℕ) (e : C ≃ₗ[R] DividedPowerCoalgebra R (Fin n → R)),
    DividedPowerCoalgebra.IsCoalgEquiv R (Fin n → R) e

end Coalgebra

/-- The category `cCAlg^sm_R`: the full subcategory of `cCAlg^♭_R` on the smooth coalgebras.
See more: Lurie, Elliptic cohomology II: orientations, Definition 1.1.14, p. 19.
Catalogue: ht-def-smooth-coalgebra. -/
abbrev SmoothCoalgCat (R : Type u) [CommRing R] : Type _ :=
  ObjectProperty.FullSubcategory fun C : FlatCocommCoalgCat.{u, v} R => Coalgebra.IsSmooth R C.obj
