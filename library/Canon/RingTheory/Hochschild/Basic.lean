import Mathlib.Algebra.Algebra.Unitization
import Mathlib.Algebra.Category.ModuleCat.Abelian
import Mathlib.Algebra.Homology.ShortComplex.Abelian
import Mathlib.Algebra.Homology.ShortComplex.HomologicalComplex
import Mathlib.Algebra.Module.Opposite
import Mathlib.CategoryTheory.ComposableArrows.Basic
import Mathlib.CategoryTheory.Linear.Basic
import Mathlib.LinearAlgebra.PiTensorProduct.Basic

open CategoryTheory
open scoped TensorProduct

universe u v w

namespace Algebra

variable (R : Type u) [CommRing R] (A : Type u) [Ring A] [Algebra R A]
  (M : Type u) [AddCommGroup M] [Module R M] [Module A M] [Module Aᵐᵒᵖ M]

/-- The Hochschild `n`-chains `C_n(A, M) = M ⊗ A^{⊗ n}`.
See more: Costello, Topological conformal field theories and Calabi–Yau categories, §7.4, eq. 7.4.1.
Catalogue: qt-def-hochschild-chain-complex. -/
abbrev HochschildChains (n : ℕ) : Type u := M ⊗[R] PiTensorProduct R fun _ : Fin n => A

variable {A M} in
/-- The Hochschild boundary of `m ⊗ a₀ ⊗ ⋯ ⊗ aₙ`: `m a₀ ⊗ a₁ ⊗ ⋯ ⊗ aₙ`
`+ ∑ᵢ (-1)^{i+1} m ⊗ ⋯ ⊗ aᵢ aᵢ₊₁ ⊗ ⋯ + (-1)^{n+1} aₙ m ⊗ a₀ ⊗ ⋯ ⊗ aₙ₋₁`.
See more: Costello, Topological conformal field theories and Calabi–Yau categories, §7.4, eq. 7.4.1.
Catalogue: qt-def-hochschild-chain-complex. -/
def hochschildChainBoundary {n : ℕ} (m : M) (a : Fin (n + 1) → A) : HochschildChains R A M n :=
  (MulOpposite.op (a 0) • m) ⊗ₜ[R] PiTensorProduct.tprod R (Fin.tail a) +
    ∑ i : Fin n, (-1 : ℤ) ^ (i.val + 1) •
      m ⊗ₜ[R] PiTensorProduct.tprod R (Fin.contractNth i.castSucc (· * ·) a) +
    (-1 : ℤ) ^ (n + 1) • (a (Fin.last n) • m) ⊗ₜ[R] PiTensorProduct.tprod R (Fin.init a)

/-- The Hochschild complex `C_*(A, M)`: `C_n ≅ M ⊗ A^{⊗ n}`, `d = hochschildChainBoundary`.
See more: Costello, Topological conformal field theories and Calabi–Yau categories, §7.4, eq. 7.4.1.
Catalogue: qt-def-hochschild-chain-complex. -/
structure HochschildChainComplex [SMulCommClass A Aᵐᵒᵖ M] [IsScalarTower R A M]
    [IsScalarTower R Aᵐᵒᵖ M] where
  /-- The underlying chain complex of `R`-modules. -/
  complex : ChainComplex (ModuleCat.{u} R) ℕ
  /-- The identification `C_n ≅ M ⊗ A^{⊗ n}`. -/
  iso : ∀ n, complex.X n ≅ ModuleCat.of R (HochschildChains R A M n)
  /-- On pure tensors the differential is `hochschildChainBoundary`. -/
  d_apply : ∀ (n : ℕ) (m : M) (a : Fin (n + 1) → A),
    (iso n).hom.hom ((complex.d (n + 1) n).hom ((iso (n + 1)).inv.hom
      (m ⊗ₜ[R] PiTensorProduct.tprod R a))) = hochschildChainBoundary R m a

variable [SMulCommClass A Aᵐᵒᵖ M] [IsScalarTower R A M] [IsScalarTower R Aᵐᵒᵖ M]

variable {R A M} in
/-- A quotient `π : C_*(A, M) ⟶ Q`, surjective with kernel `N n` in degree `n`.
See more: Costello, Topological conformal field theories and Calabi–Yau categories, §7.4, unnumbered.
Catalogue: qt-def-normalised-reduced-hochschild-chain-complex. -/
structure HochschildChainComplex.Quotient (H : HochschildChainComplex R A M)
    (N : ∀ n, Submodule R (HochschildChains R A M n)) where
  /-- The quotient chain complex. -/
  complex : ChainComplex (ModuleCat.{u} R) ℕ
  /-- The projection from `C_*(A, M)`. -/
  π : H.complex ⟶ complex
  /-- `π` is surjective in every degree. -/
  π_surjective : ∀ n, Function.Surjective (π.f n).hom
  /-- The kernel of `π` in degree `n` is `N n`. -/
  ker_π : ∀ n, LinearMap.ker (π.f n).hom = (N n).comap (H.iso n).hom.hom

/-- The degenerate chains: the span of `m ⊗ a₁ ⊗ ⋯ ⊗ aₙ` with at least one `aᵢ = 1`.
See more: Costello, Topological conformal field theories and Calabi–Yau categories, §7.4, unnumbered.
Catalogue: qt-def-normalised-reduced-hochschild-chain-complex. -/
def degenerateHochschildChains (n : ℕ) : Submodule R (HochschildChains R A M n) :=
  Submodule.span R {x | ∃ (m : M) (a : Fin n → A), (∃ i, a i = 1) ∧
    x = m ⊗ₜ[R] PiTensorProduct.tprod R a}

variable {R A M} in
/-- The normalised complex `C̄_*(A, M)`, the quotient by the degenerate chains.
See more: Costello, Topological conformal field theories and Calabi–Yau categories, §7.4,
unnumbered.
Catalogue: qt-def-normalised-reduced-hochschild-chain-complex. -/
abbrev HochschildChainComplex.Normalised (H : HochschildChainComplex R A M) :=
  H.Quotient (degenerateHochschildChains R A M)

end Algebra

namespace NonUnitalAlgebra

variable (R : Type u) [CommRing R] (I : Type u) [NonUnitalRing I] [Module R I]
  [IsScalarTower R I I] [SMulCommClass R I I]

/-- The chains of `I⁺ = Unitization R I` from the adjoined unit: the zero-chain `1` in degree 0.
See more: Costello, Topological conformal field theories and Calabi–Yau categories, §1.6, unnumbered.
Catalogue: qt-def-hochschild-homology-non-unital-augmented-version. -/
def hochschildUnitChains :
    ∀ n, Submodule R (Algebra.HochschildChains R (Unitization R I) (Unitization R I) n)
  | 0 => Submodule.span R {(1 : Unitization R I) ⊗ₜ[R] PiTensorProduct.tprod R Fin.elim0}
  | _ + 1 => ⊥

variable {R I} in
/-- `HH_n(I)` of a non-unital algebra: homology of `C_*(I⁺)` modulo the unit zero-chain.
See more: Costello, Topological conformal field theories and Calabi–Yau categories, §1.6, unnumbered.
Catalogue: qt-def-hochschild-homology-non-unital-augmented-version. -/
noncomputable def hochschildHomology
    {H : Algebra.HochschildChainComplex R (Unitization R I) (Unitization R I)}
    (Q : H.Quotient (hochschildUnitChains R I)) (n : ℕ) : ModuleCat.{u} R :=
  Q.complex.homology n

end NonUnitalAlgebra

namespace CategoryTheory.Linear

variable (R : Type w) [CommRing R] (C : Type u) [Category.{v} C] [Preadditive C] [Linear R C]

/-- A `k`-cochain: a multilinear `F(φ₁, …, φₖ) ∈ Hom(Y₀, Yₖ)` for composable `Y₀ → ⋯ → Yₖ`.
See more: Moore–Segal, D-branes and K-theory in 2D topological field theory, §3.3, eq. (3.14)-(3.15).
Catalogue: qt-def-hochschild-cohomology-2. -/
abbrev HochschildCochain (k : ℕ) : Type (max u v) :=
  ∀ Y : Fin (k + 1) → C,
    MultilinearMap R (fun j : Fin k => Y j.castSucc ⟶ Y j.succ) (Y 0 ⟶ Y (Fin.last k))

variable {R C}

/-- The value `F(φ₁, …, φₖ)` of a cochain on a composable string `X`.
See more: Moore–Segal, D-branes and K-theory in 2D topological field theory, §3.3, eq. (3.14)-(3.15).
Catalogue: qt-def-hochschild-cohomology-2. -/
def HochschildCochain.eval {k : ℕ} (F : HochschildCochain R C k) (X : ComposableArrows C k) :
    X.obj 0 ⟶ X.obj (Fin.last k) :=
  F X.obj fun j => X.map (homOfLE (Fin.castSucc_le_succ j))

/-- The coboundary `(dF)(φ₁, …, φₖ₊₁) = F(φ₂, …) ∘ φ₁ + ∑ᵢ (-1)^i F(…, φᵢ₊₁ ∘ φᵢ, …)`
`+ (-1)^{k+1} φₖ₊₁ ∘ F(φ₁, …, φₖ)`; the inner face `i` is `X` with `Yᵢ` deleted.
See more: Moore–Segal, D-branes and K-theory in 2D topological field theory, §3.3, eq. (3.14)-(3.15).
Catalogue: qt-def-hochschild-cohomology-2. -/
def hochschildCoboundary {k : ℕ} (F : HochschildCochain R C k) (X : ComposableArrows C (k + 1)) :
    X.obj 0 ⟶ X.obj (Fin.last (k + 1)) :=
  (X.map' 0 1 ≫ F.eval X.δ₀ : X.obj 0 ⟶ X.obj (Fin.last (k + 1))) +
    ∑ i : Fin k, (-1 : ℤ) ^ (i.val + 1) • (X.map (homOfLE (Fin.zero_le _)) ≫
      F.eval (X.whiskerLeft (Fin.succAboveOrderEmb i.succ.castSucc).monotone.functor) ≫
        X.map (homOfLE (Fin.le_last _))) +
    (-1 : ℤ) ^ (k + 1) • (F.eval X.δlast ≫ X.map' k (k + 1) : X.obj 0 ⟶ X.obj (Fin.last (k + 1)))

variable (R C) in
/-- The Hochschild cochain complex: `k`-cochains in degree `k`, `d = hochschildCoboundary`.
See more: Moore–Segal, D-branes and K-theory in 2D topological field theory, §3.3, eq. (3.14)-(3.15).
Catalogue: qt-def-hochschild-cohomology-2. -/
structure HochschildCochainComplex where
  /-- The underlying cochain complex of `R`-modules. -/
  complex : CochainComplex (ModuleCat.{max u v} R) ℕ
  /-- The identification of degree `k` with the `k`-cochains. -/
  iso : ∀ k, complex.X k ≅ ModuleCat.of R (HochschildCochain R C k)
  /-- On cochains the differential is `hochschildCoboundary`. -/
  d_apply : ∀ (k : ℕ) (F : HochschildCochain R C k) (X : ComposableArrows C (k + 1)),
    HochschildCochain.eval ((iso (k + 1)).hom.hom ((complex.d k (k + 1)).hom
      ((iso k).inv.hom F))) X = hochschildCoboundary F X

/-- The Hochschild cohomology `HH^n(B)` of an `R`-linear category.
See more: Moore–Segal, D-branes and K-theory in 2D topological field theory, §3.3, eq. (3.14)-(3.15).
Catalogue: qt-def-hochschild-cohomology-2. -/
noncomputable def HochschildCochainComplex.hochschildCohomology (H : HochschildCochainComplex R C)
    (n : ℕ) : ModuleCat.{max u v} R :=
  H.complex.homology n

variable (θ : ∀ Y : C, (Y ⟶ Y) →ₗ[R] R)

/-- A function `G` on composable `(k + 1)`-strings is cyclic for `θ` if
`G̃(φ₀, …, φₖ₊₁) = θ(G(φ₁, …, φₖ₊₁) ≫ φ₀)` satisfies `G̃(φₖ₊₁, φ₀, …, φₖ) = (-1)^{k+1} G̃(φ₀, …)`.
See more: Moore–Segal, D-branes and K-theory in 2D topological field theory, §3.3, p.31 (eq. 3.16).
Catalogue: qt-def-cyclic-cohomology. -/
def IsCyclicCochain {k : ℕ} (G : ∀ X : ComposableArrows C (k + 1), X.obj 0 ⟶ X.obj (Fin.last _)) :
    Prop :=
  ∀ (X : ComposableArrows C (k + 1)) (φ₀ : X.obj (Fin.last (k + 1)) ⟶ X.obj 0),
    θ (X.obj (Fin.last (k + 1))) (G (X.δlast.precomp φ₀) ≫ X.map' k (k + 1)) =
      (-1) ^ (k + 1) * θ (X.obj 0) (G X ≫ φ₀)

/-- Cyclic `k`-cochains: all in degree `0` (one morphism has trivial rotations), else cyclic.
See more: Moore–Segal, D-branes and K-theory in 2D topological field theory, §3.3, p.31 (eq. 3.16).
Catalogue: qt-def-cyclic-cohomology. -/
def IsCyclicHochschildCochain : ∀ {k : ℕ}, HochschildCochain R C k → Prop
  | 0, _ => True
  | _ + 1, F => IsCyclicCochain θ F.eval

/-- The cyclic subcomplex of `C^*(B)` for a Frobenius trace `θ` (symmetric, nondegenerate): a
complex with an injective chain map `ι` into `C^*(B)` whose image is the cyclic cochains.
See more: Moore–Segal, D-branes and K-theory in 2D topological field theory, §3.3, p.31 (eq. 3.16).
Catalogue: qt-def-cyclic-cohomology. -/
structure HochschildCochainComplex.CyclicSubcomplex (H : HochschildCochainComplex R C) where
  /-- `θ` is symmetric: `θ(f ≫ g) = θ(g ≫ f)`. -/
  trace_comp_comm : ∀ {X Y : C} (f : X ⟶ Y) (g : Y ⟶ X), θ X (f ≫ g) = θ Y (g ≫ f)
  /-- `θ` is nondegenerate: `f = 0` if `θ(f ≫ g) = 0` for every `g`. -/
  nondegenerate : ∀ {X Y : C} (f : X ⟶ Y), (∀ g : Y ⟶ X, θ X (f ≫ g) = 0) → f = 0
  /-- The underlying cochain complex of `R`-modules. -/
  complex : CochainComplex (ModuleCat.{max u v} R) ℕ
  /-- The inclusion into `C^*(B)`. -/
  ι : complex ⟶ H.complex
  /-- `ι` is injective in every degree. -/
  ι_injective : ∀ k, Function.Injective (ι.f k).hom
  /-- The image of `ι` in degree `k` is the cyclic `k`-cochains. -/
  mem_range_ι : ∀ (k : ℕ) (x : H.complex.X k),
    x ∈ LinearMap.range (ι.f k).hom ↔ IsCyclicHochschildCochain θ ((H.iso k).hom.hom x)

variable {θ} in
/-- The cyclic cohomology `HC^n(B)`.
See more: Moore–Segal, D-branes and K-theory in 2D topological field theory, §3.3, p.31 (eq. 3.16).
Catalogue: qt-def-cyclic-cohomology. -/
noncomputable def HochschildCochainComplex.CyclicSubcomplex.cyclicCohomology
    {H : HochschildCochainComplex R C} (Z : H.CyclicSubcomplex θ) (n : ℕ) :
    ModuleCat.{max u v} R :=
  Z.complex.homology n

end CategoryTheory.Linear
