import Canon.RingTheory.GradedAlgebra.Coalgebra
import Mathlib.Algebra.TrivSqZeroExt.Basic
import Mathlib.LinearAlgebra.FreeModule.Basic
import Mathlib.RingTheory.Coalgebra.Hom
import Mathlib.RingTheory.Finiteness.Defs

open TensorProduct Coalgebra

universe u v w

namespace GradedAlgebra

variable {R : Type u} [CommRing R] {H : Type v} [Ring H] [Algebra R H] [Coalgebra R H]
  (ℋ : ℕ → Submodule R H) [GradedAlgebra ℋ]

/-- A Hopf algebra in the standing category of May–Ponto §21.4: a connected, commutative and
cocommutative `ℕ`-graded bialgebra `H = ⨁ ℋ n` with the Koszul sign, each `ℋ n` free of finite
rank. The coproduct `ψ` preserves degree and is an algebra map into `ℋ ᵍ⊗[R] ℋ`, whose product is
`(a ⊗ b)(c ⊗ d) = (-1)^{|b||c|} ac ⊗ bd`. The counit is an algebra map, zero in positive degrees.
Original citation: May, Ponto, More Concise Algebraic Topology, Definition 21.4.6(i).
See more: May, Bialgebras and Hopf algebras, Ch. 2, Definition 4.6(i) and convention before it.
Catalogue: ht-def-universal-enveloping-hopf-algebra. -/
structure IsConnectedHopf : Prop where
  /-- Each `ℋ n` is a free `R`-module. -/
  free : ∀ n, Module.Free R (ℋ n)
  /-- Each `ℋ n` is finitely generated (finite type). -/
  finite : ∀ n, Module.Finite R (ℋ n)
  /-- Connected: `ℋ 0` is spanned by the unit. -/
  connected : ∀ a ∈ ℋ 0, ∃ r : R, algebraMap R H r = a
  /-- `ψ (ℋ n) ⊆ ⨁_{p+q=n} ℋ p ⊗ ℋ q`. -/
  comul_mem : ∀ n, ∀ a ∈ ℋ n, comul (R := R) a ∈ TensorProduct.grade ℋ ℋ n
  /-- The counit vanishes in positive degrees. -/
  counit_eq_zero : ∀ n, n ≠ 0 → ∀ a ∈ ℋ n, counit (R := R) a = 0
  /-- The counit is unital. -/
  counit_one : counit (R := R) (1 : H) = 1
  /-- The counit is multiplicative. -/
  counit_mul : ∀ a b : H, counit (R := R) (a * b) = counit (R := R) a * counit (R := R) b
  /-- The coproduct is unital. -/
  comul_one : comul (R := R) (1 : H) = 1 ⊗ₜ 1
  /-- The coproduct is multiplicative for the Koszul-signed product on `H ⊗ H`. -/
  comul_mul : ∀ a b : H, GradedTensorProduct.of R ℋ ℋ (comul (a * b)) =
    GradedTensorProduct.of R ℋ ℋ (comul a) * GradedTensorProduct.of R ℋ ℋ (comul b)
  /-- Graded commutativity, `φ γ = φ`. -/
  isGradedComm : IsGradedComm ℋ
  /-- Graded cocommutativity, `γ ψ = ψ`. -/
  isGradedCocomm : GradedCoalgebra.IsGradedCocomm ℋ

variable {C : Type w} [AddCommGroup C] [Module R C] [CoalgebraStruct R C] (𝒞 : ℕ → Submodule R C)

/-- `(H, i)` is a universal enveloping Hopf algebra `LC` of the graded coalgebra `C`: `H` is a
Hopf algebra, `i : C → H` is a morphism of coalgebras, and every morphism of coalgebras `f : C → B`
into a Hopf algebra factors as `f = f̃ ∘ i` through a unique morphism of Hopf algebras `f̃ : H → B`.
Original citation: May, Ponto, More Concise Algebraic Topology, Definition 21.4.6(i).
See more: May, Bialgebras and Hopf algebras (HopfAll notes), Ch. 2, Definition 4.6(i) and convention
before it.
Catalogue: ht-def-universal-enveloping-hopf-algebra. -/
def IsUniversalEnvelopingHopf (i : C →ₗc[R] H) : Prop :=
  IsConnectedHopf ℋ ∧ (∀ n, ∀ c ∈ 𝒞 n, i c ∈ ℋ n) ∧
  ∀ (B : Type v) [Ring B] [Algebra R B] [Coalgebra R B] (ℬ : ℕ → Submodule R B)
    [GradedAlgebra ℬ], IsConnectedHopf ℬ → ∀ f : C →ₗc[R] B, (∀ n, ∀ c ∈ 𝒞 n, f c ∈ ℬ n) →
    ∃! g : H →ₗc[R] B, (g 1 = 1 ∧ (∀ a b, g (a * b) = g a * g b) ∧ ∀ n, ∀ a ∈ ℋ n, g a ∈ ℬ n) ∧
      g.comp i = f

variable {A : Type w} [Ring A] [Algebra R A] (𝒜 : ℕ → Submodule R A)

/-- `(H, p)` is a universal covering Hopf algebra `MA` of the graded algebra `A`: `H` is a Hopf
algebra, `p : H → A` is a morphism of algebras, and every morphism of algebras `f : B → A` from a
Hopf algebra factors as `f = p ∘ f̃` through a unique morphism of Hopf algebras `f̃ : B → H`.
Original citation: May, Ponto, More Concise Algebraic Topology, Definition 21.4.6(ii).
See more: May, Bialgebras and Hopf algebras (HopfAll notes), Ch. 2, Definition 4.6(ii).
Catalogue: ht-def-universal-covering-hopf-algebra. -/
def IsUniversalCoveringHopf (p : H →ₐ[R] A) : Prop :=
  IsConnectedHopf ℋ ∧ (∀ n, ∀ a ∈ ℋ n, p a ∈ 𝒜 n) ∧
  ∀ (B : Type v) [Ring B] [Algebra R B] [Coalgebra R B] (ℬ : ℕ → Submodule R B)
    [GradedAlgebra ℬ], IsConnectedHopf ℬ → ∀ f : B →ₐ[R] A, (∀ n, ∀ b ∈ ℬ n, f b ∈ 𝒜 n) →
    ∃! g : B →ₗc[R] H, (g 1 = 1 ∧ (∀ a b, g (a * b) = g a * g b) ∧ ∀ n, ∀ b ∈ ℬ n, g b ∈ ℋ n) ∧
      ∀ b, p (g b) = f b

end GradedAlgebra

/-- The grading of `R ⊕ X` by `R` in degree `0` and `X_n` in degree `n`, for a graded module
`X = ⨁ 𝒳 n`; it grades both the trivial algebra and the trivial coalgebra on `R ⊕ X`.
Original citation: May, Ponto, More Concise Algebraic Topology, Definition 21.4.11.
See more: May, Bialgebras and Hopf algebras (HopfAll notes), Ch. 2, Definition 4.11.
Catalogue: ht-def-free-and-cofree-hopf-algebras-generated-by-a-positively-grad. -/
def TrivSqZeroExt.grading {R : Type u} {X : Type w} [CommRing R] [AddCommGroup X] [Module R X]
    (𝒳 : ℕ → Submodule R X) (n : ℕ) : Submodule R (TrivSqZeroExt R X) :=
  (if n = 0 then ⊤ else ⊥ : Submodule R R).prod (𝒳 n)

/-- `R ⊕ X` as a carrier for the trivial coalgebra structure (a synonym of `TrivSqZeroExt R X`).
Original citation: May, Ponto, More Concise Algebraic Topology, Definition 21.4.11.
See more: May, Bialgebras and Hopf algebras (HopfAll notes), Ch. 2, Definition 4.11.
Catalogue: ht-def-free-and-cofree-hopf-algebras-generated-by-a-positively-grad. -/
def TrivialCoalgebra (R : Type u) (X : Type w) : Type (max u w) := TrivSqZeroExt R X

namespace TrivialCoalgebra

variable (R : Type u) (X : Type w) [CommRing R] [AddCommGroup X] [Module R X]

/-- The additive group of `R ⊕ X`.
Original citation: May, Ponto, More Concise Algebraic Topology, Definition 21.4.11.
See more: May, Bialgebras and Hopf algebras (HopfAll notes), Ch. 2, Definition 4.11.
Catalogue: ht-def-free-and-cofree-hopf-algebras-generated-by-a-positively-grad. -/
instance : AddCommGroup (TrivialCoalgebra R X) := inferInstanceAs (AddCommGroup (R × X))

/-- The `R`-module `R ⊕ X`.
Original citation: May, Ponto, More Concise Algebraic Topology, Definition 21.4.11.
See more: May, Bialgebras and Hopf algebras (HopfAll notes), Ch. 2, Definition 4.11.
Catalogue: ht-def-free-and-cofree-hopf-algebras-generated-by-a-positively-grad. -/
instance : Module R (TrivialCoalgebra R X) := inferInstanceAs (Module R (R × X))

/-- The trivial coalgebra structure on `R ⊕ X`: `Δ(r, x) = r (1 ⊗ 1) + (x ⊗ 1 + 1 ⊗ x)` and
`ε(r, x) = r`, with `1 = (1, 0)`. Every element of `X` is primitive and `1` is group-like.
Original citation: May, Ponto, More Concise Algebraic Topology, Definition 21.4.11.
See more: May, Bialgebras and Hopf algebras (HopfAll notes), Ch. 2, Definition 4.11.
Catalogue: ht-def-free-and-cofree-hopf-algebras-generated-by-a-positively-grad. -/
instance : CoalgebraStruct R (TrivialCoalgebra R X) where
  comul :=
    let e : TrivialCoalgebra R X := (1, 0)
    let fst : TrivialCoalgebra R X →ₗ[R] R := LinearMap.fst R R X
    let inr : TrivialCoalgebra R X →ₗ[R] TrivialCoalgebra R X :=
      LinearMap.inr R R X ∘ₗ LinearMap.snd R R X
    fst.smulRight (e ⊗ₜ[R] e) + ((TensorProduct.mk R _ _).flip e + TensorProduct.mk R _ _ e) ∘ₗ inr
  counit :=
    let fst : TrivialCoalgebra R X →ₗ[R] R := LinearMap.fst R R X
    fst

end TrivialCoalgebra

namespace GradedAlgebra

variable {R : Type u} [CommRing R] {H : Type v} [Ring H] [Algebra R H] [Coalgebra R H]
  (ℋ : ℕ → Submodule R H) [GradedAlgebra ℋ] {X : Type w} [AddCommGroup X] [Module R X]
  (𝒳 : ℕ → Submodule R X)

/-- `(H, i)` is the free Hopf algebra `LX = L(R ⊕ X)` on the graded module `X`: a universal
enveloping Hopf algebra of `R ⊕ X` with the trivial coalgebra structure (`X` primitive).
Original citation: May, Ponto, More Concise Algebraic Topology, Definition 21.4.11.
See more: May, Bialgebras and Hopf algebras (HopfAll notes), Ch. 2, Definition 4.11.
Catalogue: ht-def-free-and-cofree-hopf-algebras-generated-by-a-positively-grad. -/
def IsFreeHopfOn (i : TrivialCoalgebra R X →ₗc[R] H) : Prop :=
  let 𝒞 : ℕ → Submodule R (TrivialCoalgebra R X) := TrivSqZeroExt.grading 𝒳
  IsUniversalEnvelopingHopf ℋ 𝒞 i

variable [Module Rᵐᵒᵖ X] [IsCentralScalar R X]

/-- `(H, p)` is the cofree Hopf algebra `MX = M(R ⊕ X)` on the graded module `X`: a universal
covering Hopf algebra of `R ⊕ X` with the trivial algebra structure (`X · X = 0`).
Original citation: May, Ponto, More Concise Algebraic Topology, Definition 21.4.11.
See more: May, Bialgebras and Hopf algebras (HopfAll notes), Ch. 2, Definition 4.11.
Catalogue: ht-def-free-and-cofree-hopf-algebras-generated-by-a-positively-grad. -/
def IsCofreeHopfOn (p : H →ₐ[R] TrivSqZeroExt R X) : Prop :=
  IsUniversalCoveringHopf ℋ (TrivSqZeroExt.grading 𝒳) p

variable {M L LM ML : Type v} [Ring M] [Algebra R M] [Coalgebra R M] [Ring L] [Algebra R L]
  [Coalgebra R L] [Ring LM] [Algebra R LM] [Coalgebra R LM] [Ring ML] [Algebra R ML]
  [Coalgebra R ML] (ℳ : ℕ → Submodule R M) [GradedAlgebra ℳ] (ℒ : ℕ → Submodule R L)
  [GradedAlgebra ℒ] (𝒮 : ℕ → Submodule R LM) [GradedAlgebra 𝒮] (𝒯 : ℕ → Submodule R ML)
  [GradedAlgebra 𝒯]

/-- `l` is the comparison morphism `λ : LMX → MLX` of a positively graded module `X`, where the
four Hopf algebras are given by their universal maps: `p_X : MX → R ⊕ X` is the cofree Hopf algebra
on `X`, `i_X : R ⊕ X → LX` the free one, `i : MX → LMX` the universal enveloping Hopf algebra of
the coalgebra `MX`, and `p : MLX → LX` the universal covering Hopf algebra of the algebra `LX`.
The composite `μ = p ∘ λ` is the unique morphism of algebras `LMX → LX` that extends `i_X ∘ p_X`,
and `λ` is the morphism of Hopf algebras that the universal property of `p` assigns to `μ`.  The
source describes `λ` in a second way, by the coalgebra map `ν = λ ∘ i` that covers `i_X ∘ p_X`.
Original citation: May, Ponto, More Concise Algebraic Topology, Definition 21.4.11.
See more: May, Bialgebras and Hopf algebras, Ch. 2, Definition 4.11.
Catalogue: ht-con-comparison-morphism-between-the-free-on-cofree-and-cofree-on. -/
structure IsFreeCofreeComparison (pX : M →ₐ[R] TrivSqZeroExt R X)
    (iX : TrivialCoalgebra R X →ₗc[R] L) (i : M →ₗc[R] LM) (p : ML →ₐ[R] L)
    (l : LM →ₗc[R] ML) : Prop where
  /-- `X` is positively graded. -/
  eq_bot : 𝒳 0 = ⊥
  /-- `p_X : MX → R ⊕ X` is the cofree Hopf algebra on `X`. -/
  isCofreeHopfOn : IsCofreeHopfOn ℳ 𝒳 pX
  /-- `i_X : R ⊕ X → LX` is the free Hopf algebra on `X`. -/
  isFreeHopfOn : IsFreeHopfOn ℒ 𝒳 iX
  /-- `i : MX → LMX` is the universal enveloping Hopf algebra of `MX`. -/
  isUniversalEnvelopingHopf : IsUniversalEnvelopingHopf 𝒮 ℳ i
  /-- `p : MLX → LX` is the universal covering Hopf algebra of `LX`. -/
  isUniversalCoveringHopf : IsUniversalCoveringHopf 𝒯 ℒ p
  /-- `λ` is unital. -/
  map_one : l 1 = 1
  /-- `λ` is multiplicative. -/
  map_mul : ∀ a b, l (a * b) = l a * l b
  /-- `λ` preserves degrees. -/
  map_mem : ∀ n, ∀ a ∈ 𝒮 n, l a ∈ 𝒯 n
  /-- `p ∘ λ` extends `i_X ∘ p_X`. -/
  comp_eq : ∀ m, p (l (i m)) = iX (pX m)
  /-- `p ∘ λ` is the only morphism of algebras that extends `i_X ∘ p_X`. -/
  unique : ∀ μ : LM →ₐ[R] L, (∀ n, ∀ a ∈ 𝒮 n, μ a ∈ ℒ n) → (∀ m, μ (i m) = iX (pX m)) →
    ∀ a, μ a = p (l a)

end GradedAlgebra
