import Canon.GoldmanTuraev.Completion
import Mathlib.Data.Finset.NatAntidiagonal
import Mathlib.LinearAlgebra.TensorProduct.Associator
import Mathlib.RingTheory.TensorProduct.Basic

/-!
# Complete Hopf algebras

A complete Hopf algebra is a Hopf algebra object among complete filtered modules: its
comultiplication takes values in the completed tensor square, and the laws of a Hopf algebra hold
to every order.

## Main definitions

* `StatementNotions.CompleteHopfAlgebra F F₂ l r Δ`: the structures of a complete Hopf algebra with
  filtration `F` and comultiplication `Δ`, where `F₂`, `l` and `r` are the filtration of the
  completed tensor square and the inclusions of its factors.
* `StatementNotions.CompleteHopfAlgebra.IsIso H H' φ`: the map `φ` is an isomorphism of complete Hopf
  algebras.
-/

open GoldmanTuraev
open scoped TensorProduct

noncomputable section

namespace StatementNotions

/-- The filtration of `M ⊗ N` by the sums of the `F i ⊗ G j` with `i + j = m`. -/
def tensorFiltration {k M N : Type*} [CommRing k] [AddCommGroup M] [Module k M] [AddCommGroup N]
    [Module k N] (F : ℕ → Submodule k M) (G : ℕ → Submodule k N) (m : ℕ) :
    Submodule k (M ⊗[k] N) :=
  ⨆ q ∈ Finset.antidiagonal m, Submodule.map₂ (TensorProduct.mk k M N) (F q.1) (G q.2)

variable {k A A₂ : Type*} [CommRing k] [Ring A] [Algebra k A] [Ring A₂] [Algebra k A₂]

/-- The linear map `x ⊗ y ↦ l x * r y`. -/
def tensorLift (l r : A →ₐ[k] A₂) : A ⊗[k] A →ₗ[k] A₂ :=
  LinearMap.mul' k A₂ ∘ₗ TensorProduct.map l.toLinearMap r.toLinearMap

/-- The algebra `A` with the filtration `F` and the comultiplication `Δ` is a **complete Hopf
algebra**: a Hopf algebra object among complete filtered modules, for the completed tensor product.
The structure consists of the counit and the antipode, which are unique.

The completed tensor square of `A` is an algebra `A₂` with a filtration `F₂` and the inclusions
`l x = x ⊗ 1` and `r x = 1 ⊗ x` of the factors, whose images commute; so `x ⊗ y` is `l x * r y`.
A law that applies a map to one factor of `Δ x` holds if it holds to every order `m`, and to order
`m` it is read on any `t` in `A ⊗ A` that agrees with `Δ x` to order `m`.

See more: massuyeau-formal-descriptions-turaev p.12
Convention: the completed tensor square is any model of it, an algebra in which `A ⊗ A` has the completion as a filtered module. -/
structure CompleteHopfAlgebra (F : ℕ → Submodule k A) (F₂ : ℕ → Submodule k A₂)
    (l r Δ : A →ₐ[k] A₂) where
  /-- The counit, a homomorphism of algebras. -/
  counit : A →ₐ[k] k
  /-- The antipode, a linear map. -/
  antipode : A →ₗ[k] A
  /-- The filtration begins with the whole algebra. -/
  filtration_zero : F 0 = ⊤
  /-- The filtration decreases. -/
  antitone : Antitone F
  /-- The multiplication respects the filtration. -/
  mul_mem : ∀ {i j x y}, x ∈ F i → y ∈ F j → x * y ∈ F (i + j)
  /-- The algebra is complete: it is the inverse limit of its quotients by the `F m`. -/
  complete : Function.Bijective (filtrationCompletion.of F)
  /-- The factors of the completed tensor square commute. -/
  commute : ∀ x y, l x * r y = r y * l x
  /-- The multiplication of the completed tensor square respects its filtration. -/
  square_mul_mem : ∀ {i j x y}, x ∈ F₂ i → y ∈ F₂ j → x * y ∈ F₂ (i + j)
  /-- The completed tensor square is the completion of the tensor square. -/
  square : ∃ e : A₂ ≃ₗ[k] filtrationCompletion (tensorFiltration F F),
    (∀ t, e (tensorLift l r t) = filtrationCompletion.of _ t) ∧
      ∀ m, (F₂ m).map e.toLinearMap = filtrationCompletion.filtration _ m
  /-- The comultiplication respects the filtrations. -/
  comul_mem : ∀ {m x}, x ∈ F m → Δ x ∈ F₂ m
  /-- The counit respects the filtrations, that of `k` being `k`, `0`, `0`, …. -/
  counit_eq_zero : ∀ {x}, x ∈ F 1 → counit x = 0
  /-- The antipode respects the filtration. -/
  antipode_mem : ∀ {m x}, x ∈ F m → antipode x ∈ F m
  /-- The comultiplication is coassociative: if `t` agrees with `Δ x` and `s`, in `A ⊗ (A ⊗ A)`,
  agrees with `(id ⊗ Δ) t`, then `s` agrees with `(Δ ⊗ id) t`. -/
  coassoc : ∀ m x t s, Δ x - tensorLift l r t ∈ F₂ m →
    Δ.toLinearMap.lTensor A t - (tensorLift l r).lTensor A s ∈ tensorFiltration F F₂ m →
    Δ.toLinearMap.rTensor A t - (tensorLift l r).rTensor A ((TensorProduct.assoc k A A A).symm s) ∈
      tensorFiltration F₂ F m
  /-- The left law of the counit, `(ε ⊗ id) (Δ x) = x`. -/
  counit_left : ∀ m x t, Δ x - tensorLift l r t ∈ F₂ m →
    TensorProduct.lid k A (counit.toLinearMap.rTensor A t) - x ∈ F m
  /-- The right law of the counit, `(id ⊗ ε) (Δ x) = x`. -/
  counit_right : ∀ m x t, Δ x - tensorLift l r t ∈ F₂ m →
    TensorProduct.rid k A (counit.toLinearMap.lTensor A t) - x ∈ F m
  /-- The left law of the antipode: the product of the factors of `(S ⊗ id) (Δ x)` is `ε x`. -/
  antipode_left : ∀ m x t, Δ x - tensorLift l r t ∈ F₂ m →
    LinearMap.mul' k A (antipode.rTensor A t) - algebraMap k A (counit x) ∈ F m
  /-- The right law of the antipode: the product of the factors of `(id ⊗ S) (Δ x)` is `ε x`. -/
  antipode_right : ∀ m x t, Δ x - tensorLift l r t ∈ F₂ m →
    LinearMap.mul' k A (antipode.lTensor A t) - algebraMap k A (counit x) ∈ F m

variable {B B₂ : Type*} [Ring B] [Algebra k B] [Ring B₂] [Algebra k B₂]
  {F : ℕ → Submodule k A} {F₂ : ℕ → Submodule k A₂} {l r Δ : A →ₐ[k] A₂}
  {G : ℕ → Submodule k B} {G₂ : ℕ → Submodule k B₂} {l' r' Δ' : B →ₐ[k] B₂}

/-- The homomorphism of algebras `φ` is an **isomorphism of complete Hopf algebras**: it is
bijective, carries the filtration onto the filtration, and is compatible with the counits, the
antipodes and the comultiplications.  For the comultiplications this means that there is an
isomorphism `ψ` of the completed tensor squares, as filtered algebras, which is `φ` on both factors
and carries the one comultiplication to the other.

See more: standard textbooks -/
def CompleteHopfAlgebra.IsIso (H : CompleteHopfAlgebra F F₂ l r Δ)
    (H' : CompleteHopfAlgebra G G₂ l' r' Δ') (φ : A →ₐ[k] B) : Prop :=
  Function.Bijective φ ∧ (∀ m, (F m).map φ.toLinearMap = G m) ∧ H'.counit.comp φ = H.counit ∧
    (∀ x, φ (H.antipode x) = H'.antipode (φ x)) ∧
    ∃ ψ : A₂ →ₐ[k] B₂, Function.Bijective ψ ∧ (∀ m, (F₂ m).map ψ.toLinearMap = G₂ m) ∧
      ψ.comp l = l'.comp φ ∧ ψ.comp r = r'.comp φ ∧ ψ.comp Δ = Δ'.comp φ

end StatementNotions
