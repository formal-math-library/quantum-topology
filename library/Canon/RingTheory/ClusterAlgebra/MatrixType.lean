import Canon.Cluster.CartanCounterpart
import Canon.RingTheory.ClusterAlgebra.FiniteType
import Canon.RingTheory.ClusterAlgebra.Geometric
import Mathlib.Combinatorics.Quiver.Basic
import Mathlib.Data.Matrix.Block
import Mathlib.LinearAlgebra.Matrix.Cartan
import Mathlib.Logic.Equiv.Fin.Rotate


noncomputable section

universe w

open Matrix

namespace CartanMatrix

inductive ClusterDynkinType : Type
  | A (n : ℕ) (h : 1 ≤ n)
  | B (n : ℕ) (h : 2 ≤ n)
  | C (n : ℕ) (h : 3 ≤ n)
  | D (n : ℕ) (h : 4 ≤ n)
  | E₆
  | E₇
  | E₈
  | F₄
  | G₂

def ClusterDynkinType.cartanMatrix : ClusterDynkinType → Σ n, Matrix (Fin n) (Fin n) ℤ
  | .A n _ => ⟨n, CartanMatrix.A n⟩
  | .B n _ => ⟨n, CartanMatrix.C n⟩
  | .C n _ => ⟨n, CartanMatrix.B n⟩
  | .D n _ => ⟨n, CartanMatrix.D n⟩
  | .E₆ => ⟨6, CartanMatrix.E₆⟩
  | .E₇ => ⟨7, CartanMatrix.E₇⟩
  | .E₈ => ⟨8, CartanMatrix.E₈⟩
  | .F₄ => ⟨4, CartanMatrix.F₄⟩
  | .G₂ => ⟨2, CartanMatrix.G₂⟩

end CartanMatrix

namespace Matrix

variable {I : Type*}

def IsSignSkewSymmetric (B : Matrix I I ℤ) : Prop :=
  ∀ i j, (B i j = 0 ∧ B j i = 0) ∨ B i j * B j i < 0

def IsCyclical (B : Matrix (Fin 3) (Fin 3) ℤ) : Prop :=
  ∃ s : ℤ, (s = 1 ∨ s = -1) ∧ ∀ i j, (B i j).sign = s * !![0, 1, -1; -1, 0, 1; 1, -1, 0] i j

def IsBiased (B : Matrix (Fin 3) (Fin 3) ℤ) (i : Fin 3) : Prop :=
  let c : Fin 3 → ℤ := fun k => |B (k + 1) (k + 2) * B (k + 2) (k + 1)|
  let r := |B 0 1 * B 1 2 * B 2 0|
  c i < r ∧ r ≤ 2 * c i ∧ ∀ j ≠ i, 2 * c j ≤ r ∧ 6 ≤ c j

def IsOfCartanType [DecidableEq I] (B : Matrix I I ℤ) (T : List CartanMatrix.ClusterDynkinType) :
    Prop :=
  B.IsSignSkewSymmetric ∧ ∃ e : I ≃ Σ k : Fin T.length, Fin (T.get k).cartanMatrix.1,
    reindex e e B.cartanCounterpart = blockDiagonal' fun k => (T.get k).cartanMatrix.2

def IsAcyclicAffine [Fintype I] [DecidableEq I] (B : Matrix I I ℤ) : Prop :=
  B.IsSignSkewSymmetric ∧ B.IsAcyclicByPermutation ∧ Nonempty I ∧
    (∀ S : Set I, (∀ i ∈ S, ∀ j ∉ S, B.cartanCounterpart i j = 0) → S = ∅ ∨ S = Set.univ) ∧
    ∃ u : I → ℤ, (∀ i, 0 < u i) ∧ B.cartanCounterpart *ᵥ u = 0

def cycleExchangeMatrix {n : ℕ} (s : Fin n → ℤ) : Matrix (Fin n) (Fin n) ℤ :=
  of fun i j => ∑ k, s k *
    ((if i = k ∧ j = finRotate n k then 1 else 0) - if i = finRotate n k ∧ j = k then 1 else 0)

def IsAffineACycle (B : Matrix I I ℤ) (n₁ n₂ : ℕ) : Prop :=
  0 < n₂ ∧ n₂ ≤ n₁ ∧ ∃ (e : I ≃ Fin (n₁ + n₂)) (s : Fin (n₁ + n₂) → ℤ), (∀ k, s k = 1 ∨ s k = -1) ∧
    (Finset.univ.filter fun k => s k = 1).card = n₁ ∧ reindex e e B = cycleExchangeMatrix s

end Matrix

def Quiver.exchangeMatrix (V : Type*) [Quiver.{w} V] [∀ p q : V, Fintype (p ⟶ q)] :
    Matrix V V ℤ :=
  of fun p q => (Fintype.card (p ⟶ q) : ℤ) - Fintype.card (q ⟶ p)

namespace ClusterAlgebra

namespace ExchangePattern

variable {P I : Type*} [CommGroup P] [IsDomain (MonoidAlgebra ℤ P)] [DecidableEq I]

def IsOfClusterType (M : ExchangePattern P I) (T : List CartanMatrix.ClusterDynkinType) : Prop :=
  ∃ t, (M.exchangeMatrix t).IsOfCartanType T

def IsOfAffineType [Fintype I] (M : ExchangePattern P I) : Prop :=
  ∃ t, (M.exchangeMatrix t).IsAcyclicAffine

def IsOfAffineTypeA (M : ExchangePattern P I) (n₁ n₂ : ℕ) : Prop :=
  ∃ t, (M.exchangeMatrix t).IsAffineACycle n₁ n₂

end ExchangePattern

variable {F : Type*} [Field F]

def IsRankTwoXRecursion (b c : ℕ) (x : ℤ → F) : Prop :=
  (∀ m, x m ≠ 0) ∧ ∀ m, x (m - 1) * x (m + 1) = (1 + x m) ^ (if Even m then b else c)

def rankTwoXAux (b c : ℕ) (x₁ x₂ : F) : ℕ → F × F
  | 0 => (x₁, x₂)
  | n + 1 => let p := rankTwoXAux b c x₁ x₂ n
    (p.2, (1 + p.2) ^ (if n % 2 = 0 then b else c) / p.1)

def rankTwoXSequence (b c : ℕ) (x₁ x₂ : F) (m : ℤ) : F :=
  if 1 ≤ m then (rankTwoXAux b c x₁ x₂ (m - 1).toNat).1 else (rankTwoXAux c b x₂ x₁ (2 - m).toNat).1

def IsQuantumRankTwoXRecursion {K R : Type*} [CommRing K] [Ring R] [Algebra K R] (q : Kˣ) (c : ℕ)
    (X : ℤ → R) : Prop :=
  (∀ m, IsUnit (X m)) ∧
    (∀ m, ((q ^ (-(c : ℤ)) : Kˣ) : K) • (X m * X (m + 1)) =
      ((q ^ (c : ℤ) : Kˣ) : K) • (X (m + 1) * X m)) ∧
    ∀ m, X (m - 1) * X (m + 1) = if Even m then 1 + (q : K) ^ c • X m
      else ((List.range c).map fun k => 1 + (q : K) ^ (2 * k + 1) • X m).prod

end ClusterAlgebra
