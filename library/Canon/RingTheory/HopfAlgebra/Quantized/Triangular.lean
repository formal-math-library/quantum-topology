import Canon.RingTheory.HopfAlgebra.Quantized.Basic
import Canon.RingTheory.HopfAlgebra.Quasitriangular.Basic
import Canon.RingTheory.HopfAlgebra.Topological.Quasitriangular
import Mathlib.Algebra.FreeAlgebra
import Mathlib.Algebra.MvPolynomial.Basic
import Mathlib.Algebra.Polynomial.Degree.Defs
import Mathlib.Algebra.RingQuot


open TensorProduct CompletedTensorProduct
universe u v w

noncomputable section

variable (k : Type u) [CommRing k] {Λ : Type v} {n : Type w} [Fintype n] [DecidableEq n]

def frtRel (R : Λ → Λ → Matrix (n × n) (n × n) k) :
    FreeAlgebra k (Λ × n × n) → FreeAlgebra k (Λ × n × n) → Prop :=
  fun x y => ∃ (l m : Λ) (α β : n × n),
    x = ∑ γ : n × n, R l m α γ • (FreeAlgebra.ι k (l, γ.1, β.1) * FreeAlgebra.ι k (m, γ.2, β.2)) ∧
    y = ∑ γ : n × n, R l m γ β • (FreeAlgebra.ι k (m, α.2, γ.2) * FreeAlgebra.ι k (l, α.1, γ.1))

abbrev FRTAlgebra (R : Λ → Λ → Matrix (n × n) (n × n) k) := RingQuot (frtRel k R)

variable {k} in
def FRTAlgebra.gen (R : Λ → Λ → Matrix (n × n) (n × n) k) (l : Λ) (i j : n) : FRTAlgebra k R :=
  RingQuot.mkAlgHom k (frtRel k R) (FreeAlgebra.ι k (l, i, j))

variable {k} in
def FRTAlgebra.freeComul (R : Λ → Λ → Matrix (n × n) (n × n) k) :
    FreeAlgebra k (Λ × n × n) →ₐ[k] FRTAlgebra k R ⊗[k] FRTAlgebra k R :=
  FreeAlgebra.lift k fun p => ∑ c : n, FRTAlgebra.gen R p.1 p.2.1 c ⊗ₜ FRTAlgebra.gen R p.1 c p.2.2

def yangianGen (i j : n) : ℕ → FreeAlgebra k (n × n × ℕ)
  | 0 => if i = j then 1 else 0
  | m + 1 => FreeAlgebra.ι k (i, j, m)

def yangianKernel (P : Polynomial (Matrix (n × n) (n × n) k)) :
    Matrix (n × n) (n × n) (MvPolynomial (Fin 2) k) :=
  fun α β => ∑ m ∈ Finset.range (P.natDegree + 1), MvPolynomial.C (P.coeff m α β) *
    (MvPolynomial.X 0 - MvPolynomial.X 1) ^ m *
      (MvPolynomial.X 0 * MvPolynomial.X 1) ^ (P.natDegree - m)

def yangianRel (P : Polynomial (Matrix (n × n) (n × n) k)) :
    FreeAlgebra k (n × n × ℕ) → FreeAlgebra k (n × n × ℕ) → Prop :=
  fun x y => ∃ (α β : n × n) (a b : ℕ),
    x = ∑ p ∈ Finset.range (a + 1), ∑ q ∈ Finset.range (b + 1), ∑ γ : n × n,
      MvPolynomial.coeff (Finsupp.single 0 p + Finsupp.single 1 q) (yangianKernel k P γ β) •
        (yangianGen k α.1 γ.1 (a - p) * yangianGen k α.2 γ.2 (b - q)) ∧
    y = ∑ p ∈ Finset.range (a + 1), ∑ q ∈ Finset.range (b + 1), ∑ γ : n × n,
      MvPolynomial.coeff (Finsupp.single 0 p + Finsupp.single 1 q) (yangianKernel k P α γ) •
        (yangianGen k γ.2 β.2 (b - q) * yangianGen k γ.1 β.1 (a - p))

abbrev YangianRTTAlgebra (P : Polynomial (Matrix (n × n) (n × n) k)) := RingQuot (yangianRel k P)

variable {k} in
def YangianRTTAlgebra.gen (P : Polynomial (Matrix (n × n) (n × n) k)) (i j : n) (m : ℕ) :
    YangianRTTAlgebra k P :=
  RingQuot.mkAlgHom k (yangianRel k P) (FreeAlgebra.ι k (i, j, m))

variable {k} in
def YangianRTTAlgebra.freeComul (P : Polynomial (Matrix (n × n) (n × n) k)) :
    FreeAlgebra k (n × n × ℕ) →ₐ[k] YangianRTTAlgebra k P ⊗[k] YangianRTTAlgebra k P :=
  FreeAlgebra.lift k fun g => ∑ c : n, ∑ p ∈ Finset.range (g.2.2 + 2),
    RingQuot.mkAlgHom k _ (yangianGen k g.1 c p) ⊗ₜ
      RingQuot.mkAlgHom k _ (yangianGen k c g.2.1 (g.2.2 + 1 - p))
