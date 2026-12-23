import Canon.RingTheory.HopfAlgebra.Weak.Basic
import Mathlib.Algebra.Category.AlgCat.Basic
import Mathlib.LinearAlgebra.Quotient.Defs

universe u v

open Coalgebra TensorProduct

namespace WeakHopfAlgebra

section Block
variable (R : Type u) {A : Type v} [CommSemiring R] [Semiring A] [WeakHopfAlgebra R A]

/-- The block `A_{ij}` of ENO §5.4 for `π = π_i`, `π' = π_j` (primitive idempotents of
`A*_s ∩ Z(A*)`): the range of `h ↦ π(h₁) h₂ π'(S(h₃))`, the transpose of `φ ↦ π φ S(π')` on `A*`,
so that `A_{ij}` is the summand of `A` dual to `A*_{ij} = π_i A* S(π_j)`.
See more: eno-fusion-categories, §5.4, prose (p. 19).
Catalogue: qt-con-block-decomposition-a-ij-of-a-connected-weak-hopf-algebra. -/
noncomputable def block (π π' : Module.Dual R A) : Submodule R A :=
  LinearMap.range ((TensorProduct.lid R A).toLinearMap ∘ₗ π.rTensor A ∘ₗ comul ∘ₗ
    (TensorProduct.rid R A).toLinearMap ∘ₗ (π' ∘ₗ antipode R).lTensor A ∘ₗ comul)

end Block

section RMatrix
variable (R : Type u) (A : Type v) [CommSemiring R] [Semiring A] [WeakHopfAlgebra R A]

/-- A quasitriangular structure on a weak Hopf algebra: an R-matrix `R ∈ Δᵒᵖ(1)(A ⊗ A)Δ(1)` with
`Δᵒᵖ(h) R = R Δ(h)`, `(id ⊗ Δ)R = R₁₃R₁₂`, `(Δ ⊗ id)R = R₁₃R₂₃`, and `R̄ ∈ Δ(1)(A ⊗ A)Δᵒᵖ(1)` with
`R R̄ = Δᵒᵖ(1)`, `R̄ R = Δ(1)`; `c(v ⊗ w) = τ(R(v ⊗ w))` is then a braiding on `Rep(A)`.
See more: eno-fusion-categories, §5.11, unnumbered (p. 22).
Catalogue: qt-def-quasitriangular-weak-hopf-algebra. -/
structure RMatrix where
  /-- The R-matrix `R = R⁽¹⁾ ⊗ R⁽²⁾`. -/
  r : A ⊗[R] A
  /-- The inverse `R̄` of `R` between the corners `Δ(1)(A ⊗ A)Δᵒᵖ(1)` and `Δᵒᵖ(1)(A ⊗ A)Δ(1)`. -/
  rBar : A ⊗[R] A
  comm_comul_one_mul : TensorProduct.comm R A A (comul (1 : A)) * r = r
  mul_comul_one : r * comul (1 : A) = r
  comul_one_mul_rBar : comul (1 : A) * rBar = rBar
  rBar_mul_comm_comul_one : rBar * TensorProduct.comm R A A (comul (1 : A)) = rBar
  mul_rBar : r * rBar = TensorProduct.comm R A A (comul (1 : A))
  rBar_mul : rBar * r = comul (1 : A)
  comm_comul_mul (h : A) : TensorProduct.comm R A A (comul h) * r = r * comul h
  lTensor_comul : (comul (R := R) (A := A)).lTensor A r =
    (TensorProduct.mk R A A 1).lTensor A r * TensorProduct.assoc R A A A (r ⊗ₜ[R] (1 : A))
  rTensor_comul : TensorProduct.assoc R A A A ((comul (R := R) (A := A)).rTensor A r) =
    (TensorProduct.mk R A A 1).lTensor A r * ((1 : A) ⊗ₜ[R] r)

variable {R A}

/-- The Drinfeld element `u = S(R⁽²⁾) R⁽¹⁾` of a quasitriangular weak Hopf algebra.
See more: eno-fusion-categories, p. 23, prose.
Catalogue: qt-con-drinfeld-element. -/
noncomputable def RMatrix.drinfeldElement (ρ : RMatrix R A) : A :=
  LinearMap.mul' R A (TensorProduct.map (antipode R) LinearMap.id (TensorProduct.comm R A A ρ.r))

/-- `ν` is a ribbon element of `(A, R)`: an invertible central element with `S(ν) = ν` and
`Δ(ν) = R₂₁ R (ν ⊗ ν)`. Invertibility is imposed as in [NTV, §7] (without it `ν = 0` qualifies).
See more: eno-fusion-categories, p. 23, prose.
Catalogue: qt-def-ribbon-element-2. -/
def RMatrix.IsRibbonElement (ρ : RMatrix R A) (ν : A) : Prop :=
  IsUnit ν ∧ ν ∈ Subalgebra.center R A ∧ antipode R ν = ν ∧
    comul ν = TensorProduct.comm R A A ρ.r * ρ.r * (ν ⊗ₜ[R] ν)

end RMatrix

section CoHochschild
variable (R : Type u) (A : Type v) [CommRing R] [Ring A] [WeakHopfAlgebra R A]

/-- The tensor power `A^{⊗(n+1)}`, right-nested: `tensorPow 0 = A`,
`tensorPow (n+1) = tensorPow n ⊗ A`.
See more: eno-fusion-categories, §6.1, equations (29)-(30) (p. 24).
Catalogue: qt-con-the-co-hochschild-complex-c-a-b-of-a-weak-hopf-algebra-pair. -/
abbrev tensorPow (n : ℕ) : AlgCat.{v} R :=
  Nat.rec (AlgCat.of R A) (fun _ T => AlgCat.of R (T ⊗[R] A)) n

/-- The iterated comultiplication `Δ_{n+1} : A → A^{⊗(n+1)}`, `Δ₁ = id`,
`Δ_{n+2} = (Δ_{n+1} ⊗ id)Δ`.
See more: eno-fusion-categories, §6.1, equations (29)-(30) (p. 24).
Catalogue: qt-con-the-co-hochschild-complex-c-a-b-of-a-weak-hopf-algebra-pair. -/
noncomputable def iteratedComul : (n : ℕ) → A →ₗ[R] tensorPow R A n
  | 0 => LinearMap.id
  | n + 1 => (iteratedComul n).rTensor A ∘ₗ comul

/-- The adjoint action `Ad(h) f = Δ_{n+1}(h₁) f Δ_{n+1}(S(h₂))` on `A^{⊗(n+1)}`.
See more: eno-fusion-categories, §6.1, equations (29)-(30) (p. 24).
Catalogue: qt-con-the-co-hochschild-complex-c-a-b-of-a-weak-hopf-algebra-pair. -/
noncomputable def adjointAction (n : ℕ) : A →ₗ[R] tensorPow R A n →ₗ[R] tensorPow R A n :=
  TensorProduct.lift ((LinearMap.llcomp R (tensorPow R A n) (tensorPow R A n)
    (tensorPow R A n)).compl₁₂ (LinearMap.mul R (tensorPow R A n) ∘ₗ iteratedComul R A n)
      ((LinearMap.mul R (tensorPow R A n)).flip ∘ₗ iteratedComul R A n ∘ₗ antipode R)) ∘ₗ comul

/-- The cofaces `A^{⊗(n+1)} → A^{⊗(n+2)}`: `j = 0` is `f ↦ 1 ⊗ f`, `1 ≤ j ≤ n + 1` applies `Δ` to
the `j`-th factor, `j ≥ n + 2` is `f ↦ f ⊗ 1`.
See more: eno-fusion-categories, §6.1, equations (29)-(30) (p. 24).
Catalogue: qt-con-the-co-hochschild-complex-c-a-b-of-a-weak-hopf-algebra-pair. -/
noncomputable def coface : (n : ℕ) → ℕ → tensorPow R A n →ₗ[R] tensorPow R A (n + 1)
  | 0, 0 => TensorProduct.mk R A A 1
  | 0, 1 => comul
  | 0, _ + 2 => (TensorProduct.mk R A A).flip 1
  | n + 1, j =>
    if j ≤ n + 1 then (coface n j).rTensor A
    else if j = n + 2 then
      (TensorProduct.assoc R (tensorPow R A n) A A).symm.toLinearMap ∘ₗ comul.lTensor _
    else (TensorProduct.mk R (tensorPow R A (n + 1)) A).flip 1

/-- The co-Hochschild cochains `C^n(A,B) ⊆ A^{⊗ max(n,1)}` of a pair `B ⊆ A`: in degree `0` the
elements of `A_t` that commute with `B`, and for `n ≥ 1` the `f` with `Ad(1)f = f` and
`Ad(h)f = Ad(ε_t(h))f` for `h ∈ B`. The `0`-cochains are the endomorphisms of the unit object of
`Rep(B)`; for `B = A` they are `A_t ∩ Z(A)`, for smaller `B` they need not be central in `A`.
See more: eno-fusion-categories, §6.1, equations (29)-(30) (p. 24).
Catalogue: qt-con-the-co-hochschild-complex-c-a-b-of-a-weak-hopf-algebra-pair. -/
noncomputable def coHochschildCochains (B : Subalgebra R A) :
    (n : ℕ) → Submodule R (tensorPow R A (n - 1))
  | 0 => LinearMap.range (targetCounitalMap R A) ⊓
      Subalgebra.toSubmodule (Subalgebra.centralizer R (B : Set A))
  | n + 1 => LinearMap.ker (adjointAction R A n 1 - LinearMap.id) ⊓
      ⨅ h ∈ B, LinearMap.ker (adjointAction R A n h - adjointAction R A n (targetCounitalMap R A h))

/-- The co-Hochschild differential: `δ⁰(f) = f − S(f)` and, on `A^{⊗n}` (`n ≥ 1`),
`δⁿ(f) = Ad(1)(1 ⊗ f + Σᵢ (−1)ⁱ (id^{i−1} ⊗ Δ ⊗ id^{n−i})(f) + (−1)^{n+1} f ⊗ 1)`.
See more: eno-fusion-categories, §6.1, equations (29)-(30) (p. 24).
Catalogue: qt-con-the-co-hochschild-complex-c-a-b-of-a-weak-hopf-algebra-pair. -/
noncomputable def coHochschildDifferential :
    (n : ℕ) → tensorPow R A (n - 1) →ₗ[R] tensorPow R A n
  | 0 => LinearMap.id - antipode R
  | n + 1 => adjointAction R A (n + 1) 1 ∘ₗ
      ∑ j ∈ Finset.range (n + 3), ((-1 : R) ^ j) • coface R A n j

variable {A}

/-- The cocycles `Cⁿ(A,B) ∩ Ker δⁿ`, inside `A^{⊗ max(n,1)}`.
See more: eno-fusion-categories, §6.1, equation (31) (p. 25).
Catalogue: qt-def-cohomology-h-n-a-b-of-a-weak-hopf-algebra-pair. -/
noncomputable def coHochschildCocycles (B : Subalgebra R A) (n : ℕ) :
    Submodule R (tensorPow R A (n - 1)) :=
  coHochschildCochains R A B n ⊓ LinearMap.ker (coHochschildDifferential R A n)

/-- The coboundaries `Im δ^{n−1}` (of `C^{n−1}(A,B)`) inside `A^{⊗ max(n,1)}`; `Im δ⁻¹ = 0`.
See more: eno-fusion-categories, §6.1, equation (31) (p. 25).
Catalogue: qt-def-cohomology-h-n-a-b-of-a-weak-hopf-algebra-pair. -/
noncomputable def coHochschildCoboundaries (B : Subalgebra R A) :
    (n : ℕ) → Submodule R (tensorPow R A (n - 1))
  | 0 => ⊥
  | n + 1 => LinearMap.range
      (coHochschildDifferential R A n ∘ₗ (coHochschildCochains R A B n).subtype)

/-- The cohomology `Hⁿ(A,B) = Ker δⁿ / Im δ^{n−1}` of the co-Hochschild complex of `B ⊆ A`, taken as
cocycles modulo the cocycles lying in `Im δ^{n−1}` (so `d² = 0` is not presupposed).
See more: eno-fusion-categories, §6.1, equation (31) (p. 25).
Catalogue: qt-def-cohomology-h-n-a-b-of-a-weak-hopf-algebra-pair. -/
noncomputable abbrev CoHochschildCohomology (B : Subalgebra R A) (n : ℕ) : Type v :=
  ↥(coHochschildCocycles R B n) ⧸
    (coHochschildCoboundaries R B n).comap (coHochschildCocycles R B n).subtype

end CoHochschild

end WeakHopfAlgebra
