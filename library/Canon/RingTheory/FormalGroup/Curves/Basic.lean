import Canon.RingTheory.FormalGroup.Cartier.Curves
import Canon.RingTheory.FormalGroup.CovariantBialgebra
import Canon.RingTheory.FormalGroup.FormalLieTheory
import Mathlib.RingTheory.Ideal.Cotangent
import Mathlib.RingTheory.MvPowerSeries.Evaluation

noncomputable section

open MvPowerSeries TensorProduct

namespace MvPowerSeries

variable (I A : Type*) [CommRing A]

/-- `Hom_A(𝔪/𝔪², A)` for `𝔪 = ker ε ⊆ A⟦X_i | i ∈ I⟧`, `I` finite: the carrier of the Lie algebra
`L(F)` of a formal group law with index set `I` (free of rank `#I`, as `𝔪/𝔪² = ⊕ A Xᵢ`). For
infinite `I` the algebraic dual is not `L(F)`, so `I` is restricted to finite sets.
See more: Hazewinkel, Formal Groups and Applications, (37.5.13).
Catalogue: ht-def-lie-algebra-of-a-formal-group-law-2. -/
abbrev DualTangent [Finite I] : Type _ :=
  Module.Dual A (RingHom.ker (constantCoeff : MvPowerSeries I A →+* A)).Cotangent

variable {I A} [Finite I]

/-- The coordinates `g ↦ (g(Xᵢ mod 𝔪²))ᵢ` of `L(F)`, the comparison with `A^I`.
See more: Hazewinkel, Formal Groups and Applications, (37.5.13).
Catalogue: ht-def-lie-algebra-of-a-formal-group-law-2. -/
def DualTangent.coord : DualTangent I A →ₗ[A] I → A where
  toFun g i := g (Ideal.toCotangent _ ⟨X i, by rw [RingHom.mem_ker, constantCoeff_X]⟩)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

end MvPowerSeries

namespace MvFormalGroup

variable {A : Type*} [CommRing A] {n : ℕ}

/-- The embedding `L(F) ⊂ U(F)`, `g ↦ Σᵢ g(Xᵢ) Z_{eᵢ}`: `g` as the functional on `R(F) = A ⊕ 𝔪`
vanishing on `A` and on `𝔪²`.
See more: Hazewinkel, Formal Groups and Applications, (37.5.13).
Catalogue: ht-def-lie-algebra-of-a-formal-group-law-2. -/
def dualTangentToCovariant (F : MvFormalGroup A n) :
    DualTangent (Fin n) A →ₗ[A] F.CovariantBialgebra :=
  ∑ i, (LinearMap.proj i ∘ₗ DualTangent.coord).smulRight
    (CovariantBialgebra.dualMonomial (Finsupp.single i 1))

/-- The bracket `[g₁, g₂] = g₁g₂ - g₂g₁` of `L(F)`, computed in `U(F)`.
See more: Hazewinkel, Formal Groups and Applications, (37.5.13).
Catalogue: ht-def-lie-algebra-of-a-formal-group-law-2. -/
def dualTangentBracket (F : MvFormalGroup A n) (g₁ g₂ : DualTangent (Fin n) A) :
    F.CovariantBialgebra :=
  F.dualTangentToCovariant g₁ * F.dualTangentToCovariant g₂ -
    F.dualTangentToCovariant g₂ * F.dualTangentToCovariant g₁

end MvFormalGroup

variable {A : Type*} [CommRing A]

variable (A) in
/-- The truncated polynomial ring `A[t]/(t^{n+1})`.
See more: Hazewinkel, Formal Groups and Applications, (38.1.5).
Catalogue: ht-def-curve-of-order-n. -/
abbrev TruncatedPolynomial (n : ℕ) : Type _ :=
  Polynomial A ⧸ Ideal.span {(Polynomial.X : Polynomial A) ^ (n + 1)}

variable (A) in
/-- The augmentation `ε₀ : A[t]/(t^{n+1}) → A`, `t ↦ 0`.
See more: Hazewinkel, Formal Groups and Applications, (38.1.5).
Catalogue: ht-def-curve-of-order-n. -/
def TruncatedPolynomial.counit (n : ℕ) : TruncatedPolynomial A n →ₐ[A] A :=
  Ideal.Quotient.liftₐ _ (Polynomial.aeval 0) fun a ha ↦ by
    obtain ⟨b, rfl⟩ := Ideal.mem_span_singleton'.mp ha
    simp only [map_mul, map_pow, Polynomial.aeval_X, zero_pow n.succ_ne_zero, mul_zero]

/-- A curve of order `n` in `(R, ε)` (for a formal group `F`: `R = R(F)`, `ε = ε_F`): a continuous
`A`-algebra map `φ : R → A[t]/(t^{n+1})` (target discrete) with `ε₀ ∘ φ = ε`.
See more: Hazewinkel, Formal Groups and Applications, (38.1.5).
Catalogue: ht-def-curve-of-order-n. -/
@[ext]
structure CurveOfOrder (R : Type*) [CommRing R] [Algebra A R] [TopologicalSpace R]
    (ε : R →ₐ[A] A) (n : ℕ) where
  /-- The algebra map `φ : R → A[t]/(t^{n+1})`. -/
  toAlgHom : R →ₐ[A] TruncatedPolynomial A n
  /-- `φ` is continuous for the discrete topology on `A[t]/(t^{n+1})`. -/
  continuous_toAlgHom : @Continuous R (TruncatedPolynomial A n) _ ⊥ toAlgHom
  /-- `ε₀ ∘ φ = ε`. -/
  counit_comp : (TruncatedPolynomial.counit A n).comp toAlgHom = ε

/-- `Lie^n(F; A)`, curves of order `n` of `F`: `R(F) = A⟦X⟧` (`𝔪`-adic topology), `ε = ε_F`.
See more: Hazewinkel, Formal Groups and Applications, (38.1.5).
Catalogue: ht-def-curve-of-order-n. -/
def MvFormalGroup.CurveOfOrder {m : ℕ} (_F : MvFormalGroup A m) (n : ℕ) : Type _ :=
  letI : TopologicalSpace A := ⊥
  open MvPowerSeries.WithPiTopology in
  _root_.CurveOfOrder (MvPowerSeries (Fin m) A) MvFormalGroup.contraCounit n

namespace MvFormalGroup.CurveOfOrder

variable {m : ℕ} {F : MvFormalGroup A m} {n : ℕ}

/-- The algebra map `φ : R(F) = A⟦X⟧ → A[t]/(t^{n+1})` of a curve of order `n` of `F`.
See more: Hazewinkel, Formal Groups and Applications, (38.1.5).
Catalogue: ht-def-curve-of-order-n. -/
def toAlgHom (φ : F.CurveOfOrder n) : MvPowerSeries (Fin m) A →ₐ[A] TruncatedPolynomial A n :=
  letI : TopologicalSpace A := ⊥
  open MvPowerSeries.WithPiTopology in
  _root_.CurveOfOrder.toAlgHom (R := MvPowerSeries (Fin m) A) (ε := MvFormalGroup.contraCounit) φ

open MvPowerSeries.WithPiTopology in
/-- The curve of order `n` of `F` with coordinates `φ(Xᵢ) = cᵢ ∈ t A[t]/(t^{n+1})`: `f ↦ f(c)`
(`cᵢ^{n+1} = 0`, so the evaluation is continuous for `A`, `A[t]/(t^{n+1})` discrete). A tuple not in
`(t)` is first projected to it, `cᵢ ↦ cᵢ - ε₀(cᵢ)`.
See more: Hazewinkel, Formal Groups and Applications, (38.1.5).
Catalogue: ht-def-curve-of-order-n. -/
def ofCoord (c : Fin m → TruncatedPolynomial A n) : F.CurveOfOrder n :=
  letI : UniformSpace A := ⊥
  letI : UniformSpace (TruncatedPolynomial A n) := ⊥
  haveI : DiscreteTopology A := ⟨rfl⟩
  haveI : DiscreteTopology (TruncatedPolynomial A n) := ⟨rfl⟩
  haveI : ContinuousSMul A (TruncatedPolynomial A n) := ⟨continuous_of_discreteTopology⟩
  let c' : Fin m → TruncatedPolynomial A n :=
    fun i ↦ c i - algebraMap A _ (TruncatedPolynomial.counit A n (c i))
  have hc (i : Fin m) : TruncatedPolynomial.counit A n (c' i) = 0 := by
    simp only [c', map_sub, AlgHom.commutes, Algebra.algebraMap_self, RingHom.id_apply, sub_self]
  have ha : HasEval c' :=
    { hpow i := IsNilpotent.isTopologicallyNilpotent ⟨n + 1, by
        obtain ⟨p, hp⟩ := Ideal.Quotient.mk_surjective (c' i)
        have h := hc i
        rw [← hp] at h ⊢
        simp only [TruncatedPolynomial.counit, Ideal.Quotient.liftₐ_apply] at h
        rw [← map_pow, Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton]
        exact pow_dvd_pow_of_dvd (Polynomial.X_dvd_iff.mpr
          (by rw [Polynomial.coeff_zero_eq_eval_zero]; exact h)) _⟩
      tendsto_zero := by rw [Filter.cofinite_eq_bot]; exact Filter.tendsto_bot }
  { toAlgHom := aeval ha
    continuous_toAlgHom := continuous_aeval ha
    counit_comp := by
      have h₁ : Continuous ((TruncatedPolynomial.counit A n).comp (aeval ha)) :=
        (continuous_of_discreteTopology (f := TruncatedPolynomial.counit A n)).comp
          (continuous_aeval ha)
      have h₂ : Continuous (MvFormalGroup.contraCounit : MvPowerSeries (Fin m) A →ₐ[A] A) :=
        continuous_constantCoeff A
      rw [← aeval_unique h₁, ← aeval_unique h₂]
      congr 1
      funext i
      simp [coe_aeval, eval₂_X, hc i, MvFormalGroup.contraCounit] }

/-- The product of `Lie^n(F; A)`, `(φψ)(Xᵢ) = Fᵢ(φ(X), ψ(X)) mod t^{n+1}`: `μ_F(Xᵢ) = Fᵢ(X, Y)`
followed by `X ↦ φ(X)`, `Y ↦ ψ(X)`. The `φ(Xⱼ)`, `ψ(Xⱼ)` lie in `(t)`, so the terms of `Fᵢ` of
total degree `> n` vanish there and `Fᵢ` is evaluated through its truncation of degree `≤ n`.
See more: Hazewinkel, Formal Groups and Applications, (38.1.5).
Catalogue: ht-def-curve-of-order-n. -/
instance : Mul (F.CurveOfOrder n) where
  mul φ ψ := ofCoord fun i ↦ MvPolynomial.aeval
    (fun p : Fin 2 × Fin m ↦ ![φ.toAlgHom, ψ.toAlgHom] p.1 (X p.2))
    (truncTotal (n + 1) (F.toFun i))

/-- The unit of `Lie^n(F; A)`, the trivial curve `f ↦ ε_F(f)`, `φ(Xᵢ) = 0`.
See more: Hazewinkel, Formal Groups and Applications, (38.1.5).
Catalogue: ht-def-curve-of-order-n. -/
instance : One (F.CurveOfOrder n) := ⟨ofCoord 0⟩

/-- The inverse of `Lie^n(F;
See more: Hazewinkel, Formal Groups and Applications, (38.1.5).
Catalogue: ht-def-curve-of-order-n. -/
instance : Inv (F.CurveOfOrder n) where
  inv φ := ofCoord fun i ↦ φ.toAlgHom (F.inverse i)

end MvFormalGroup.CurveOfOrder

/-- The truncation `C(F; A) → Lie^n(F; A)`: the curve `γ(t)` of `F` gives the curve of order `n`
with `φ(Xᵢ) = γᵢ(t) mod t^{n+1}`, i.e. `f ↦ f(γ(t)) mod t^{n+1}`.
See more: Hazewinkel, Formal Groups and Applications, (38.1.5).
Catalogue: ht-def-curve-of-order-n. -/
def MvFormalGroup.Curve.toCurveOfOrder {m : ℕ} {F : MvFormalGroup A m} (γ : F.Curve) (n : ℕ) :
    F.CurveOfOrder n :=
  MvFormalGroup.CurveOfOrder.ofCoord fun i ↦
    Ideal.Quotient.mk _ (PowerSeries.trunc (n + 1) (γ.toFun i))

/-- The Verschiebung `V_n γ(t) = γ(tⁿ)`, `n ≥ 1`, on curves of a formal group law.
See more: Hazewinkel, Formal Groups and Applications, (38.3.1)-(38.3.2).
Catalogue: ht-def-verschiebung-operator-2. -/
def InfiniteDimFormalGroup.Curve.verschiebung {I : Type*} {F : InfiniteDimFormalGroup A I}
    (n : ℕ+) (γ : F.Curve) : F.Curve :=
  γ.reparam (X () ^ (n : ℕ)) (by simp only [map_pow, constantCoeff_X, zero_pow n.ne_zero])

/-- A divided power sequence `φ₀, φ₁, …` over `φ₀` in a coalgebra `C`: `Δ(φₙ) = Σ_{i+j=n} φᵢ ⊗ φⱼ`.
See more: Hazewinkel, Formal Groups and Applications, (38.2.1).
Catalogue: ht-def-divided-power-sequence-2. -/
@[ext]
structure Coalgebra.DividedPowerSequence (R C : Type*) [CommSemiring R] [AddCommMonoid C]
    [Module R C] [CoalgebraStruct R C] where
  /-- The terms `φₙ`. -/
  toFun : ℕ → C
  /-- `Δ(φₙ) = Σ_{i+j=n} φᵢ ⊗ φⱼ`. -/
  comul_eq (n : ℕ) :
    CoalgebraStruct.comul (R := R) (toFun n) = ∑ p ∈ Finset.antidiagonal n, toFun p.1 ⊗ₜ toFun p.2

variable (A) in
/-- `U(n) = A⟨Z₁, …, Zₙ⟩` (`Zₖ₊₁ = ι k`), the truncation of `U = NSymm A`.
See more: Hazewinkel, Formal Groups and Applications, (38.1.6).
Catalogue: ht-def-the-free-noncommutative-bialgebras-u-and-u-n. -/
abbrev NSymmTrunc (n : ℕ) : Type _ := FreeAlgebra A (Fin n)

namespace NSymmTrunc

variable {n : ℕ}

/-- `Zₖ ∈ U(n)` for `1 ≤ k ≤ n`, `Z₀ = 1` (and the junk value `0` for `k > n`).
See more: Hazewinkel, Formal Groups and Applications, (38.1.6).
Catalogue: ht-def-the-free-noncommutative-bialgebras-u-and-u-n. -/
def Z (k : ℕ) : NSymmTrunc A n :=
  if h₀ : k = 0 then 1 else if h : k ≤ n then FreeAlgebra.ι A ⟨k - 1, by omega⟩ else 0

/-- The comultiplication of `U(n)`, the algebra map `Zₖ ↦ Σ_{i+j=k} Zᵢ ⊗ Zⱼ`.
See more: Hazewinkel, Formal Groups and Applications, (38.1.6).
Catalogue: ht-def-the-free-noncommutative-bialgebras-u-and-u-n. -/
def comul : NSymmTrunc A n →ₐ[A] NSymmTrunc A n ⊗[A] NSymmTrunc A n :=
  FreeAlgebra.lift A fun k ↦ ∑ p ∈ Finset.antidiagonal ((k : ℕ) + 1), Z p.1 ⊗ₜ Z p.2

/-- The counit of `U(n)`, `Zₖ ↦ 0`.
See more: Hazewinkel, Formal Groups and Applications, (38.1.6).
Catalogue: ht-def-the-free-noncommutative-bialgebras-u-and-u-n. -/
def counit : NSymmTrunc A n →ₐ[A] A := FreeAlgebra.lift A fun _ ↦ 0

/-- The inclusion `U(n) ⊂ U`, `Zₖ ↦ Zₖ`.
See more: Hazewinkel, Formal Groups and Applications, (38.1.6).
Catalogue: ht-def-the-free-noncommutative-bialgebras-u-and-u-n. -/
def toNSymm : NSymmTrunc A n →ₐ[A] NSymm A := FreeAlgebra.lift A fun k ↦ NSymm.Z ((k : ℕ) + 1)

end NSymmTrunc

variable (A) in
/-- The coalgebra `⊕_{n ≥ 0} A Zₙ`, `Δ Zₙ = Σ_{i+j=n} Zᵢ ⊗ Zⱼ`, `ε Zₙ = δ_{n0}`; `U` and `U^c` are
its universal (commutative) enveloping Hopf algebras.
See more: Hazewinkel, Formal Groups and Applications, Note (E.6.3).
Catalogue: ht-def-u-and-u-c-as-universal-enveloping-hopf-algebras-of-the-coalg. -/
def CurveCoalgebra : Type _ := ℕ →₀ A

namespace CurveCoalgebra

/-- The additive group of `⊕ A Zₙ`.
See more: Hazewinkel, Formal Groups and Applications, Note (E.6.3).
Catalogue: ht-def-u-and-u-c-as-universal-enveloping-hopf-algebras-of-the-coalg. -/
instance : AddCommGroup (CurveCoalgebra A) := inferInstanceAs (AddCommGroup (ℕ →₀ A))

/-- The `A`-module `⊕ A Zₙ`.
See more: Hazewinkel, Formal Groups and Applications, Note (E.6.3).
Catalogue: ht-def-u-and-u-c-as-universal-enveloping-hopf-algebras-of-the-coalg. -/
instance : Module A (CurveCoalgebra A) := inferInstanceAs (Module A (ℕ →₀ A))

/-- `Δ Zₙ = Σ_{i+j=n} Zᵢ ⊗ Zⱼ` and `ε Zₙ = δ_{n0}` (Mathlib's data-only `CoalgebraStruct`).
See more: Hazewinkel, Formal Groups and Applications, Note (E.6.3).
Catalogue: ht-def-u-and-u-c-as-universal-enveloping-hopf-algebras-of-the-coalg. -/
instance : CoalgebraStruct A (CurveCoalgebra A) where
  comul := Finsupp.linearCombination A fun k ↦ ∑ p ∈ Finset.antidiagonal k,
    (Finsupp.single p.1 1 : CurveCoalgebra A) ⊗ₜ (Finsupp.single p.2 1 : CurveCoalgebra A)
  counit := Finsupp.lapply 0

/-- The coalgebra map `⊕ A Zₙ → U`, `Zₙ ↦ Zₙ`, exhibiting `U` as universal enveloping algebra.
See more: Hazewinkel, Formal Groups and Applications, Note (E.6.3).
Catalogue: ht-def-u-and-u-c-as-universal-enveloping-hopf-algebras-of-the-coalg. -/
def toNSymm : CurveCoalgebra A →ₗ[A] NSymm A := Finsupp.linearCombination A NSymm.Z

/-- The coalgebra map `⊕ A Zₙ → U^c = A[Z₁, Z₂, …] ≅ U(W)`, `Zₙ ↦ Zₙ`, `Z₀ ↦ 1`, for the
comultiplication `symmComul` and counit `symmCounit` of `U^c`.
See more: Hazewinkel, Formal Groups and Applications, Note (E.6.3).
Catalogue: ht-def-u-and-u-c-as-universal-enveloping-hopf-algebras-of-the-coalg. -/
def toSymm : CurveCoalgebra A →ₗ[A] MvPolynomial ℕ+ A :=
  Finsupp.linearCombination A fun k ↦ if h : 0 < k then MvPolynomial.X ⟨k, h⟩ else 1

variable (A) in
/-- The comultiplication of `U^c = A[Z₁, Z₂, …]`, the algebra map `Zₙ ↦ Σ_{i+j=n} Zᵢ ⊗ Zⱼ`
(`Z₀ = 1`). A plain map, not an instance, beside Mathlib's bialgebra on monoid algebras.
See more: Hazewinkel, Formal Groups and Applications, Note (E.6.3).
Catalogue: ht-def-u-and-u-c-as-universal-enveloping-hopf-algebras-of-the-coalg. -/
def symmComul : MvPolynomial ℕ+ A →ₐ[A] MvPolynomial ℕ+ A ⊗[A] MvPolynomial ℕ+ A :=
  MvPolynomial.aeval fun k ↦ ∑ p ∈ Finset.antidiagonal (k : ℕ),
    (if h : 0 < p.1 then MvPolynomial.X (p.1.toPNat h) else 1) ⊗ₜ
      (if h : 0 < p.2 then MvPolynomial.X (p.2.toPNat h) else 1)

variable (A) in
/-- The counit of `U^c = A[Z₁, Z₂, …]`, the algebra map `Zₙ ↦ 0` (`n ≥ 1`).
See more: Hazewinkel, Formal Groups and Applications, Note (E.6.3).
Catalogue: ht-def-u-and-u-c-as-universal-enveloping-hopf-algebras-of-the-coalg. -/
def symmCounit : MvPolynomial ℕ+ A →ₐ[A] A := MvPolynomial.aeval fun _ ↦ 0

end CurveCoalgebra
