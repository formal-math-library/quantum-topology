import Canon.RingTheory.Coalgebra.CartierDuality
import Canon.RingTheory.FormalGroup.Law
import Mathlib.Algebra.FreeAlgebra
import Mathlib.Data.Finsupp.Antidiagonal
import Mathlib.RingTheory.Derivation.Basic
import Mathlib.RingTheory.MvPowerSeries.Order
import Mathlib.RingTheory.TensorProduct.Basic

noncomputable section

open MvPowerSeries TensorProduct

namespace MvFormalGroup

variable {A : Type*} [CommRing A] {n : ℕ}

/-- The components of a formal group law have no constant term, `Fᵢ(0, 0) = 0`. -/
private theorem constantCoeff_toFun (F : MvFormalGroup A n) (i : Fin n) :
    constantCoeff (F.toFun i) = 0 := by
  have hF := congrArg MvPolynomial.constantCoeff (F.truncTotal_two i)
  simp only [constantCoeff_truncTotal_eq_ite, Order.lt_two_iff, zero_le, ↓reduceIte, Fin.isValue,
    map_add, constantCoeff_X, add_zero] at hF
  exact hF

/-- The comultiplication `μ : R(F) → R(F) ⊗̂ R(F) = A⟦X, Y⟧`, `μ(f) = f(F(X, Y))`:
`μ(Xᵢ) = Fᵢ(X, Y)`.
See more: Hazewinkel, Formal Groups and Applications, (36.1.4),
The contravariant bialgebra of a formal group law.
Catalogue: ht-con-contravariant-bialgebra-of-a-formal-group-law. -/
def contraComul (F : MvFormalGroup A n) :
    MvPowerSeries (Fin n) A →ₐ[A] MvPowerSeries (Fin 2 × Fin n) A :=
  substAlgHom (a := F.toFun) <| hasSubst_of_constantCoeff_zero F.constantCoeff_toFun

/-- The counit (augmentation) `ε : R(F) → A`, `Xᵢ ↦ 0`, i.e. `f ↦ f(0)`.
See more: Hazewinkel, Formal Groups and Applications, (36.1.4),
The contravariant bialgebra of a formal group law.
Catalogue: ht-con-contravariant-bialgebra-of-a-formal-group-law. -/
def contraCounit : MvPowerSeries (Fin n) A →ₐ[A] A :=
  { constantCoeff with
    commutes' := fun a ↦ by
      simp only [algebraMap_apply, Algebra.algebraMap_self, RingHom.id_apply]
      exact constantCoeff_C a }

/-- The coinverse `ι : R(F) → R(F)`, `f ↦ f(ι_F(X))`, `ι_F = [-1]_F` the formal inverse of `F`.
See more: Hazewinkel, Formal Groups and Applications, (36.1.4),
The contravariant bialgebra of a formal group law.
Catalogue: ht-con-contravariant-bialgebra-of-a-formal-group-law. -/
def contraAntipode (F : MvFormalGroup A n) : MvPowerSeries (Fin n) A → MvPowerSeries (Fin n) A :=
  MvPowerSeries.subst F.inverse

/-- For `a : Fin n → A⟦T⟧` without constant terms, the functional `f ↦ coeff_m (f(a))` on `A⟦X⟧` in
the dual basis: its value on `X^k` is `coeff_m (a^k)`, zero as soon as `|k| > |m|`.
See more: Hazewinkel, Formal Groups and Applications, (36.1.5)-(36.1.9),
The covariant bialgebra of a formal group law.
Catalogue: ht-con-covariant-bialgebra-of-a-formal-group-law. -/
def coeffSubstDual {τ : Type*} (a : Fin n → MvPowerSeries τ A)
    (ha : ∀ i, (a i).constantCoeff = 0) (m : τ →₀ ℕ) : (Fin n →₀ ℕ) →₀ A :=
  Finsupp.ofSupportFinite (fun k ↦ coeff m (k.prod fun i e ↦ a i ^ e)) <|
    (Finsupp.finite_of_degree_le m.degree).subset fun k hk ↦ by
      by_contra h
      have h' : ((m.degree : ℕ) : ℕ∞) < (k.degree : ℕ∞) := Nat.cast_lt.mpr (not_le.mp h)
      refine Function.mem_support.mp hk <| coeff_of_lt_order <| lt_of_lt_of_le h' ?_
      rw [Finsupp.degree_apply, Nat.cast_sum]
      exact (Finset.sum_le_sum fun i _ ↦ le_order_pow_of_constantCoeff_eq_zero (k i) (ha i)).trans
        (le_order_prod (fun i ↦ a i ^ k i) k.support)

/-- The covariant bialgebra `U(F) = Mod^T_A(R(F), A)`, free on the basis `Z_d` dual to the `X^d`.
See more: Hazewinkel, Formal Groups and Applications, (36.1.5)-(36.1.9),
The covariant bialgebra of a formal group law.
Catalogue: ht-con-covariant-bialgebra-of-a-formal-group-law. -/
def CovariantBialgebra (_F : MvFormalGroup A n) : Type _ := (Fin n →₀ ℕ) →₀ A

namespace CovariantBialgebra

variable {F : MvFormalGroup A n}

/-- The additive group of `U(F)`, pointwise on functionals.
See more: Hazewinkel, Formal Groups and Applications, (36.1.5)-(36.1.9),
The covariant bialgebra of a formal group law.
Catalogue: ht-con-covariant-bialgebra-of-a-formal-group-law. -/
instance : AddCommGroup F.CovariantBialgebra :=
  inferInstanceAs (AddCommGroup ((Fin n →₀ ℕ) →₀ A))

/-- The `A`-module structure of `U(F)`, pointwise on functionals.
See more: Hazewinkel, Formal Groups and Applications, (36.1.5)-(36.1.9),
The covariant bialgebra of a formal group law.
Catalogue: ht-con-covariant-bialgebra-of-a-formal-group-law. -/
instance : Module A F.CovariantBialgebra := inferInstanceAs (Module A ((Fin n →₀ ℕ) →₀ A))

/-- The basis element `Z_d ∈ U(F)`, the functional `f ↦ coeff_d f` dual to `X^d`.
See more: Hazewinkel, Formal Groups and Applications, (36.1.5)-(36.1.9),
The covariant bialgebra of a formal group law.
Catalogue: ht-con-covariant-bialgebra-of-a-formal-group-law. -/
def dualMonomial (d : Fin n →₀ ℕ) : F.CovariantBialgebra := Finsupp.single d 1

/-- The duality `⟨u, f⟩ = Σ_d u_d · coeff_d f` between `U(F)` and `R(F)`, an `A`-bilinear map.
See more: Hazewinkel, Formal Groups and Applications, (36.1.5)-(36.1.9),
The covariant bialgebra of a formal group law.
Catalogue: ht-con-covariant-bialgebra-of-a-formal-group-law. -/
def pairing : F.CovariantBialgebra →ₗ[A] MvPowerSeries (Fin n) A →ₗ[A] A :=
  Finsupp.linearCombination A fun d ↦ coeff d

open MvPowerSeries.WithPiTopology in
/-- The pairing as a map into the continuous dual `D^T(R(F)) = A⟦X⟧ →L[A] A` of
`Canon.RingTheory.Coalgebra.CartierDuality` (`A` discrete, `A⟦X⟧` with the product topology):
`u ↦ ⟨u, -⟩`.
See more: Hazewinkel, Formal Groups and Applications, (36.1.5)-(36.1.9),
The covariant bialgebra of a formal group law.
Catalogue: ht-con-covariant-bialgebra-of-a-formal-group-law. -/
def toContinuousDual [TopologicalSpace A] [DiscreteTopology A] :
    F.CovariantBialgebra →ₗ[A] (MvPowerSeries (Fin n) A →L[A] A) where
  toFun u := ⟨pairing u, by
    obtain ⟨u, rfl⟩ : ∃ u' : (Fin n →₀ ℕ) →₀ A, u' = u := ⟨u, rfl⟩
    show Continuous fun f ↦ (Finsupp.linearCombination A fun d ↦ coeff d :
      ((Fin n →₀ ℕ) →₀ A) →ₗ[A] MvPowerSeries (Fin n) A →ₗ[A] A) u f
    simp only [Finsupp.linearCombination_apply, Finsupp.sum, LinearMap.coe_sum, LinearMap.coe_smul,
      Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    exact continuous_finsetSum _ fun d _ ↦ continuous_const.mul (continuous_coeff A d)⟩
  map_add' u v := ContinuousLinearMap.coe_injective (map_add pairing u v)
  map_smul' a u := ContinuousLinearMap.coe_injective (map_smul pairing a u)

/-- The product of `U(F)`, dual to `μ`: `⟨u v, f⟩ = ⟨u ⊗ v, f(F(X, Y))⟩`, so
`Z_d Z_e = Σ_k coeff_{(d, e)}(F(X, Y)^k) Z_k`.
See more: Hazewinkel, Formal Groups and Applications, (36.1.5)-(36.1.9),
The covariant bialgebra of a formal group law.
Catalogue: ht-con-covariant-bialgebra-of-a-formal-group-law. -/
instance : Mul F.CovariantBialgebra where
  mul u v := Finsupp.sum (u : (Fin n →₀ ℕ) →₀ A) fun d a ↦ Finsupp.sum (v : (Fin n →₀ ℕ) →₀ A)
    fun e b ↦ (a * b) • coeffSubstDual F.toFun F.constantCoeff_toFun
      (Finsupp.equivFunOnFinite.symm fun p ↦ ![d, e] p.1 p.2)

/-- The unit of `U(F)`, dual to the counit of `R(F)`: `1 = ε = Z_0`.
See more: Hazewinkel, Formal Groups and Applications, (36.1.5)-(36.1.9),
The covariant bialgebra of a formal group law.
Catalogue: ht-con-covariant-bialgebra-of-a-formal-group-law. -/
instance : One F.CovariantBialgebra := ⟨dualMonomial 0⟩

/-- The comultiplication of `U(F)`, dual to the product of `R(F)`: `Δ Z_k = Σ_{i+j=k} Z_i ⊗ Z_j`.
See more: Hazewinkel, Formal Groups and Applications, (36.1.5)-(36.1.9),
The covariant bialgebra of a formal group law.
Catalogue: ht-con-covariant-bialgebra-of-a-formal-group-law. -/
def comul : F.CovariantBialgebra →ₗ[A] F.CovariantBialgebra ⊗[A] F.CovariantBialgebra :=
  Finsupp.linearCombination A fun k ↦
    ∑ p ∈ Finset.antidiagonal k, dualMonomial (F := F) p.1 ⊗ₜ dualMonomial (F := F) p.2

/-- The counit of `U(F)`, dual to the unit of `R(F)`: `u ↦ ⟨u, 1⟩ = u_0`.
See more: Hazewinkel, Formal Groups and Applications, (36.1.5)-(36.1.9),
The covariant bialgebra of a formal group law.
Catalogue: ht-con-covariant-bialgebra-of-a-formal-group-law. -/
def counit : F.CovariantBialgebra →ₗ[A] A := Finsupp.lapply 0

/-- The comultiplication and counit of `U(F)` as Mathlib's data-only `CoalgebraStruct`:
`CoalgebraStruct.comul = comul`, `CoalgebraStruct.counit = counit`.
See more: Hazewinkel, Formal Groups and Applications, (36.1.5)-(36.1.9),
The covariant bialgebra of a formal group law.
Catalogue: ht-con-covariant-bialgebra-of-a-formal-group-law. -/
instance : CoalgebraStruct A F.CovariantBialgebra where
  comul := comul
  counit := counit

open Classical in
/-- The antipode `ι : U(F) → U(F)`, the transpose of `contraAntipode` (`f ↦ f(ι_F(X))`):
`⟨ι u, f⟩ = ⟨u, f(ι_F(X))⟩`, so `ι Z_d = Σ_k coeff_d(ι_F(X)^k) Z_k`.
See more: Hazewinkel, Formal Groups and Applications, (36.1.5)-(36.1.9),
The covariant bialgebra of a formal group law.
Catalogue: ht-con-covariant-bialgebra-of-a-formal-group-law. -/
def antipode : F.CovariantBialgebra →ₗ[A] F.CovariantBialgebra :=
  if h : ∀ i, constantCoeff (F.inverse i) = 0 then
    Finsupp.linearCombination A fun d ↦ (coeffSubstDual F.inverse h d : F.CovariantBialgebra)
  else 0

end CovariantBialgebra

/-- The coefficient `φᵢ ∈ U(F)` of `tⁱ` in `φ(t) : R(F) → A⟦t⟧`, `f ↦ f(γ(t))`, for a curve
`γ`: `⟨φᵢ, f⟩ = coeff_{tⁱ} f(γ(t))`, so `φ(t) = Σ φᵢ tⁱ`.
See more: Hazewinkel, Formal Groups and Applications, (36.3.1), Curves.
Catalogue: ht-def-curve-in-a-formal-group-law-2. -/
def Curve.covariantCoeff {F : MvFormalGroup A n} (γ : F.Curve) (i : ℕ) :
    F.CovariantBialgebra :=
  coeffSubstDual (τ := Unit) γ.toFun γ.constantCoeff_eq_zero (Finsupp.single () i)

end MvFormalGroup

/-- A divided power sequence on an `A`-algebra `B`: `A`-linear `∂₀ = id, ∂₁, …`,
`∂ₙ(xy) = Σ_{i+j=n} ∂ᵢx ∂ⱼy`.
See more: Hazewinkel, Formal Groups and Applications, (36.3.4), Divided power sequences.
Catalogue: ht-def-divided-power-sequence. -/
@[ext]
structure DividedPowerSequence (A B : Type*) [CommRing A] [CommRing B] [Algebra A B] where
  /-- The endomorphisms `∂ₙ`. -/
  toFun : ℕ → B →ₗ[A] B
  /-- `∂₀ = id`. -/
  toFun_zero : toFun 0 = LinearMap.id
  /-- `∂ₙ(xy) = Σ_{i+j=n} ∂ᵢ(x) ∂ⱼ(y)`. -/
  map_mul (k : ℕ) (x y : B) :
    toFun k (x * y) = ∑ p ∈ Finset.antidiagonal k, toFun p.1 x * toFun p.2 y

namespace DividedPowerSequence

variable {A B : Type*} [CommRing A] [CommRing B] [Algebra A B]

/-- The series `∂(t) = Σ ∂ᵢ tⁱ ∈ End_A(B)⟦t⟧` of a divided power sequence `∂`.
See more: Hazewinkel, Formal Groups and Applications, (36.3.6)-(36.3.7).
Catalogue: ht-con-the-group-h-a-b-of-divided-power-sequences-exponential-of-a. -/
def toPowerSeries (D : DividedPowerSequence A B) : PowerSeries (Module.End A B) :=
  PowerSeries.mk D.toFun

variable (A B) in
/-- The underlying set of `H_A(B)`: the series `∂(t)` of divided power sequences on `B`, with the
product `δ(t)∂(t) = Σₙ (Σᵢ δᵢ∂ₙ₋ᵢ) tⁿ` of `End_A(B)⟦t⟧`.
See more: Hazewinkel, Formal Groups and Applications, (36.3.6)-(36.3.7).
Catalogue: ht-con-the-group-h-a-b-of-divided-power-sequences-exponential-of-a. -/
def seriesSet : Set (PowerSeries (Module.End A B)) := Set.range toPowerSeries

end DividedPowerSequence

/-- `exp(∂₁t) = Σ (k!)⁻¹ ∂₁ᵏ tᵏ ∈ End_A(B)⟦t⟧` for a derivation `∂₁` of `B` over a `ℚ`-algebra `A`.
See more: Hazewinkel, Formal Groups and Applications, (36.3.6)-(36.3.7).
Catalogue: ht-con-the-group-h-a-b-of-divided-power-sequences-exponential-of-a. -/
def Derivation.expSeries {A B : Type*} [CommRing A] [CommRing B] [Algebra A B] [Algebra ℚ A]
    (D : Derivation A B B) : PowerSeries (Module.End A B) :=
  PowerSeries.mk fun k ↦ algebraMap ℚ A (k.factorial : ℚ)⁻¹ • (D : B →ₗ[A] B) ^ k

/-- The Hopf algebra `U = ℤ⟨Z₁, Z₂, …⟩` of noncommutative polynomials (noncommutative symmetric
functions), the free associative algebra on `Zₖ`, `k ≥ 1`, over `R` (the source's `U` is `R = ℤ`).
See more: Hazewinkel, Formal Groups and Applications, §36.3.8,
unnumbered (paragraph following (36.1.11) recap).
Catalogue: ht-con-the-noncommutative-hopf-algebra-u-of-noncommutative-polynomi. -/
abbrev NSymm (R : Type*) [CommRing R] := FreeAlgebra R ℕ+

namespace NSymm

variable {R : Type*} [CommRing R]

/-- The generator `Zₖ` of `U`, with `Z₀ = 1`.
See more: Hazewinkel, Formal Groups and Applications, §36.3.8,
unnumbered (paragraph following (36.1.11) recap).
Catalogue: ht-con-the-noncommutative-hopf-algebra-u-of-noncommutative-polynomi. -/
def Z (k : ℕ) : NSymm R := if h : 0 < k then FreeAlgebra.ι R ⟨k, h⟩ else 1

/-- The comultiplication of `U`, the algebra map `Zₙ ↦ Σ_{i=0}^{n} Zᵢ ⊗ Zₙ₋ᵢ`.
See more: Hazewinkel, Formal Groups and Applications, §36.3.8,
unnumbered (paragraph following (36.1.11) recap).
Catalogue: ht-con-the-noncommutative-hopf-algebra-u-of-noncommutative-polynomi. -/
def comul : NSymm R →ₐ[R] NSymm R ⊗[R] NSymm R :=
  FreeAlgebra.lift R fun k ↦ ∑ p ∈ Finset.antidiagonal (k : ℕ), Z p.1 ⊗ₜ Z p.2

/-- The counit of `U`, the algebra map `Zₙ ↦ 0` for `n ≥ 1`.
See more: Hazewinkel, Formal Groups and Applications, §36.3.8,
unnumbered (paragraph following (36.1.11) recap).
Catalogue: ht-con-the-noncommutative-hopf-algebra-u-of-noncommutative-polynomi. -/
def counit : NSymm R →ₐ[R] R := FreeAlgebra.lift R fun _ ↦ 0

end NSymm
