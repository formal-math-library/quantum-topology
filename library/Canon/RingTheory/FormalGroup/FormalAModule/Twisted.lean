import Canon.RingTheory.FormalGroup.FormalAModule.Universal
import Canon.RingTheory.FormalGroup.FormalAModule.Frobenius
import Mathlib.Data.Nat.MaxPowDiv

noncomputable section

open MvPowerSeries TensorProduct

namespace FormalAModule

variable {R : Type*} [CommRing R] {m : ℕ}

/-- `{b}` through a logarithm `f ≡ X` mod degree `2` and an endomorphism `σ`: if
`f(γ(t)) = Σ_{n ≥ 1} x_n tⁿ`, then `{b}(γ(t)) = f⁻¹(Σ_{n ≥ 1} σ^{r_q(n)}(b) x_n tⁿ)`.
See more: Hazewinkel, Formal Groups and Applications, §25.10, (25.10.6), unnumbered construction.
Catalogue: ht-con-the-operators-b-f-on-f-giving-a-functorial-a-module-structur. -/
def twistedSMulOfLog (f : Fin m → MvPowerSeries (Fin m) R) (σ : R →+* R) (q : ℕ) (b : R)
    (γ : Fin m → PowerSeries R) : Fin m → PowerSeries R :=
  fun i ↦ (compInv f i).subst fun j ↦ PowerSeries.mk fun n ↦
    (σ ^ padicValNat q n) b * PowerSeries.coeff n ((f j).subst γ)

/-- `f^σ_{q,π}` through a logarithm `f ≡ X` mod degree `2` and an endomorphism `σ`: if
`f(γ(t)) = Σ_{n ≥ 1} x_n tⁿ`, then `f^σ_{q,π}(γ(t)) = f⁻¹(Σ_{n ≥ 1} σ^{r_q(n)}(π) x_{qn} tⁿ)`.
See more: Hazewinkel, Formal Groups and Applications, §25.10, (25.10.16) The operator f^σ_{q,π}.
Catalogue: ht-def-twisted-frobenius-operator-f-q-on-q-typical-curves-of-a-twis. -/
def twistedFrobeniusOfLog (f : Fin m → MvPowerSeries (Fin m) R) (σ : R →+* R) (q : ℕ) (π : R)
    (γ : Fin m → PowerSeries R) : Fin m → PowerSeries R :=
  fun i ↦ (compInv f i).subst fun j ↦ PowerSeries.mk fun n ↦
    (σ ^ padicValNat q n) π * PowerSeries.coeff (q * n) ((f j).subst γ)

variable (R m) in
/-- The universal curve `γ_C(t) = Σ_{n ≥ 1} C_n tⁿ` over `R[C]`, `C_n = (C_n(1), …, C_n(m))ᵀ`.
See more: Hazewinkel, Formal Groups and Applications, §25.10, (25.10.6), unnumbered construction.
Catalogue: ht-con-the-operators-b-f-on-f-giving-a-functorial-a-module-structur. -/
def universalCurveC : Fin m → PowerSeries (MvPolynomial (ℕ+ × Fin m) R) :=
  fun i ↦ PowerSeries.mk fun n ↦ if h : 0 < n then MvPolynomial.X (⟨n, h⟩, i) else 0

variable {A K B B' : Type*} [CommRing A] [CommRing K] [Algebra A K] [CommRing B] [Algebra A B]
  [CommRing B']
/-- The classifying map `φ_γ : B[C] → B'` over `ψ : B → B'`, `C_n(i) ↦ coeff_n(γ_i)`: the
`B`-algebra map with `φ_γ*(γ_C) = γ` (for `γ ≡ 0` mod degree `1`).
See more: Hazewinkel, Formal Groups and Applications, §25.10, (25.10.6), unnumbered construction.
Catalogue: ht-con-the-operators-b-f-on-f-giving-a-functorial-a-module-structur. -/
def curveClassifyingMap (ψ : B →+* B') (γ : Fin m → PowerSeries B') :
    MvPolynomial (ℕ+ × Fin m) B →+* B' :=
  MvPolynomial.eval₂Hom ψ fun c ↦ PowerSeries.coeff c.1 (γ c.2)

/-- `δ = φ_γ*(u)` for `u` over `(B ⊗_A K)[C]`: some `w` over `B[C]` maps to `u` under
`b ↦ b ⊗ 1` and to `δ` under the classifying map `φ_γ`.
See more: Hazewinkel, Formal Groups and Applications, §25.10, (25.10.6), unnumbered construction.
Catalogue: ht-con-the-operators-b-f-on-f-giving-a-functorial-a-module-structur. -/
def IsTwistedPullback (ψ : B →+* B') (γ : Fin m → PowerSeries B')
    (u : Fin m → PowerSeries (MvPolynomial (ℕ+ × Fin m) (B ⊗[A] K))) (δ : Fin m → PowerSeries B') :
    Prop :=
  ∃ w : Fin m → PowerSeries (MvPolynomial (ℕ+ × Fin m) B),
    (∀ i, PowerSeries.map (MvPolynomial.map Algebra.TensorProduct.includeLeftRingHom) (w i) =
      u i) ∧ ∀ i, PowerSeries.map (curveClassifyingMap ψ γ) (w i) = δ i

/-- `φ_γ*(u)`: a `δ` with `IsTwistedPullback ψ γ u δ` (unique if `B → B ⊗_A K` is injective).
See more: Hazewinkel, Formal Groups and Applications, §25.10, (25.10.6), unnumbered construction.
Catalogue: ht-con-the-operators-b-f-on-f-giving-a-functorial-a-module-structur. -/
def twistedPullback (ψ : B →+* B') (γ : Fin m → PowerSeries B')
    (u : Fin m → PowerSeries (MvPolynomial (ℕ+ × Fin m) (B ⊗[A] K))) : Fin m → PowerSeries B' :=
  Classical.epsilon (IsTwistedPullback ψ γ u)

/-- `σ̄ : K[S] → K[S]`, the endomorphism that is `σ` on `K` and takes every `S` to `S^q`.
See more: Hazewinkel, Formal Groups and Applications, §25.10, (25.10.14) A special case.
Catalogue: ht-con-universal-twisted-formal-a-module-f-m-s-x-y. -/
def sigmaBar (m : ℕ) (σ : K →+* K) (q : ℕ) : MvPolynomial (SIdx m) K →+* MvPolynomial (SIdx m) K :=
  (MvPolynomial.map σ).comp (MvPolynomial.expand q).toRingHom

section Universal

variable (A K : Type*) [CommRing A] [Field K] [Algebra A K] (π : A) {q : ℕ} (hq : 2 ≤ q)
  (m : ℕ) (σ : K →+* K)

attribute [local instance] MvPolynomial.algebraMvPolynomial in
/-- `f^#` of (25.4.8) with `σ` replaced by `σ̄`: the series `f_g` of (10.1.2) over `A[S]` with
`g = X + Σ_{k ≥ 2, k ≠ qⁱ} S_k X^{(k)}`, `sᵢ = π⁻¹ S_{qⁱ}` and `σ̄` in place of `σ`.
See more: Hazewinkel, Formal Groups and Applications, §25.10, (25.10.14) A special case.
Catalogue: ht-con-universal-twisted-formal-a-module-f-m-s-x-y. -/
def logSharpTwisted : Fin m → MvPowerSeries (Fin m) (MvPolynomial (SIdx m) K) :=
  functionalEquationSeries (A := MvPolynomial (SIdx m) A) (sigmaBar m σ q) q hq
    (fun i ↦ (MvPolynomial.C (algebraMap A K π)⁻¹ : MvPolynomial (SIdx m) K) • .of fun r j ↦
      MvPolynomial.X (.inr (⟨q ^ (i : ℕ), hq.trans (le_self_pow (by omega) i.ne_zero)⟩, r, j)))
    fun r n ↦ coeff n (X r) + ∑ j, if h : n = Finsupp.single j (n j) ∧ 2 ≤ n j ∧
      q ^ Nat.log q (n j) ≠ n j then MvPolynomial.X (.inr (⟨n j, h.2.1⟩, r, j)) else 0

/-- `f^{S,σ̄}(X) = f^#(f^S(X))` over `K[S]`, the logarithm of `F_m^{S,σ̄}` ((25.4.9), `σ̄`).
See more: Hazewinkel, Formal Groups and Applications, §25.10, (25.10.14) A special case.
Catalogue: ht-con-universal-twisted-formal-a-module-f-m-s-x-y. -/
def logSSharpTwisted : Fin m → MvPowerSeries (Fin m) (MvPolynomial (SIdx m) K) :=
  fun i ↦ (logSharpTwisted A K π hq m σ i).subst (logS K m)

/-- `F_m^{S,σ̄}(X, Y) = f⁻¹(f(X) + f(Y))` for `f = f^{S,σ̄}`, over `K[S]`.
See more: Hazewinkel, Formal Groups and Applications, §25.10, (25.10.14) A special case.
Catalogue: ht-con-universal-twisted-formal-a-module-f-m-s-x-y. -/
def lawSTwisted : Fin m → MvPowerSeries (Fin 2 × Fin m) (MvPolynomial (SIdx m) K) :=
  lawOfLog (logSSharpTwisted A K π hq m σ)

/-- `{a}γ_C = f⁻¹(Σ σ̄^{r_q(n)}(a) x_n tⁿ)` for `F_m^{S,σ̄}` over `K[S; C]` (`σ̄ = σ` on `a ∈ A`).
See more: Hazewinkel, Formal Groups and Applications, §25.10, (25.10.14) A special case.
Catalogue: ht-con-universal-twisted-formal-a-module-f-m-s-x-y. -/
def smulSTwisted (a : A) : Fin m → PowerSeries (MvPolynomial (SCIdx m) K) :=
  twistedSMulOfLog (fun j ↦ MvPowerSeries.map (MvPolynomial.rename Sum.inl).toRingHom
    (logSSharpTwisted A K π hq m σ j)) (MvPolynomial.map σ) q (.C (algebraMap A K a))
    (universalCurve K m)

end Universal

end FormalAModule

namespace FormalGroup.TwistedMatrixLog

open FormalAModule

variable {A K : Type*} [CommRing A] [CommRing K] [Algebra A K] {D : TwistedLubinTate.Data A K}
  {B : Type*} [CommRing B] [Algebra A B] [Module.IsTorsionFree A B] {m : ℕ}
  (T : TwistedMatrixLog D B m) {B' : Type*} [CommRing B'] (ψ : B →+* B')

/-- The logarithm `f` with coefficients in `(B ⊗_A K)[C]`.
See more: Hazewinkel, Formal Groups and Applications, §25.10, (25.10.6), unnumbered construction.
Catalogue: ht-con-the-operators-b-f-on-f-giving-a-functorial-a-module-structur. -/
def logC : Fin m → MvPowerSeries (Fin m) (MvPolynomial (ℕ+ × Fin m) (B ⊗[A] K)) :=
  fun j ↦ MvPowerSeries.map MvPolynomial.C (T.log j)

/-- `{b}_F γ = φ_γ*({b}_F γ_C)` for `γ` over a `B`-algebra `ψ : B → B'`, `b ∈ B`, where
`{b}_F γ_C = f⁻¹(Σ σ_B^{r_q(n)}(b) x_n tⁿ)`, `f(γ_C(t)) = Σ x_n tⁿ` over `(B ⊗_A K)[C]`.
See more: Hazewinkel, Formal Groups and Applications, §25.10, (25.10.6), unnumbered construction.
Catalogue: ht-con-the-operators-b-f-on-f-giving-a-functorial-a-module-structur. -/
def smulCurve (b : B) (γ : Fin m → PowerSeries B') : Fin m → PowerSeries B' :=
  twistedPullback ψ γ (twistedSMulOfLog T.logC (MvPolynomial.map T.σB) D.q
    (MvPolynomial.C (b ⊗ₜ[A] (1 : K))) (universalCurveC _ m))

/-- `i^{σ,q}_π γ = φ_γ*(f⁻¹(Σ_{i ≥ 0} x_{qⁱ} t^{qⁱ}))`, `f(γ_C(t)) = Σ x_n tⁿ` over `(B ⊗_A K)[C]`.
See more: Hazewinkel, Formal Groups and Applications, §25.10, (25.10.15) q-typification.
Catalogue: ht-def-p-typical-curve. -/
def qTypification (γ : Fin m → PowerSeries B') : Fin m → PowerSeries B' :=
  twistedPullback ψ γ (typificationOfLog T.logC D.q (universalCurveC _ m))

/-- `𝒞_q(F; B')`, the q-typical curves: `γ = φ_γ*(i^{σ,q}_π γ_C)`, i.e. `i^{σ,q}_π γ = γ`.
See more: Hazewinkel, Formal Groups and Applications, §25.10, (25.10.15) q-typification.
Catalogue: ht-def-p-typical-curve. -/
def qTypicalCurves : Set (Fin m → PowerSeries B') :=
  {γ | IsTwistedPullback ψ γ (typificationOfLog T.logC D.q (universalCurveC _ m)) γ}

/-- `f^σ_{q,π} γ = φ_γ*(f⁻¹(Σ σ^{r_q(n)}(π) x_{qn} tⁿ))`, `f(γ_C(t)) = Σ x_n tⁿ` over
`(B ⊗_A K)[C]`; the source applies it to q-typical `γ`.
See more: Hazewinkel, Formal Groups and Applications, §25.10, (25.10.16) The operator f^σ_{q,π}.
Catalogue: ht-def-twisted-frobenius-operator-f-q-on-q-typical-curves-of-a-twis. -/
def twistedFrobenius (γ : Fin m → PowerSeries B') : Fin m → PowerSeries B' :=
  twistedPullback ψ γ (twistedFrobeniusOfLog T.logC (MvPolynomial.map T.σB) D.q
    (MvPolynomial.C (1 ⊗ₜ[A] algebraMap A K D.π)) (universalCurveC _ m))

end FormalGroup.TwistedMatrixLog

universe u

variable {A K : Type*} [CommRing A] [CommRing K] [Algebra A K]

/-- See more: Hazewinkel, Formal Groups and Applications, §25.10,
Catalogue: ht-def-twisted-formal-a-module. -/
structure TwistedFormalAModule (D : FormalGroup.TwistedLubinTate.Data A K) (B' : Type u)
    [CommRing B'] [Algebra A B'] (m : ℕ) where
  /-- The ring `B` of (25.10.3). -/ B : Type u
  /-- `B` is a commutative ring. -/ [commRing : CommRing B]
  /-- `B` is an `A`-algebra. -/ [algebra : Algebra A B]
  /-- `B` is `A`-torsion free. -/ [isTorsionFree : Module.IsTorsionFree A B]
  /-- The data `σ_B`, `b_i`, `f` of (25.10.3). -/ T : FormalGroup.TwistedMatrixLog D B m
  /-- The base change `φ : B → B'`. -/ φ : B →ₐ[A] B'
  /-- The law `φ*F(X, Y)` over `B'`. -/ law : MvFormalGroup B' m
  /-- `law = φ_* w` for a lift `w` over `B` of `f⁻¹(f(X) + f(Y))` over `B ⊗_A K`. -/
  law_eq : ∃ w : Fin m → MvPowerSeries (Fin 2 × Fin m) B,
    (∀ i, MvPowerSeries.map Algebra.TensorProduct.includeLeftRingHom (w i) = T.law i) ∧
      ∀ i, MvPowerSeries.map (φ : B →+* B') (w i) = law.toFun i

attribute [instance] TwistedFormalAModule.commRing TwistedFormalAModule.algebra
  TwistedFormalAModule.isTorsionFree

/-- `{a}_{φ*F} γ = {a}_F γ` for `γ` over a `B'`-algebra `ψ : B' → B''`, a `B`-algebra via `ψ ∘ φ`.
See more: Hazewinkel, Formal Groups and Applications, §25.10,
Catalogue: ht-def-twisted-formal-a-module. -/
def TwistedFormalAModule.smulCurve {D : FormalGroup.TwistedLubinTate.Data A K} {B' : Type u}
    [CommRing B'] [Algebra A B'] {m : ℕ} (M : TwistedFormalAModule D B' m) (a : A) {B'' : Type*}
    [CommRing B''] (ψ : B' →+* B'') (γ : Fin m → PowerSeries B'') : Fin m → PowerSeries B'' :=
  M.T.smulCurve (ψ.comp (M.φ : M.B →+* B')) (algebraMap A M.B a) γ
