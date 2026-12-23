import Canon.RingTheory.FormalGroup.FormalAModule.Frobenius
import Mathlib.NumberTheory.Padics.PadicIntegers
import Mathlib.RingTheory.WittVector.Defs

noncomputable section

namespace PowerSeries

variable (R : Type*) [CommRing R]

/-- The ramified Witt polynomial `w_n^{F,π}(Z) = Σ_{i ≤ n} πⁿ a_{qⁱ} Z_{n-i}^{qⁱ}`, `a_k` the
coefficient of `X^k` in the logarithm `f` of `F` (so `a₁ = 1`); it has coefficients in `A`.
See more: Hazewinkel, Formal Groups and Applications, (25.3.2)-(25.3.4).
Catalogue: ht-con-ramified-witt-vectors. -/
def ramifiedWittPolynomial {R : Type*} [CommRing R] (f : PowerSeries R) (π : R) (q n : ℕ) :
    MvPolynomial ℕ R :=
  ∑ i ∈ Finset.range (n + 1),
    MvPolynomial.C (π ^ n * coeff (q ^ i) f) * MvPolynomial.X (n - i) ^ q ^ i

/-- `R_q(L)`: the series `Σ_{i ≥ 0} xᵢ t^{qⁱ}` over `L = B ⊗_A K`, with coefficientwise addition and
scalars (`a · Σ xᵢ t^{qⁱ} = Σ a xᵢ t^{qⁱ}`).
See more: Hazewinkel, Formal Groups and Applications, (25.3.2)-(25.3.4).
Catalogue: ht-con-ramified-witt-vectors. -/
def qSeries (q : ℕ) : Submodule R (PowerSeries R) where
  carrier := {x | ∀ n, q ^ Nat.log q n ≠ n → coeff n x = 0}
  add_mem' hx hy n hn := by rw [map_add, hx n hn, hy n hn, add_zero]
  zero_mem' _ _ := map_zero _
  smul_mem' c x hx n hn := by rw [coeff_smul, hx n hn, smul_zero]

variable {R}

/-- The twisted product `(Σ xᵢ t^{qⁱ}) ⋆_π (Σ yᵢ t^{qⁱ}) = Σ πⁱ xᵢ yᵢ t^{qⁱ}` of `R_{q,π}(L)` (other
coefficients of the factors are ignored).
See more: Hazewinkel, Formal Groups and Applications, (25.3.2)-(25.3.4).
Catalogue: ht-con-ramified-witt-vectors. -/
def ramifiedMul (π : R) (q : ℕ) (x y : PowerSeries R) : PowerSeries R :=
  mk fun n ↦ if q ^ Nat.log q n = n then π ^ Nat.log q n * coeff n x * coeff n y else 0

/-- The unit `Σ_{i ≥ 0} π⁻ⁱ t^{qⁱ}` of `R_{q,π}(L)`, for `π` a unit of `L`.
See more: Hazewinkel, Formal Groups and Applications, (25.3.2)-(25.3.4).
Catalogue: ht-con-ramified-witt-vectors. -/
def ramifiedOne (π : Rˣ) (q : ℕ) : PowerSeries R :=
  mk fun n ↦ if q ^ Nat.log q n = n then ((π⁻¹ ^ Nat.log q n : Rˣ) : R) else 0

end PowerSeries

namespace MvFormalGroup

variable {B : Type*} [CommRing B]

/-- `E_F(b₁, b₂, …) = Σ^F_{n ≥ 1} b_n tⁿ` in a one-dimensional law `F`: the coefficient of `tⁿ` is
that of the finite `F`-sum over `k ≤ n`. Via `E_F`, `W_F(B) = B^{ℕ₊}` is identified with `𝒞(F; B)`.
See more: Hazewinkel, Formal Groups and Applications, Definition (25.2.12).
Catalogue: ht-def-q-typical-witt-vectors. -/
def wittCurve (G : MvFormalGroup B 1) (b : ℕ+ → B) : G.Curve :=
  ⟨fun i ↦ PowerSeries.mk fun n ↦ PowerSeries.coeff n ((go n).toFun i), fun i ↦ by
    rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, PowerSeries.coeff_mk,
      PowerSeries.coeff_zero_eq_constantCoeff_apply]
    exact (go 0).constantCoeff_eq_zero i⟩
where
  /-- The `F`-sum `Σ^F_{n ≤ k} b_n tⁿ`.
  See more: Hazewinkel, Formal Groups and Applications, Definition (25.2.12).
  Catalogue: ht-def-q-typical-witt-vectors. -/
  go : ℕ → G.Curve
    | 0 => 0
    | k + 1 => go k + ⟨fun _ ↦ PowerSeries.C (b k.succPNat) * PowerSeries.X ^ (k + 1),
        fun _ ↦ by
          simp only [map_mul, PowerSeries.constantCoeff_C, map_pow, PowerSeries.constantCoeff_X,
            zero_pow (Nat.succ_ne_zero k), mul_zero]⟩

/-- The group law of `W_F(B) = B^{ℕ₊}` transported along `E_F`: `b +_{W_F} c` is the `d` with
`E_F(d) = E_F(b) +_F E_F(c)` (unique and existing since `E_F` is bijective, a result).
See more: Hazewinkel, Formal Groups and Applications, Definition (25.2.12).
Catalogue: ht-def-q-typical-witt-vectors. -/
def wittAdd (G : MvFormalGroup B 1) (b c : ℕ+ → B) : ℕ+ → B :=
  Classical.epsilon fun d ↦ G.wittCurve d = G.wittCurve b + G.wittCurve c

variable {K : Type*} [CommRing K]

/-- `f(γ(t)) ∈ L⟦t⟧` for a logarithm `f` over `K` and a curve `γ` over `B`.
See more: Hazewinkel, Formal Groups and Applications, (25.3.5)-(25.3.8).
Catalogue: ht-con-ramified-witt-vector-ring-structure. -/
def Curve.logCurve (L : Type*) [CommRing L] [Algebra K L] [Algebra B L] (f : PowerSeries K)
    {G : MvFormalGroup B 1} (γ : G.Curve) : PowerSeries L :=
  (PowerSeries.map (algebraMap K L) f).subst (PowerSeries.map (algebraMap B L) (γ.toFun 0))

/-- `γ ⋆_F δ = f⁻¹(f(γ) ⋆_π f(δ))` on q-typical curves over a torsion-free `B ⊂ L = B ⊗_A K`: the
curve over `B` whose logarithm is `Σ πⁱ xᵢ yᵢ t^{qⁱ}`, where `f(γ) = Σ xᵢ t^{qⁱ}`,
`f(δ) = Σ yᵢ t^{qⁱ}`.
See more: Hazewinkel, Formal Groups and Applications, (25.3.5)-(25.3.8).
Catalogue: ht-con-ramified-witt-vector-ring-structure. -/
def Curve.ramifiedMul (L : Type*) [CommRing L] [Algebra K L] [Algebra B L] (f : PowerSeries K)
    (π : K) (q : ℕ) {G : MvFormalGroup B 1} (γ δ : G.Curve) : G.Curve :=
  @Classical.epsilon _ ⟨0⟩ fun ε ↦ ε.logCurve L f =
    PowerSeries.ramifiedMul (algebraMap K L π) q (γ.logCurve L f) (δ.logCurve L f)

end MvFormalGroup

namespace MvFormalAModule

variable {A : Type*} (K : Type*) [CommRing A] [Field K] [Algebra A K] (π : A) {q : ℕ}
  (hq : 2 ≤ q) {B : Type*} [CommRing B] [Algebra A B]

/-- `W^q_{F,∞}(B) ⊆ W_F(B) = B^{ℕ₊}`: the image of the projector `E_F⁻¹ e^q_F E_F`, i.e. the `b`
with `E_F(b) = Σ^F b_n tⁿ` q-typical; a subgroup for the law `MvFormalGroup.wittAdd` of `W_F(B)`.
For `F = 𝔾̂_m`, `q = p` it is `W_{p^∞}`.
See more: Hazewinkel, Formal Groups and Applications, Definition (25.2.12).
Catalogue: ht-def-q-typical-witt-vectors. -/
def qTypicalWittVectors (M : MvFormalAModule A B 1) : Set (ℕ+ → B) :=
  {b | M.law.wittCurve b ∈ M.qTypicalCurves K π hq}

/-- The `A`-module structure `a · γ(t) = [a]_F(γ(t))` on curves (for `B ⊗_A K`-valued logarithms,
`f⁻¹(a f(γ))`; for general `B` it is the pullback `φ*(a · γ_D)` of the universal example).
See more: Hazewinkel, Formal Groups and Applications, (25.3.12)-(25.3.14).
Catalogue: ht-con-extension-of-the-multiplication-and-a-module-structure-on-q. -/
def curveSMul {m : ℕ} (M : MvFormalAModule A B m) (a : A) (γ : M.law.Curve) : M.law.Curve :=
  ⟨fun i ↦ (M.smul a i).subst γ.toFun, fun i ↦ MvPowerSeries.constantCoeff_subst_eq_zero
    (MvPowerSeries.hasSubst_of_constantCoeff_zero γ.constantCoeff_eq_zero)
    γ.constantCoeff_eq_zero (M.constantCoeff_smul a i)⟩

/-- The universal pair `γ_C = e^q_F(Σ^F Cᵢ t^{qⁱ})`, `γ_D = e^q_F(Σ^F Dᵢ t^{qⁱ})` over
`A[C; D]`, `Cᵢ = X (0, i)`, `Dᵢ = X (1, i)`, for `U` the formal `A`-module `F` over `A[C; D]`.
See more: Hazewinkel, Formal Groups and Applications, (25.3.12)-(25.3.14).
Catalogue: ht-con-extension-of-the-multiplication-and-a-module-structure-on-q. -/
def universalPair (U : MvFormalAModule A (MvPolynomial (Fin 2 × ℕ) A) 1) (j : Fin 2) :
    U.law.Curve :=
  U.qTypification K π hq (U.law.wittToCurve hq fun i ↦ MvPolynomial.X (j, i))

attribute [local instance] MvPolynomial.algebraMvPolynomial in
/-- `γ ⋆_F δ = φ*(γ_C ⋆_F γ_D)` on `𝒞_q(F; B)` for any `A`-algebra `B`, where `φ : A[C; D] → B`
sends `F` to `F` and the universal pair to `(γ, δ)` (unique, by universality) and `γ_C ⋆_F γ_D` is
the torsion-free product over `A[C; D] ⊂ K[C; D]` (`MvFormalGroup.Curve.ramifiedMul`).
See more: Hazewinkel, Formal Groups and Applications, (25.3.12)-(25.3.14).
Catalogue: ht-con-extension-of-the-multiplication-and-a-module-structure-on-q. -/
def ramifiedMulExt (f : PowerSeries K) (U : MvFormalAModule A (MvPolynomial (Fin 2 × ℕ) A) 1)
    (M : MvFormalAModule A B 1) (γ δ : M.law.Curve) : M.law.Curve :=
  @Classical.epsilon _ ⟨0⟩ fun ε ↦ ∃ φ : MvPolynomial (Fin 2 × ℕ) A →ₐ[A] B,
    (∀ i, MvPowerSeries.map (φ : MvPolynomial (Fin 2 × ℕ) A →+* B) (U.law.toFun i) =
      M.law.toFun i) ∧
    PowerSeries.map (φ : MvPolynomial (Fin 2 × ℕ) A →+* B)
      ((U.universalPair K π hq 0).toFun 0) = γ.toFun 0 ∧
    PowerSeries.map (φ : MvPolynomial (Fin 2 × ℕ) A →+* B)
      ((U.universalPair K π hq 1).toFun 0) = δ.toFun 0 ∧
    PowerSeries.map (φ : MvPolynomial (Fin 2 × ℕ) A →+* B)
      ((MvFormalGroup.Curve.ramifiedMul (MvPolynomial (Fin 2 × ℕ) K) f (algebraMap A K π) q
        (U.universalPair K π hq 0) (U.universalPair K π hq 1)).toFun 0) = ε.toFun 0

end MvFormalAModule

namespace PadicInt

variable (p : ℕ) [Fact p.Prime]

/-- The logarithm `f(X) = Σ_{i ≥ 0} p⁻ⁱ X^{pⁱ}` over `ℚ_p` of the law `F` of §15.4.
See more: Hazewinkel, Formal Groups and Applications, §15.4, formula (15.4.5).
Catalogue: ht-con-multiplication-of-p-typical-curves-in-f-over-z-p. -/
def hazewinkelLog : PowerSeries ℚ_[p] :=
  PowerSeries.mk fun n ↦ if p ^ Nat.log p n = n then (p : ℚ_[p])⁻¹ ^ Nat.log p n else 0

/-- The law `F(X, Y) = f⁻¹(f(X) + f(Y))` over `ℤ_p`: a law over `ℤ_p` whose logarithm over `ℚ_p`
is `hazewinkelLog p` (chosen; that it exists is the functional equation lemma).
See more: Hazewinkel, Formal Groups and Applications, §15.4, formula (15.4.5).
Catalogue: ht-con-multiplication-of-p-typical-curves-in-f-over-z-p. -/
def hazewinkelLaw : MvFormalGroup ℤ_[p] 1 :=
  @Classical.epsilon _ ⟨MvFormalGroup.additive _ 1⟩ fun G ↦
    (hazewinkelLog p).subst (MvPowerSeries.map (algebraMap ℤ_[p] ℚ_[p]) (G.toFun 0)) =
      (hazewinkelLog p).subst (MvPowerSeries.X (0, 0) : MvPowerSeries (Fin 2 × Fin 1) ℚ_[p]) +
        (hazewinkelLog p).subst (MvPowerSeries.X (1, 0) : MvPowerSeries (Fin 2 × Fin 1) ℚ_[p])

/-- `γ · δ = f⁻¹(Σ pⁱ cᵢ dᵢ t^{pⁱ})` on `𝒞_p(F; ℤ_p)`, `f(γ) = Σ cᵢ t^{pⁱ}`, `f(δ) = Σ dᵢ t^{pⁱ}`.
See more: Hazewinkel, Formal Groups and Applications, §15.4, formula (15.4.5).
Catalogue: ht-con-multiplication-of-p-typical-curves-in-f-over-z-p. -/
def pTypicalCurveMul (γ δ : (hazewinkelLaw p).Curve) : (hazewinkelLaw p).Curve :=
  MvFormalGroup.Curve.ramifiedMul ℚ_[p] (hazewinkelLog p) (p : ℚ_[p]) p γ δ

/-- `Λ_F(a) = f⁻¹(a f(t))` for `a ∈ ℤ_p`: the curve over `ℤ_p` with logarithm `a f(t)`.
See more: Hazewinkel, Formal Groups and Applications, §15.4, formula (15.4.9).
Catalogue: ht-con-the-ring-homomorphism-lambda-f-z-p-c-p-f-z-p. -/
def toPTypicalCurve (a : ℤ_[p]) : (hazewinkelLaw p).Curve :=
  @Classical.epsilon _ ⟨0⟩ fun c ↦
    c.logCurve ℚ_[p] (hazewinkelLog p) = algebraMap ℤ_[p] ℚ_[p] a • hazewinkelLog p

end PadicInt

/-- The valuation `v(b) ∈ ℕ ∪ {∞}` on `W_{p^∞}(R) = 𝕎 R`: the least `k` with `b_k ≠ 0` (so
`b₀ = ⋯ = b_{k-1} = 0`), and `v(0) = ∞`. The source takes `R` a perfect field of characteristic `p`.
See more: Hazewinkel, Formal Groups and Applications, Valuation (17.4.12)-(17.4.13).
Catalogue: ht-def-p-adic-valuation-on-p-typical-witt-vectors. -/
def WittVector.order {p : ℕ} {R : Type*} [CommRing R] (b : WittVector p R) : ℕ∞ :=
  ⨅ (n : ℕ) (_ : b.coeff n ≠ 0), (n : ℕ∞)
