import Canon.RingTheory.FormalGroup.FormalAModule.Curves
import Canon.RingTheory.FormalGroup.FormalAModule.DieudonneManin
import Canon.RingTheory.FormalGroup.FormalAModule.Height
import Canon.RingTheory.FormalGroup.Logarithm
import Mathlib.RingTheory.DedekindDomain.AdicValuation
import Mathlib.RingTheory.Multiplicity

noncomputable section

universe u v

open CategoryTheory IsDedekindDomain

namespace FormalAModule

/-- The special formal `A`-module `G_π(X, Y)` over `A` for a uniformizer `π`: the formal `A`-module
with `A`-logarithm `g_π(X) = X + π⁻¹X^q + π⁻²X^{q²} + ⋯ = X + π⁻¹g_π(X^q)`, `q = #(A/𝔪_A)`. This is
the standard module `F_1^A` (`standardLog A K π 1` is `g_π`), so `π(G_π) = π`; its Witt polynomials
`w^π_{A,i}(Z) = Z_0^{qⁱ} + πZ_1^{q^{i-1}} + ⋯ + πⁱZ_i` are `RamifiedWittVector.ghostPolynomial`.
See more: Hazewinkel, Formal Groups and Applications, (25.3.16).
Catalogue: ht-con-the-special-formal-a-module-g-x-y. -/
def special (A : Type*) [CommRing A] [IsLocalRing A] [IsDomain A] (K : Type*) [Field K]
    [Algebra A K] [IsFractionRing A K] (π : A) : FormalAModule A A :=
  standard A K π 1

variable {K : Type*} [Field K] {R : Type*} [CommRing R] [Algebra K R] {Kn : Type*} [Field Kn]
  [Algebra K Kn]

/-- The coordinates `z` with ghost components `g`, for the logarithm `f = Σ aₙXⁿ` (`a₁ = 1`):
`w^F_{A,n}(z) = Σ_{i ≤ n} πⁿ a_{qⁱ} z_{n-i}^{qⁱ} = g_n` solved recursively over a `K`-algebra `R`,
`z_n = π⁻ⁿ g_n - Σ_{i < n} a_{q^{n-i}} z_i^{q^{n-i}}`.
See more: Hazewinkel, Formal Groups and Applications, (25.3.18)-(25.3.24).
Catalogue: ht-con-the-a-algebra-functor-w-f-a-and-the-universal-polynomials-l. -/
def ghostToCoord (f : PowerSeries K) (π : K) (q : ℕ) (g : ℕ → R) : ℕ → R
  | n => algebraMap K R (π⁻¹ ^ n) * g n - ∑ i : Fin n,
      algebraMap K R (PowerSeries.coeff (q ^ (n - i)) f) * ghostToCoord f π q g i ^ q ^ (n - i)
termination_by n => n
decreasing_by exact i.isLt

/-- The universal addition polynomials `L^F_n(S; T)` (`S_i = X (0, i)`, `T_i = X (1, i)`) over `K`:
`w^F_{A,n}(L^F(S; T)) = w^F_{A,n}(S) + w^F_{A,n}(T)`.
See more: Hazewinkel, Formal Groups and Applications, (25.3.18)-(25.3.24).
Catalogue: ht-con-the-a-algebra-functor-w-f-a-and-the-universal-polynomials-l. -/
def curveAddPoly (f : PowerSeries K) (π : K) (q : ℕ) : ℕ → MvPolynomial (Fin 2 × ℕ) K :=
  ghostToCoord f π q fun n ↦ MvPolynomial.rename (Prod.mk 0) (f.ramifiedWittPolynomial π q n) +
    MvPolynomial.rename (Prod.mk 1) (f.ramifiedWittPolynomial π q n)

/-- The universal multiplication polynomials `Π^F_n(S; T)` over `K`:
`w^F_{A,n}(Π^F(S; T)) = w^F_{A,n}(S) · w^F_{A,n}(T)`.
See more: Hazewinkel, Formal Groups and Applications, (25.3.18)-(25.3.24).
Catalogue: ht-con-the-a-algebra-functor-w-f-a-and-the-universal-polynomials-l. -/
def curveMulPoly (f : PowerSeries K) (π : K) (q : ℕ) : ℕ → MvPolynomial (Fin 2 × ℕ) K :=
  ghostToCoord f π q fun n ↦ MvPolynomial.rename (Prod.mk 0) (f.ramifiedWittPolynomial π q n) *
    MvPolynomial.rename (Prod.mk 1) (f.ramifiedWittPolynomial π q n)

/-- The universal sequence `Q^F(a) = (Q^F_0(a), Q^F_1(a), …)` of `a · e(t)`: `w^F_{A,n}(Q^F(a)) = a`
for all `n`; e.g. for `G_π`, `Q_0(a) = a`, `Q_1(a) = π⁻¹(a - a^q)`.
See more: Hazewinkel, Formal Groups and Applications, (25.3.18)-(25.3.24).
Catalogue: ht-con-the-a-algebra-functor-w-f-a-and-the-universal-polynomials-l. -/
def curveSMulSeq (f : PowerSeries K) (π : K) (q : ℕ) (a : K) : ℕ → K :=
  ghostToCoord f π q fun _ ↦ a

/-- The series `Σ_{i ≥ 0} π⁻ⁱ σⁱ(y) t^{qⁱ}` over `K_n`, `σ` the Frobenius of `K_n/K`, `π = π(F)`.
See more: Hazewinkel, Formal Groups and Applications, (25.3.28).
Catalogue: ht-con-artin-hasse-exponential. -/
def artinHasseLogSeries (π : K) (q : ℕ) (σ : Kn →ₐ[K] Kn) (y : Kn) : PowerSeries Kn :=
  PowerSeries.mk fun n ↦
    if q ^ Nat.log q n = n then algebraMap K Kn (π⁻¹ ^ Nat.log q n) * (σ ^ Nat.log q n) y else 0

/-- The Artin–Hasse exponential `E_F : A_n → 𝒞_q(F; A_n)`, `E_F(y) = r⁻¹(Σ π⁻ⁱσⁱ(y)t^{qⁱ})`: the
curve of `F` over `A_n ⊂ K_n` whose logarithm `f(E_F(y)(t))` is `artinHasseLogSeries π q σ y`, for
`F` of `A`-height `1` with logarithm `f` over `K` and `π = π(F)`; that it exists, is q-typical and
that `E_F` is an `A`-algebra map are results.
See more: Hazewinkel, Formal Groups and Applications, (25.3.28).
Catalogue: ht-con-artin-hasse-exponential. -/
def artinHasse {An : Type*} [CommRing An] [Algebra An Kn] (f : PowerSeries K) (π : K) (q : ℕ)
    (σ : Kn →ₐ[K] Kn) (G : MvFormalGroup An 1) (y : An) : G.Curve :=
  @Classical.epsilon _ ⟨0⟩ fun γ ↦
    γ.logCurve Kn f = artinHasseLogSeries π q σ (algebraMap An Kn y)

end FormalAModule

/-- The `A`-algebra functor `W^F_{A,∞}` of the formal `A`-module `F` with logarithm `f` over
`K ⊇ A` and `π = π(F)`: a functor `Alg_A ⥤ Alg_A`, as a set functor `B ↦ B^ℕ` acting coordinatewise
(`𝒞_q(F; B) ≅ B^ℕ`, `Σ^F xᵢ t^{qⁱ} ↦ x`), whose sum, product and `A`-structure are given by
polynomials over `A` lifting `L^F`, `Π^F` and `Q^F` (their integrality is part of the theorem).
See more: Hazewinkel, Formal Groups and Applications, (25.3.18)-(25.3.24).
Catalogue: ht-con-the-a-algebra-functor-w-f-a-and-the-universal-polynomials-l. -/
structure WittCurveFunctor (A : Type u) [CommRing A] {K : Type*} [Field K] [Algebra A K]
    (f : PowerSeries K) (π : K) (q : ℕ) where
  /-- The functor `B ↦ W^F_{A,∞}(B)`. -/
  toFunctor : CommAlgCat.{v} A ⥤ CommAlgCat.{v} A
  /-- `W^F_{A,∞}(B) ≃ B^ℕ`. -/ coord (B : CommAlgCat.{v} A) : toFunctor.obj B ≃ (ℕ → B)
  /-- `W(φ)` acts coordinatewise. -/ coord_map {B C : CommAlgCat.{v} A} (φ : B ⟶ C)
    (x : toFunctor.obj B) :
    coord C ((toFunctor.map φ).hom x) = φ.hom ∘ coord B x
  /-- `L^F_n` over `A`. -/ addPoly : ℕ → MvPolynomial (Fin 2 × ℕ) A
  /-- `Π^F_n` over `A`. -/ mulPoly : ℕ → MvPolynomial (Fin 2 × ℕ) A
  /-- `Q^F_n(a)` in `A`. -/ smulSeq : A → ℕ → A
  /-- `addPoly` lifts `L^F`. -/ map_addPoly (n : ℕ) :
    MvPolynomial.map (algebraMap A K) (addPoly n) = FormalAModule.curveAddPoly f π q n
  /-- `mulPoly` lifts `Π^F`. -/ map_mulPoly (n : ℕ) :
    MvPolynomial.map (algebraMap A K) (mulPoly n) = FormalAModule.curveMulPoly f π q n
  /-- `smulSeq a` lifts `Q^F(a)`. -/ algebraMap_smulSeq (a : A) (n : ℕ) :
    algebraMap A K (smulSeq a n) = FormalAModule.curveSMulSeq f π q (algebraMap A K a) n
  /-- `(x + y)_n = L^F_n(x; y)`. -/
  coord_add (B : CommAlgCat.{v} A) (x y : toFunctor.obj B) (n : ℕ) :
    coord B (x + y) n = MvPolynomial.aeval (fun p : Fin 2 × ℕ ↦ ![coord B x, coord B y] p.1 p.2)
      (addPoly n)
  /-- `(x y)_n = Π^F_n(x; y)`. -/
  coord_mul (B : CommAlgCat.{v} A) (x y : toFunctor.obj B) (n : ℕ) :
    coord B (x * y) n = MvPolynomial.aeval (fun p : Fin 2 × ℕ ↦ ![coord B x, coord B y] p.1 p.2)
      (mulPoly n)
  /-- `(a · 1)_n = Q^F_n(a)`. -/ coord_algebraMap (B : CommAlgCat.{v} A) (a : A) (n : ℕ) :
    coord B (algebraMap A (toFunctor.obj B) a) n = algebraMap A B (smulSeq a n)

/-- `F(X, Y)` over the Dedekind domain `A` (`K = Frac A`) is a global Lubin–Tate formal group law:
for every finite place `v`, `F` over `A_v` (the completion's integers) is the law of a formal
`A_v`-module of `A_v`-height `1` (for every uniformizer `ϖ` of `A_v`).
See more: Hazewinkel, Formal Groups and Applications, (25.8.1), §25.8.
Catalogue: ht-def-global-lubin-tate-formal-group-law. -/
def FormalGroup.FGL.IsGlobalLubinTate {A : Type*} [CommRing A] [IsDedekindDomain A] (K : Type*)
    [Field K] [Algebra A K] [IsFractionRing A K] (F : FormalGroup.FGL A) : Prop :=
  ∀ v : HeightOneSpectrum A, ∃ M : FormalAModule (v.adicCompletionIntegers K)
    (v.adicCompletionIntegers K), M.law =
      (FormalGroup.FGL.baseChange (algebraMap A (v.adicCompletionIntegers K))).obj F ∧
    ∀ ϖ, Irreducible ϖ → M.aHeight ϖ = 1

namespace ComplementaryLemmas

variable {A : Type*} [CommRing A] (K : Type*) [Field K] [Algebra A K]

/-- The series `Σ_{n ≥ 1} aₙXⁿ` over `K` with `aₙ = ∏_v π_v^{-r_v(n)}`, the product over the finite
places `v` of `A`, where `r_v(n)` is the multiplicity of `q_v = #(A/P_v)` in `n`.
See more: Hazewinkel, Formal Groups and Applications, (25.11.2)-(25.11.3).
Catalogue: ht-con-global-lubin-tate-formal-group-law. -/
def placeProductSeries (π : HeightOneSpectrum A → A) : PowerSeries K :=
  PowerSeries.mk fun n ↦ if n = 0 then 0 else
    ∏ᶠ v, (algebraMap A K (π v))⁻¹ ^ multiplicity (Nat.card (A ⧸ v.asIdeal)) n

/-- The series begins with `X`. -/
theorem constantCoeff_placeProductSeries (π : HeightOneSpectrum A → A) :
    (placeProductSeries K π).constantCoeff = 0 := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, placeProductSeries, PowerSeries.coeff_mk,
    if_pos rfl]

/-- The series begins with `X`. -/
theorem coeff_one_placeProductSeries (π : HeightOneSpectrum A → A) :
    PowerSeries.coeff 1 (placeProductSeries K π) = 1 := by
  rw [placeProductSeries, PowerSeries.coeff_mk, if_neg one_ne_zero]
  refine finprod_eq_one_of_forall_eq_one fun v ↦ ?_
  rw [multiplicity_eq_zero.2 fun h ↦ ?_, pow_zero]
  have : Nontrivial (A ⧸ v.asIdeal) := Ideal.Quotient.nontrivial_iff.2 v.isPrime.ne_top
  exact not_subsingleton (A ⧸ v.asIdeal) (Nat.card_eq_one_iff_unique.1 (Nat.dvd_one.1 h)).1

/-- The choices of (25.11.1): a generator `π_v` of the prime ideal `P_v` for every finite place `v`
of `A`. The residue fields are finite. In the source `A` is the ring of integers of a global field
of class number one.
See more: Hazewinkel, Formal Groups and Applications, (25.11.1).
Catalogue: ht-con-global-lubin-tate-formal-group-law. -/
structure GlobalUniformizers (A : Type*) [CommRing A] [IsDedekindDomain A] where
  /-- The generator `π_v` of `P_v`. -/
  gen : HeightOneSpectrum A → A
  /-- `π_v` generates `P_v`. -/
  span_gen (v : HeightOneSpectrum A) : Ideal.span {gen v} = v.asIdeal
  /-- The residue fields are finite. -/
  finite_residueField (v : HeightOneSpectrum A) : Finite (A ⧸ v.asIdeal)

end ComplementaryLemmas

namespace FormalGroup

open ComplementaryLemmas

variable {A : Type*} [CommRing A] [IsDedekindDomain A] (K : Type*) [Field K] [Algebra A K]

/-- The logarithm `f(X) = Σ_{n ≥ 1} aₙXⁿ` of (25.11.2), `aₙ = ∏_v π_v^{-r_v(n)}` over the finite
places `v`, for the chosen generators `π_v` of the `P_v`; for `A = ℤ`, `π_p = p` it is `Σ Xⁿ/n`.
See more: Hazewinkel, Formal Groups and Applications, (25.11.2)-(25.11.3).
Catalogue: ht-con-global-lubin-tate-formal-group-law. -/
def globalLubinTateLog (c : GlobalUniformizers A) : PowerSeries K :=
  placeProductSeries K c.gen

/-- The formal group law `F(X, Y) = f⁻¹(f(X) + f(Y))` over `K = Frac A` of (25.11.2), `f` the
`globalLubinTateLog`.

The source says that the coefficients of `F` lie in `A` and that `F` is a global Lubin–Tate formal
group law over `A`. This is so if places with the same residue characteristic have residue fields
with the same number of elements, as for a Galois extension of `ℚ`. Otherwise `F` may have
coefficients that are not in `A`.
See more: Hazewinkel, Formal Groups and Applications, (25.11.2)-(25.11.3).
Catalogue: ht-con-global-lubin-tate-formal-group-law. -/
def FGL.globalLubinTate (c : GlobalUniformizers A) : FGL K :=
  FGL.ofLogarithm (globalLubinTateLog K c) (constantCoeff_placeProductSeries K c.gen)
    (coeff_one_placeProductSeries K c.gen)

end FormalGroup

/-- The product `(Σ xᵢtⁱ) *_f (Σ yᵢtⁱ) = Σ aᵢ⁻¹xᵢyᵢtⁱ` of logarithms of curves, `f = Σ aᵢXⁱ`.
See more: Hazewinkel, Formal Groups and Applications, (25.11.4) Ring structure on 𝒞(F;-).
Catalogue: ht-def-global-a-algebra-structure-on-the-ring-of-curves-f-of-the-gl. -/
def PowerSeries.globalCurveMul {K L : Type*} [Field K] [CommRing L] [Algebra K L]
    (f : PowerSeries K) (x y : PowerSeries L) : PowerSeries L :=
  PowerSeries.mk fun i ↦ algebraMap K L (coeff i f)⁻¹ * coeff i x * coeff i y

namespace MvFormalGroup.Curve

variable {K B : Type*} [Field K] [CommRing B] (L : Type*) [CommRing L] [Algebra K L] [Algebra B L]
  (f : PowerSeries K) {G : MvFormalGroup B 1}

/-- `γ *_F δ = f⁻¹(Σ aᵢ⁻¹xᵢyᵢtⁱ)` on `𝒞(F; B)`, `f(γ) = Σ xᵢtⁱ`, `f(δ) = Σ yᵢtⁱ` over `L ⊇ B`: the
torsion-free formula, meaningful when `B` embeds in the `K`-algebra `L` (as `A[C; D] ⊂ K[C; D]`);
for every `A`-algebra `B` the product is `globalMulExt`.
See more: Hazewinkel, Formal Groups and Applications, (25.11.4) Ring structure on 𝒞(F;-).
Catalogue: ht-def-global-a-algebra-structure-on-the-ring-of-curves-f-of-the-gl. -/
def globalMul (γ δ : G.Curve) : G.Curve :=
  @Classical.epsilon _ ⟨0⟩ fun ε ↦
    ε.logCurve L f = PowerSeries.globalCurveMul f (γ.logCurve L f) (δ.logCurve L f)

variable (G) in
/-- The unit `e_F(t) = f⁻¹(Σ aₙtⁿ) = t` of `𝒞(F; B)`.
See more: Hazewinkel, Formal Groups and Applications, (25.11.4) Ring structure on 𝒞(F;-).
Catalogue: ht-def-global-a-algebra-structure-on-the-ring-of-curves-f-of-the-gl. -/
def globalOne : G.Curve :=
  ⟨fun _ ↦ PowerSeries.X, fun _ ↦ PowerSeries.constantCoeff_X⟩

/-- `[a]_F γ(t) = f⁻¹(a f(γ(t)))`; `a ↦ [a]_F e_F(t)` is the structure map `A → 𝒞(F; B)`: the
torsion-free formula over `L ⊇ B`; for every `A`-algebra `B` it is `globalSMulExt`.
See more: Hazewinkel, Formal Groups and Applications, (25.11.4) Ring structure on 𝒞(F;-).
Catalogue: ht-def-global-a-algebra-structure-on-the-ring-of-curves-f-of-the-gl. -/
def globalSMul {A : Type*} [CommRing A] [Algebra A K] (a : A) (γ : G.Curve) : G.Curve :=
  @Classical.epsilon _ ⟨0⟩ fun ε ↦
    ε.logCurve L f = PowerSeries.C (algebraMap K L (algebraMap A K a)) * γ.logCurve L f

end MvFormalGroup.Curve

namespace MvFormalGroup

variable {A K B : Type*} [CommRing A] [Field K] [Algebra A K] [CommRing B] [Algebra A B]

/-- The universal pair `γ_C = Σ^F_{i ≥ 1} Cᵢtⁱ`, `γ_D = Σ^F_{i ≥ 1} Dᵢtⁱ` of curves of the law `U`
(`F` over `A[C; D]`), `Cᵢ = X (0, i)`, `Dᵢ = X (1, i)`: every pair of curves of `F` over an
`A`-algebra `B` is its image under a unique `φ : A[C; D] → B` (`E_F` is bijective, (25.2.12)).
See more: Hazewinkel, Formal Groups and Applications, (25.11.4) Ring structure on 𝒞(F;-).
Catalogue: ht-def-global-a-algebra-structure-on-the-ring-of-curves-f-of-the-gl. -/
def globalUniversalPair (U : MvFormalGroup (MvPolynomial (Fin 2 × ℕ) A) 1) (j : Fin 2) :
    U.Curve :=
  U.wittCurve fun i ↦ MvPolynomial.X (j, (i : ℕ))

attribute [local instance] MvPolynomial.algebraMvPolynomial in
/-- `γ *_F δ = φ*(γ_C *_F γ_D)` on `𝒞(F; B)` for every `A`-algebra `B`, where `φ : A[C; D] → B`
sends `F` to `F` and the universal pair to `(γ, δ)` and `γ_C *_F γ_D` is the torsion-free product
over `A[C; D] ⊂ K[C; D]` (`Curve.globalMul`).
See more: Hazewinkel, Formal Groups and Applications, (25.11.4) Ring structure on 𝒞(F;-).
Catalogue: ht-def-global-a-algebra-structure-on-the-ring-of-curves-f-of-the-gl. -/
def Curve.globalMulExt (f : PowerSeries K) (U : MvFormalGroup (MvPolynomial (Fin 2 × ℕ) A) 1)
    {G : MvFormalGroup B 1} (γ δ : G.Curve) : G.Curve :=
  @Classical.epsilon _ ⟨0⟩ fun ε ↦ ∃ φ : MvPolynomial (Fin 2 × ℕ) A →ₐ[A] B,
    (∀ i, MvPowerSeries.map (φ : MvPolynomial (Fin 2 × ℕ) A →+* B) (U.toFun i) = G.toFun i) ∧
    PowerSeries.map (φ : MvPolynomial (Fin 2 × ℕ) A →+* B)
      ((U.globalUniversalPair 0).toFun 0) = γ.toFun 0 ∧
    PowerSeries.map (φ : MvPolynomial (Fin 2 × ℕ) A →+* B)
      ((U.globalUniversalPair 1).toFun 0) = δ.toFun 0 ∧
    PowerSeries.map (φ : MvPolynomial (Fin 2 × ℕ) A →+* B)
      ((Curve.globalMul (MvPolynomial (Fin 2 × ℕ) K) f (U.globalUniversalPair 0)
        (U.globalUniversalPair 1)).toFun 0) = ε.toFun 0

attribute [local instance] MvPolynomial.algebraMvPolynomial in
/-- `[a]_F γ = φ*([a]_F γ_C)` on `𝒞(F; B)` for every `A`-algebra `B`, where `φ : A[C; D] → B`
sends `F` to `F` and `γ_C` to `γ` (the `D`-variables do not enter) and `[a]_F γ_C` is the
torsion-free `f⁻¹(a f(γ_C))` over `A[C; D] ⊂ K[C; D]` (`Curve.globalSMul`).
See more: Hazewinkel, Formal Groups and Applications, (25.11.4) Ring structure on 𝒞(F;-).
Catalogue: ht-def-global-a-algebra-structure-on-the-ring-of-curves-f-of-the-gl. -/
def Curve.globalSMulExt (f : PowerSeries K) (U : MvFormalGroup (MvPolynomial (Fin 2 × ℕ) A) 1)
    {G : MvFormalGroup B 1} (a : A) (γ : G.Curve) : G.Curve :=
  @Classical.epsilon _ ⟨0⟩ fun ε ↦ ∃ φ : MvPolynomial (Fin 2 × ℕ) A →ₐ[A] B,
    (∀ i, MvPowerSeries.map (φ : MvPolynomial (Fin 2 × ℕ) A →+* B) (U.toFun i) = G.toFun i) ∧
    PowerSeries.map (φ : MvPolynomial (Fin 2 × ℕ) A →+* B)
      ((U.globalUniversalPair 0).toFun 0) = γ.toFun 0 ∧
    PowerSeries.map (φ : MvPolynomial (Fin 2 × ℕ) A →+* B)
      ((Curve.globalSMul (MvPolynomial (Fin 2 × ℕ) K) f a (U.globalUniversalPair 0)).toFun 0) =
      ε.toFun 0

end MvFormalGroup
