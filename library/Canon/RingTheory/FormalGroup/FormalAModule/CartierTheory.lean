import Canon.RingTheory.FormalGroup.FormalAModule.CartierRing
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.RingTheory.PowerSeries.Expand

noncomputable section

universe u v

open IsLocalRing MvPowerSeries TensorProduct CategoryTheory

namespace FormalAModule

variable {K : Type*} [CommRing K] {m : ℕ}

/-- The coefficient matrices `a_k` of `f_b(X) = Σ_k a_k X^{q^k}`: `a_0 = 1`, `a_{k+1} = b σ(a_k)`,
so `a_k = b σ(b) ⋯ σ^{k-1}(b)`.
See more: Hazewinkel, Formal Groups and Applications, §13.4, (13.4.1)-(13.4.3).
Catalogue: ht-con-the-endomorphism-of-a-higher-dimensional-generalized-lubin-t. -/
def genLubinTateLogCoeff (σ : K →+* K) (b : Matrix (Fin m) (Fin m) K) :
    ℕ → Matrix (Fin m) (Fin m) K
  | 0 => 1
  | k + 1 => b * (genLubinTateLogCoeff σ b k).map σ

/-- The logarithm `f_b(X) = X + b σ_* f_b(X^q)` of the generalized Lubin–Tate law `F_b`: the
`i`-th component has coefficient `(a_k)_{ij}` at `X_j^{q^k}` and `0` at every other monomial.
See more: Hazewinkel, Formal Groups and Applications, §13.4, (13.4.1)-(13.4.3).
Catalogue: ht-con-the-endomorphism-of-a-higher-dimensional-generalized-lubin-t. -/
def genLubinTateLog (σ : K →+* K) (q : ℕ) (b : Matrix (Fin m) (Fin m) K) (i : Fin m) :
    MvPowerSeries (Fin m) K := fun n ↦
  ∑ j, if n = Finsupp.single j (q ^ Nat.log q (n j)) then
    genLubinTateLogCoeff σ b (Nat.log q (n j)) i j else 0

/-- The endomorphism `f⁻¹(α f(X))` with logarithm `f` and matrix `α`: `(α f)_j = Σ_k α_{jk} f_k`.
See more: Hazewinkel, Formal Groups and Applications, §13.4, (13.4.4)-(13.4.5).
Catalogue: ht-con-the-endomorphism-m-of-a-higher-dimensional-generalized-lubin. -/
def matrixSmulOfLog (f : Fin m → MvPowerSeries (Fin m) K) (α : Matrix (Fin m) (Fin m) K) :
    Fin m → MvPowerSeries (Fin m) K :=
  fun i ↦ (compInv f i).subst fun j ↦ ∑ k, α j k • f k

variable {A : Type*} [CommRing A] [Algebra A K]

/-- The data of (13.4.1) over functional equation data `D` (`𝔞 = πA`, `π⁻¹ ∈ K`): `σ(π) = π` and
an `m × m` matrix `D` over `A` with `σ_*(D) = D`; then `b = π⁻¹ D`.
See more: Hazewinkel, Formal Groups and Applications, §13.4, (13.4.1)-(13.4.3).
Catalogue: ht-con-the-endomorphism-of-a-higher-dimensional-generalized-lubin-t. -/
structure LubinTatePiData (D : FormalGroup.TwistedLubinTate.Data A K) (m : ℕ) where
  /-- The matrix `D`. -/ mat : Matrix (Fin m) (Fin m) A
  /-- `σ(π) = π`. -/ σ_π : D.σ (algebraMap A K D.π) = algebraMap A K D.π
  /-- `σ_*(D) = D`. -/ σ_mat : (mat.map (algebraMap A K)).map D.σ = mat.map (algebraMap A K)

variable {D : FormalGroup.TwistedLubinTate.Data A K}

/-- The logarithm `f_b` of `F_b` for `b = π⁻¹ D`: `f_b(X) = X + π⁻¹ D σ_* f_b(X^q)`.
See more: Hazewinkel, Formal Groups and Applications, §13.4, (13.4.1)-(13.4.3).
Catalogue: ht-con-the-endomorphism-of-a-higher-dimensional-generalized-lubin-t. -/
def LubinTatePiData.log (E : LubinTatePiData D m) : Fin m → MvPowerSeries (Fin m) K :=
  genLubinTateLog D.σ D.q (((D.isUnit_π.unit⁻¹ : Kˣ) : K) • E.mat.map (algebraMap A K))

/-- The endomorphism `[π](X) = f_b⁻¹(π f_b(X))` of `F_b`, `b = π⁻¹ D` (over `K`; it has
coefficients in `A` and `[π](X) ≡ D X^q mod π`, results).
See more: Hazewinkel, Formal Groups and Applications, §13.4, (13.4.1)-(13.4.3).
Catalogue: ht-con-the-endomorphism-of-a-higher-dimensional-generalized-lubin-t. -/
def LubinTatePiData.piEndo (E : LubinTatePiData D m) : Fin m → MvPowerSeries (Fin m) K :=
  smulOfLog E.log (algebraMap A K D.π)

/-- The data of (13.4.4) (those of (13.3.1)): `σ = id` (so `a ≡ a^q mod π`), an exponent
`q' = q^r`, `r ≥ 1`, and an `m × m` matrix `M = π U` over `A` with `U` invertible over `A`, i.e.
`π⁻¹ M` invertible; then `b = M⁻¹ = π⁻¹ U⁻¹`.
See more: Hazewinkel, Formal Groups and Applications, §13.4, (13.4.4)-(13.4.5).
Catalogue: ht-con-the-endomorphism-m-of-a-higher-dimensional-generalized-lubin. -/
structure LubinTateMData (D : FormalGroup.TwistedLubinTate.Data A K) (m : ℕ) where
  /-- `σ = id`. -/ σ_eq : D.σ = RingHom.id K
  /-- The exponent `q' = q^r`. -/ r : ℕ
  /-- `r ≥ 1`. -/ one_le_r : 1 ≤ r
  /-- The matrix `M`. -/ mat : Matrix (Fin m) (Fin m) A
  /-- `M = π U` with `U` invertible over `A`. -/
  exists_unit : ∃ U : Matrix (Fin m) (Fin m) A, IsUnit U.det ∧ mat = D.π • U

/-- The logarithm `f_b(X) = X + M⁻¹ f_b(X^{q'})` of `F_b`, `b = M⁻¹`, `σ = id`, `q' = q^r`.
See more: Hazewinkel, Formal Groups and Applications, §13.4, (13.4.4)-(13.4.5).
Catalogue: ht-con-the-endomorphism-m-of-a-higher-dimensional-generalized-lubin. -/
def LubinTateMData.log (E : LubinTateMData D m) : Fin m → MvPowerSeries (Fin m) K :=
  genLubinTateLog (RingHom.id K) (D.q ^ E.r) (E.mat.map (algebraMap A K))⁻¹

/-- The endomorphism `[M](X) = f_b⁻¹(M f_b(X))` of `F_b`, `b = M⁻¹` (over `K`; it has coefficients
in `A`, `[M](X) ≡ X^{q'} mod π` and `[M](X) ≡ MX` mod degree `2`, results).
See more: Hazewinkel, Formal Groups and Applications, §13.4, (13.4.4)-(13.4.5).
Catalogue: ht-con-the-endomorphism-m-of-a-higher-dimensional-generalized-lubin. -/
def LubinTateMData.mEndo (E : LubinTateMData D m) : Fin m → MvPowerSeries (Fin m) K :=
  matrixSmulOfLog E.log (E.mat.map (algebraMap A K))

end FormalAModule

namespace MvFormalGroup.Curve

variable {B : Type*} [CommRing B] {n : ℕ} {F : MvFormalGroup B n}

/-- The Verschiebung `V_q γ(t) = γ(t^q)` on curves.
See more: Hazewinkel, Formal Groups and Applications, §30.3, (30.3.15).
Catalogue: ht-con-setup-for-lifting-a-finite-a-height-formal-a-module-from-a-p. -/
def verschiebung (q : ℕ) (hq : q ≠ 0) (γ : F.Curve) : F.Curve :=
  ⟨fun i ↦ PowerSeries.expand q hq (γ.toFun i), fun i ↦ by
    rw [PowerSeries.constantCoeff_expand, γ.constantCoeff_eq_zero]⟩

/-- The operator `⟨b⟩γ(t) = γ(bt)` on curves.
See more: Hazewinkel, Formal Groups and Applications, §30.3, (30.3.15).
Catalogue: ht-con-setup-for-lifting-a-finite-a-height-formal-a-module-from-a-p. -/
def rescale (b : B) (γ : F.Curve) : F.Curve :=
  ⟨fun i ↦ PowerSeries.rescale b (γ.toFun i), fun i ↦ by
    rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, PowerSeries.coeff_rescale, pow_zero,
      one_mul, PowerSeries.coeff_zero_eq_constantCoeff_apply, γ.constantCoeff_eq_zero]⟩

end MvFormalGroup.Curve

namespace MvFormalAModule

variable {A : Type u} [CommRing A] [IsDomain A] [IsDiscreteValuationRing A]
  [Finite (ResidueField A)] (K : Type*) [Field K] [Algebra A K] [IsFractionRing A K] {π : A}
  (hπ : Irreducible π) {q : ℕ} (hq : 2 ≤ q) (W : RamifiedWittVectorFunctor.{u, v} A π q)
  (l : Type v) [Field l] [PerfectField l] [Algebra A l] [Algebra (ResidueField A) l]
  [IsScalarTower A (ResidueField A) l] {m : ℕ}

/-- The set-up (30.3.15): `A` a discrete valuation ring with uniformizer `π`, finite residue field
`k` of `q` elements and quotient field `K` (§30), `l` a perfect extension of `k`, `Γ` a formal
`A`-module over `l` of finite `A`-height, `B = W_∞(l)` with Frobenius `σ = f_π`, and
`M = 𝒞_q(Γ; l)` as a `B`-module: `M` is identified with the q-typical curves of `Γ`, additively, so
that `[b] = (b, 0, 0, …)` acts as `⟨b⟩`, `V_q w` acts as `V_q ∘ w ∘ F_π` (so `w` acts as
`Σ_i V_q^i ⟨w_i⟩ F_π^i`), `η = F_π` and `ζ = V_q`. The `A`-height is that of (29.7.1), the dimension
over `l` of `𝒞_q(Γ; l)/[π]𝒞_q(Γ; l)`; `A` may have characteristic `p`, where `[p] = 0` and the
height of the law says nothing. That `M` is free of finite rank and satisfies (30.2.19) are results.
See more: Hazewinkel, Formal Groups and Applications, §30.3, (30.3.15).
Catalogue: ht-con-setup-for-lifting-a-finite-a-height-formal-a-module-from-a-p. -/
structure CurveLiftingSetup (Γ : MvFormalAModule A l m)
    (M : Type*) [AddCommGroup M] [Module (W.toFunctor.obj (CommAlgCat.of A l)) M] where
  /-- `k` has `q` elements. -/ card_residueField : Nat.card (ResidueField A) = q
  /-- `Γ` has finite `A`-height. -/ finiteHeight : Γ.aHeight K hπ ≠ ⊤
  /-- The identification `M → 𝒞_q(Γ; l)`. -/ toCurve : M → Γ.law.Curve
  /-- It is injective. -/ injective : Function.Injective toCurve
  /-- Its image is `𝒞_q(Γ; l)`. -/ range_eq : Set.range toCurve = Γ.qTypicalCurves K π hq
  /-- It is additive. -/ map_add (x y : M) : toCurve (x + y) = toCurve x + toCurve y
  /-- The `σ`-semilinear `η`. -/
  η : M →ₛₗ[((W.frobenius.app (CommAlgCat.of A l)).hom.toRingHom)] M
  /-- `η = F_π`. -/ toCurve_η (x : M) : toCurve (η x) = Γ.frobenius K π hq (toCurve x)
  /-- The additive `ζ`. -/ ζ : M →+ M
  /-- `ζ = V_q`. -/
  toCurve_ζ (x : M) : toCurve (ζ x) = (toCurve x).verschiebung q (by omega)
  /-- `[b]` acts as `⟨b⟩`. -/
  toCurve_teichmuller (b : l) (x : M) : toCurve
    ((W.coord (CommAlgCat.of A l)).symm (fun k ↦ if k = 0 then b else 0) • x) =
      (toCurve x).rescale b
  /-- `V_q w` acts as `V_q ∘ w ∘ F_π`. -/
  verschiebung_smul (w : W.toFunctor.obj (CommAlgCat.of A l)) (x : M) :
    W.verschiebung (CommAlgCat.of A l) w • x = ζ (w • η x)

variable {K hπ hq W l} {Γ : MvFormalAModule A l m} {M : Type*} [AddCommGroup M]
  [Module (W.toFunctor.obj (CommAlgCat.of A l)) M]

/-- For a formal `A`-module `G` over `B = W_∞(l)` lifting `Γ` along `w_0 : W_∞(l) → l`, a
B-linear section `β : M → 𝒞_q(G; B)` of the reduction `r` with `β(ηx) = F_π β(x)`; `b ∈ B`
multiplies the coefficient `x_i` of `g(γ) = Σ_i x_i t^{q^i}` by `σ^i(b)` (Artin–Hasse), for `g`
a logarithm of `G` over `B ⊗_A K`, `K = Frac(A)`. Finite height of `Γ` and `K = Frac(A)` come in
through `S`. That such `β` exists (`g⁻¹(Σ_i τη^i(x) π^{-i} t^{q^i})`) is a result.
See more: Hazewinkel, Formal Groups and Applications, §30.3, (30.3.16)-(30.3.18).
Catalogue: ht-con-construction-of-a-section-of-the-reduction-map-commuting-wit. -/
structure CurveLiftingSetup.FrobeniusSection (S : CurveLiftingSetup K hπ hq W l Γ M)
    (G : MvFormalAModule A (W.toFunctor.obj (CommAlgCat.of A l)) m) where
  /-- `G` lifts the law of `Γ`. -/
  isLift_law (i : Fin m) :
    map (W.ghost 0 (CommAlgCat.of A l)).toRingHom (G.law.toFun i) = Γ.law.toFun i
  /-- `G` lifts the `A`-action of `Γ`. -/
  isLift_smul (a : A) (i : Fin m) :
    map (W.ghost 0 (CommAlgCat.of A l)).toRingHom (G.smul a i) = Γ.smul a i
  /-- The map `β`. -/ toFun : M → G.law.Curve
  /-- `β(x)` is q-typical. -/ mem (x : M) : toFun x ∈ G.qTypicalCurves K π hq
  /-- `β` is additive. -/ map_add (x y : M) : toFun (x + y) = toFun x + toFun y
  /-- `β η = F_π β`. -/ map_η (x : M) : toFun (S.η x) = G.frobenius K π hq (toFun x)
  /-- `r β = id`. -/
  reduce (x : M) (i : Fin m) :
    PowerSeries.map (W.ghost 0 (CommAlgCat.of A l)).toRingHom ((toFun x).toFun i) =
      (S.toCurve x).toFun i
  /-- `β` is `B`-linear: on every logarithm `g` of `G` over `B ⊗_A Frac(A)`,
  `g(β(wx))_i = σ^i(w) g(β(x))_i`. -/
  map_smul (g : Fin m → MvPowerSeries (Fin m) (W.toFunctor.obj (CommAlgCat.of A l) ⊗[A] K))
    (hg : G.toInfiniteDimFormalAModule.IsLogarithm g) (w : W.toFunctor.obj (CommAlgCat.of A l))
    (x : M) (i : ℕ) (j : Fin m) :
    PowerSeries.coeff (q ^ i) ((g j).subst fun k ↦
      PowerSeries.map Algebra.TensorProduct.includeLeftRingHom ((toFun (w • x)).toFun k)) =
    ((W.frobenius.app (CommAlgCat.of A l)).hom^[i] w ⊗ₜ[A] (1 : K)) *
      PowerSeries.coeff (q ^ i) ((g j).subst fun k ↦
        PowerSeries.map Algebra.TensorProduct.includeLeftRingHom ((toFun x).toFun k))

end MvFormalAModule
