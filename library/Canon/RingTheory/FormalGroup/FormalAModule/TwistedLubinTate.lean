import Canon.RingTheory.FormalGroup.FormalAModule.Universal

noncomputable section

open PowerSeries

namespace FormalGroup.TwistedLubinTate

variable {A K : Type*} [CommRing A] [CommRing K] [Algebra A K] (D : Data A K)
  {L : Type*} [CommRing L] [Algebra K L]

/-- The unit `m_i = π σ(π) ⋯ σ^{i-1}(π)` of `K` (`m_0 = 1`), the factor in degree `t^{qⁱ}` of the
product of q-typical curves; the unit `e_π` has logarithm `Σ m_i⁻¹ t^{qⁱ}`.
See more: Hazewinkel, Formal Groups and Applications, §25.9, (25.9.5) Multiplication on 𝒞_q(F;-).
Catalogue: ht-def-ring-structure-on-the-q-typical-curves-q-f. -/
def Data.twistedPow (i : ℕ) : Kˣ :=
  ∏ j ∈ Finset.range i, Units.map (D.σ ^ j : K →+* K).toMonoidHom D.isUnit_π.unit

/-- The q-part `Σ_{i ≥ 0} x_{qⁱ} t^{qⁱ}` of `x = Σ x_n tⁿ ∈ L⟦t⟧`: the non-q-power terms removed.
See more: Hazewinkel, Formal Groups and Applications, §25.9, (25.9.4) q-typification.
Catalogue: ht-def-p-typical-curve-2. -/
def Data.qPart (x : PowerSeries L) : PowerSeries L :=
  PowerSeries.mk fun n ↦ if D.q ^ Nat.log D.q n = n then coeff n x else 0

/-- `(Σ xᵢ t^{qⁱ}) · (Σ yᵢ t^{qⁱ}) = Σ m_i xᵢ yᵢ t^{qⁱ}` on logarithms (non-q-power terms ignored).
See more: Hazewinkel, Formal Groups and Applications, §25.9, (25.9.5) Multiplication on 𝒞_q(F;-).
Catalogue: ht-def-ring-structure-on-the-q-typical-curves-q-f. -/
def Data.logMul (x y : PowerSeries L) : PowerSeries L :=
  PowerSeries.mk fun n ↦ if D.q ^ Nat.log D.q n = n then
    algebraMap K L (D.twistedPow (Nat.log D.q n)) * coeff n x * coeff n y else 0

/-- The logarithm `t + π⁻¹ t^q + π⁻¹ σ(π⁻¹) t^{q²} + ⋯ = Σ m_i⁻¹ t^{qⁱ}` of the unit `e_π`.
See more: Hazewinkel, Formal Groups and Applications, §25.9, (25.9.5) Multiplication on 𝒞_q(F;-).
Catalogue: ht-def-ring-structure-on-the-q-typical-curves-q-f. -/
def Data.logOne : PowerSeries L :=
  PowerSeries.mk fun n ↦ if D.q ^ Nat.log D.q n = n then
    algebraMap K L ↑(D.twistedPow (Nat.log D.q n))⁻¹ else 0

/-- `{a}`: `Σ xᵢ t^{qⁱ} ↦ Σ σⁱ(a) xᵢ t^{qⁱ}` on logarithms, for `a ∈ A`.
See more: Hazewinkel, Formal Groups and Applications, §25.9, (25.9.9) The ring homomorphisms
A → 𝒞_q(F;-).
Catalogue: ht-def-the-operators-a-f-on-q-typical-curves-and-the-induced-a-alge. -/
def Data.logSMul (a : A) (x : PowerSeries L) : PowerSeries L :=
  PowerSeries.mk fun n ↦ if D.q ^ Nat.log D.q n = n then
    algebraMap K L ((D.σ ^ Nat.log D.q n) (algebraMap A K a)) * coeff n x else 0

/-- `f^σ_q`: `Σ xᵢ t^{qⁱ} ↦ Σ σⁱ(π) x_{i+1} t^{qⁱ}` on logarithms.
See more: Hazewinkel, Formal Groups and Applications, §25.9, (25.9.11) The twisted Frobenius
operator f^σ_q.
Catalogue: ht-def-twisted-frobenius-operator-f-q-on-q-typical-curves. -/
def Data.logFrobenius (x : PowerSeries L) : PowerSeries L :=
  PowerSeries.mk fun n ↦ if D.q ^ Nat.log D.q n = n then
    algebraMap K L ((D.σ ^ Nat.log D.q n) (algebraMap A K D.π)) * coeff (D.q * n) x else 0

variable {D} (F : TwistedLubinTate D) {B : Type*} [CommRing B] [Algebra A B]

/-- The logarithm `f(x(t)) ∈ L⟦t⟧` of `x ∈ L⟦t⟧`, `x(0) = 0`.
See more: Hazewinkel, Formal Groups and Applications, §25.9, (25.9.4) q-typification.
Catalogue: ht-def-p-typical-curve-2. -/
def logCurve (x : PowerSeries L) : PowerSeries L :=
  F.log.subst x

variable (A) in
/-- The `j`-th universal curve `Σ_{k ≥ 1} C_{j,k} tᵏ` over `A[C_{j,k}; j < n, k ≥ 1]`.
See more: Hazewinkel, Formal Groups and Applications, §25.9, (25.9.4) q-typification.
Catalogue: ht-def-p-typical-curve-2. -/
def univCurve (n : ℕ) (j : Fin n) : PowerSeries (MvPolynomial (Fin n × ℕ) A) :=
  PowerSeries.mk fun k ↦ if k = 0 then 0 else MvPolynomial.X (j, k)

/-- The `n`-ary operation on curves over `B` given on logarithms by `Φ`: the curve `δ` over `A[C]`
with `f(δ) = Φ(f(γ_{C,0}), …, f(γ_{C,n-1}))` in `K[C]⟦t⟧`, pushed along `C_{j,k} ↦ coeff_k γ_j`.
See more: Hazewinkel, Formal Groups and Applications, §25.9, (25.9.4) q-typification.
Catalogue: ht-def-p-typical-curve-2. -/
def liftOp {n : ℕ} (Φ : (Fin n → PowerSeries (MvPolynomial (Fin n × ℕ) K)) →
      PowerSeries (MvPolynomial (Fin n × ℕ) K)) (γ : Fin n → PowerSeries B) : PowerSeries B :=
  PowerSeries.map (MvPolynomial.aeval fun jk : Fin n × ℕ ↦ coeff jk.2 (γ jk.1) :
      MvPolynomial (Fin n × ℕ) A →ₐ[A] B).toRingHom
    (Classical.epsilon fun δ : PowerSeries (MvPolynomial (Fin n × ℕ) A) ↦ δ.constantCoeff = 0 ∧
      F.logCurve (δ.map (MvPolynomial.map (algebraMap A K))) =
        Φ fun j ↦ F.logCurve ((univCurve A n j).map (MvPolynomial.map (algebraMap A K))))

/-- The sum `γ +_F δ = F(γ, δ)`, the curve with logarithm `f(γ) + f(δ)`.
See more: Hazewinkel, Formal Groups and Applications, §25.9, (25.9.4) q-typification.
Catalogue: ht-def-p-typical-curve-2. -/
def curveAdd (γ δ : PowerSeries B) : PowerSeries B :=
  F.liftOp (n := 2) (fun x ↦ x 0 + x 1) ![γ, δ]

/-- The q-typification `i^σ_π(γ) = f⁻¹(Σ x_{qⁱ} t^{qⁱ})` where `f(γ(t)) = Σ x_n tⁿ`.
See more: Hazewinkel, Formal Groups and Applications, §25.9, (25.9.4) q-typification.
Catalogue: ht-def-p-typical-curve-2. -/
def qTypification (γ : PowerSeries B) : PowerSeries B :=
  F.liftOp (n := 1) (fun x ↦ D.qPart (x 0)) ![γ]

variable (B) in
/-- `𝒞_q(F; B)`, the q-typical curves: the image of the q-typification `i^σ_π`.
See more: Hazewinkel, Formal Groups and Applications, §25.9, (25.9.4) q-typification.
Catalogue: ht-def-p-typical-curve-2. -/
def qTypicalCurves : Set (PowerSeries B) :=
  Set.range (F.qTypification (B := B))

/-- The product `γ · δ` of q-typical curves: `f(γ · δ) = Σ m_i xᵢ yᵢ t^{qⁱ}`.
See more: Hazewinkel, Formal Groups and Applications, §25.9, (25.9.5) Multiplication on 𝒞_q(F;-).
Catalogue: ht-def-ring-structure-on-the-q-typical-curves-q-f. -/
def curveMul (γ δ : PowerSeries B) : PowerSeries B :=
  F.liftOp (n := 2) (fun x ↦ D.logMul (x 0) (x 1)) ![γ, δ]

variable (B) in
/-- The unit element `e_π(t) = f⁻¹(t + π⁻¹ t^q + π⁻¹ σ(π⁻¹) t^{q²} + ⋯)` of `𝒞_q(F; B)`.
See more: Hazewinkel, Formal Groups and Applications, §25.9, (25.9.5) Multiplication on 𝒞_q(F;-).
Catalogue: ht-def-ring-structure-on-the-q-typical-curves-q-f. -/
def curveOne : PowerSeries B :=
  F.liftOp (n := 0) (fun _ ↦ D.logOne) ![]

/-- `{a}_F γ` for `a ∈ A`: `f({a}_F γ) = Σ σⁱ(a) xᵢ t^{qⁱ}` (not `[a]_F(γ) = f⁻¹(a f(γ))`).
See more: Hazewinkel, Formal Groups and Applications, §25.9, (25.9.9) The ring homomorphisms
A → 𝒞_q(F;-).
Catalogue: ht-def-the-operators-a-f-on-q-typical-curves-and-the-induced-a-alge. -/
def curveSMul (a : A) (γ : PowerSeries B) : PowerSeries B :=
  F.liftOp (n := 1) (fun x ↦ D.logSMul a (x 0)) ![γ]

variable (B) in
/-- The structure map `A → 𝒞_q(F; B)`, `a ↦ {a}_F e_π(t)`.
See more: Hazewinkel, Formal Groups and Applications, §25.9, (25.9.9) The ring homomorphisms
A → 𝒞_q(F;-).
Catalogue: ht-def-the-operators-a-f-on-q-typical-curves-and-the-induced-a-alge. -/
def curveAlgebraMap (a : A) : PowerSeries B :=
  F.curveSMul a (F.curveOne B)

/-- The twisted Frobenius `f^σ_q γ`: `f(f^σ_q γ) = Σ σⁱ(π) x_{i+1} t^{qⁱ}`.
See more: Hazewinkel, Formal Groups and Applications, §25.9, (25.9.11) The twisted Frobenius
operator f^σ_q.
Catalogue: ht-def-twisted-frobenius-operator-f-q-on-q-typical-curves. -/
def frobenius (γ : PowerSeries B) : PowerSeries B :=
  F.liftOp (n := 1) (fun x ↦ D.logFrobenius (x 0)) ![γ]

/-- `w^q_{π,i}(Z) = π σ(π) ⋯ σ^{i-1}(π) (Z_i + a_q Z_{i-1}^q + ⋯ + a_{q^i} Z_0^{q^i})`, `a_k` the
coefficient of `X^k` in `f` (over `K`; that it has coefficients in `A` is a result).
See more: Hazewinkel, Formal Groups and Applications, §25.9, (25.9.18) The ⸢Witt vectors⸣
W^q_{π,∞}(-).
Catalogue: ht-def-ramified-witt-vectors. -/
def wittPolynomial (i : ℕ) : MvPolynomial ℕ K :=
  MvPolynomial.C ((D.twistedPow i : Kˣ) : K) * ∑ k ∈ Finset.range (i + 1),
    MvPolynomial.C (coeff (D.q ^ k) F.log) * MvPolynomial.X (i - k) ^ D.q ^ k

end FormalGroup.TwistedLubinTate
