import Canon.RingTheory.FormalGroup.FormalAModule.Universal

noncomputable section

open MvPowerSeries

/-- An `m`-dimensional formal `A`-module over an `A`-algebra `B`: a commutative `m`-dimensional
formal group law `F(X, Y)` with endomorphisms `ρ_F(a)(X) = [a]_F(X)`, `a ↦ ρ_F(a)` a ring
homomorphism `A → End_B(F)`, and `ρ_F(a)(X) ≡ aX` modulo degree `2`.
See more: Hazewinkel, Formal Groups and Applications, (21.1.2).
Catalogue: ht-def-formal-a-module. -/
structure MvFormalAModule (A B : Type*) [CommRing A] [CommRing B] [Algebra A B] (m : ℕ) where
  /-- The law `F(X, Y)`. -/ law : MvFormalGroup B m
  /-- `F` is commutative. -/ comm : law.IsComm
  /-- The endomorphisms `ρ_F(a)(X)`. -/ smul : A → Fin m → MvPowerSeries (Fin m) B
  /-- `ρ_F(a)(0) = 0`. -/ constantCoeff_smul (a : A) (i : Fin m) : (smul a i).constantCoeff = 0
  /-- `ρ_F(a)(F(X, Y)) = F(ρ_F(a)(X), ρ_F(a)(Y))`. -/
  smul_map_add (a : A) : (fun i ↦ (smul a i).subst law.toFun) = MvFormalGroup.subst₂ law.toFun
    (fun j ↦ (smul a j).subst fun k ↦ (X (0, k) : MvPowerSeries (Fin 2 × Fin m) B))
    fun j ↦ (smul a j).subst fun k ↦ (X (1, k) : MvPowerSeries (Fin 2 × Fin m) B)
  /-- `ρ_F(a + b)(X) = F(ρ_F(a)(X), ρ_F(b)(X))`. -/
  smul_add (a b : A) : smul (a + b) = MvFormalGroup.subst₂ law.toFun (smul a) (smul b)
  /-- `ρ_F(ab)(X) = ρ_F(a)(ρ_F(b)(X))`. -/
  smul_mul (a b : A) : smul (a * b) = fun i ↦ (smul a i).subst (smul b)
  /-- `ρ_F(1)(X) = X`. -/ smul_one : smul 1 = fun i ↦ X i
  /-- `ρ_F(a)(X) ≡ aX` modulo degree `2`. -/
  coeff_smul (a : A) (i j : Fin m) :
    coeff (Finsupp.single j 1) (smul a i) = if i = j then algebraMap A B a else 0

namespace FormalAModule

variable {R : Type*} [CommRing R] {m : ℕ}

/-- `φ_* u = v` for `u` over `K[ι]`: some `w` over `A[ι]` maps to `u` in `K[ι]` and to `v`
under `φ : A[ι] → B` (the source's `φ*F^V`, `φ*F^S` for laws defined over `K[ι]`).
See more: Hazewinkel, Formal Groups and Applications, (25.4.28).
Catalogue: ht-def-a-typical-formal-a-module-higher-dimensional-case. -/
def IsPushforward {A K B ι σ : Type*} [CommRing A] [Field K] [Algebra A K] [CommRing B]
    [Algebra A B] (φ : MvPolynomial ι A →ₐ[A] B) (u : MvPowerSeries σ (MvPolynomial ι K))
    (v : MvPowerSeries σ B) : Prop :=
  ∃ w, map (MvPolynomial.map (algebraMap A K)) w = u ∧ map (φ : MvPolynomial ι A →+* B) w = v

/-- `f_π` through a logarithm `f ≡ X` mod degree `2`: if `f(γ(t)) = Σ_{n ≥ 1} x_n tⁿ`, then
`f_π(γ(t)) = f⁻¹(Σ_{n ≥ 1} π x_{qn} tⁿ)`; at `γ_C` over `K[S; C]` this is the source's definition.
See more: Hazewinkel, Formal Groups and Applications, (25.5.3)-(25.5.12).
Catalogue: ht-con-definition-of-the-frobenius-operator-f-on-curves-of-a-formal. -/
def frobeniusOfLog (f : Fin m → MvPowerSeries (Fin m) R) (π : R) (q : ℕ)
    (γ : Fin m → PowerSeries R) : Fin m → PowerSeries R :=
  fun i ↦ (compInv f i).subst fun j ↦
    PowerSeries.mk fun n ↦ π * PowerSeries.coeff (q * n) ((f j).subst γ)

/-- Unfolding lemma for `frobeniusOfLog`.
See more: Hazewinkel, Formal Groups and Applications, (25.5.3)-(25.5.12).
Catalogue: ht-con-definition-of-the-frobenius-operator-f-on-curves-of-a-formal. -/
theorem frobeniusOfLog_def (f : Fin m → MvPowerSeries (Fin m) R) (π : R) (q : ℕ)
    (γ : Fin m → PowerSeries R) : frobeniusOfLog f π q γ = fun i ↦ (compInv f i).subst fun j ↦
      PowerSeries.mk fun n ↦ π * PowerSeries.coeff (q * n) ((f j).subst γ) := by
  unfold frobeniusOfLog; rfl

/-- `e^q` through a logarithm `f ≡ X` mod degree `2`: if `f(γ(t)) = Σ_{n ≥ 1} x_n tⁿ`, then
`e^q(γ(t)) = f⁻¹(Σ_{i ≥ 0} x_{qⁱ} t^{qⁱ})`; at `γ_C` over `K[S; C]` this is the source's definition.
See more: Hazewinkel, Formal Groups and Applications, (25.5.17)-(25.5.19).
Catalogue: ht-def-q-typical-curves-and-q-typification-higher-dimensional-case. -/
def typificationOfLog (f : Fin m → MvPowerSeries (Fin m) R) (q : ℕ)
    (γ : Fin m → PowerSeries R) : Fin m → PowerSeries R :=
  fun i ↦ (compInv f i).subst fun j ↦ PowerSeries.mk fun n ↦
    if q ^ Nat.log q n = n then PowerSeries.coeff n ((f j).subst γ) else 0

/-- Unfolding lemma for `typificationOfLog`.
See more: Hazewinkel, Formal Groups and Applications, (25.5.17)-(25.5.19).
Catalogue: ht-def-q-typical-curves-and-q-typification-higher-dimensional-case. -/
theorem typificationOfLog_def (f : Fin m → MvPowerSeries (Fin m) R) (q : ℕ)
    (γ : Fin m → PowerSeries R) : typificationOfLog f q γ = fun i ↦ (compInv f i).subst fun j ↦
      PowerSeries.mk fun n ↦
        if q ^ Nat.log q n = n then PowerSeries.coeff n ((f j).subst γ) else 0 := by
  unfold typificationOfLog; rfl

/-- Indices of `A[S; C]`: those of `A[S]`, and `(n, i)` for `C_n(i)`, `n ≥ 1`, `i = 1, …, m`.
See more: Hazewinkel, Formal Groups and Applications, (25.5.3)-(25.5.12).
Catalogue: ht-con-definition-of-the-frobenius-operator-f-on-curves-of-a-formal. -/
abbrev SCIdx (m : ℕ) := SIdx m ⊕ (ℕ+ × Fin m)

variable (R) (m) in
/-- The universal curve `γ_C(t) = Σ_{n ≥ 1} C_n tⁿ` over `R[S; C]`, `C_n = (C_n(1), …, C_n(m))ᵀ`.
See more: Hazewinkel, Formal Groups and Applications, (25.5.3)-(25.5.12).
Catalogue: ht-con-definition-of-the-frobenius-operator-f-on-curves-of-a-formal. -/
def universalCurve : Fin m → PowerSeries (MvPolynomial (SCIdx m) R) :=
  fun i ↦ PowerSeries.mk fun n ↦ if h : 0 < n then MvPolynomial.X (.inr (⟨n, h⟩, i)) else 0

/-- The coordinatewise shift `V_q(b₀, b₁, …) = (0, b₀, b₁, …)` on `W^F_{A,∞}(B) = B^ℕ`.
See more: Hazewinkel, Formal Groups and Applications, (25.6.4)-(25.6.7).
Catalogue: ht-con-frobenius-f-and-verschiebung-v-q-on-the-witt-functor-w-f-a-i. -/
def wittVerschiebung {B : Type*} [Zero B] (b : ℕ → B) : ℕ → B :=
  fun n ↦ if n = 0 then 0 else b (n - 1)

end FormalAModule

namespace MvFormalGroup

variable {B : Type*} [CommRing B] {q : ℕ}

/-- The sum `Σ^F_{i ≥ 0} b_i t^{qⁱ}` in a one-dimensional law `F`, whose `q`-typification is the
curve `ε(b₀, b₁, …)`: the coefficient of `tⁿ` is that of the finite `F`-sum over `i ≤ n` (the terms
with `i > n` are `0` mod `t^{n+1}`).
See more: Hazewinkel, Formal Groups and Applications, (25.6.4)-(25.6.7).
Catalogue: ht-con-frobenius-f-and-verschiebung-v-q-on-the-witt-functor-w-f-a-i. -/
def wittToCurve (G : MvFormalGroup B 1) (hq : 2 ≤ q) (b : ℕ → B) : G.Curve :=
  ⟨fun i ↦ PowerSeries.mk fun n ↦ PowerSeries.coeff n ((go n).toFun i), fun i ↦ by
    rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, PowerSeries.coeff_mk,
      PowerSeries.coeff_zero_eq_constantCoeff_apply]
    exact (go 0).constantCoeff_eq_zero i⟩
where
  /-- The `F`-sum `Σ^F_{i ≤ k} b_i t^{qⁱ}`.
  See more: Hazewinkel, Formal Groups and Applications, (25.6.4)-(25.6.7).
  Catalogue: ht-con-frobenius-f-and-verschiebung-v-q-on-the-witt-functor-w-f-a-i. -/
  go : ℕ → G.Curve
    | 0 => ⟨fun _ ↦ PowerSeries.C (b 0) * PowerSeries.X ^ q ^ 0, fun _ ↦ by
        simp only [pow_zero, pow_one, map_mul, PowerSeries.constantCoeff_C,
          PowerSeries.constantCoeff_X, mul_zero]⟩
    | k + 1 => go k + ⟨fun _ ↦ PowerSeries.C (b (k + 1)) * PowerSeries.X ^ q ^ (k + 1),
        fun _ ↦ by
          simp only [map_mul, PowerSeries.constantCoeff_C, map_pow,
            PowerSeries.constantCoeff_X, zero_pow (pow_pos (by omega : 0 < q) (k + 1)).ne',
            mul_zero]⟩

end MvFormalGroup

namespace MvFormalAModule

open FormalAModule

variable {A : Type*} (K : Type*) [CommRing A] [Field K] [Algebra A K] (π : A) {q : ℕ}
  (hq : 2 ≤ q) {B : Type*} [CommRing B] [Algebra A B] {m : ℕ}

/-- `(F, ρ_F)` is A-typical if it is `φ*(F^V(X, Y), ρ^V)` for an `A`-algebra map `φ : A[V] → B`.
See more: Hazewinkel, Formal Groups and Applications, (25.4.28).
Catalogue: ht-def-a-typical-formal-a-module-higher-dimensional-case. -/
def IsATypical (M : MvFormalAModule A B m) : Prop :=
  ∃ φ : MvPolynomial (VIdx m) A →ₐ[A] B, (∀ i, IsPushforward φ (lawV A K π hq m i) (M.law.toFun i))
    ∧ ∀ a i, IsPushforward φ (smulV A K π hq m a i) (M.smul a i)

/-- `φ : A[S; C] → B` classifies `(F, ρ_F, γ)`: `φ*F^S = F`, `φ*ρ^S = ρ_F`, `φ*γ_C = γ` (25.5.10).
See more: Hazewinkel, Formal Groups and Applications, (25.5.3)-(25.5.12).
Catalogue: ht-con-definition-of-the-frobenius-operator-f-on-curves-of-a-formal. -/
def IsClassifying (M : MvFormalAModule A B m) (φ : MvPolynomial (SCIdx m) A →ₐ[A] B)
    (γ : M.law.Curve) : Prop :=
  (∀ i, IsPushforward φ (map (MvPolynomial.rename Sum.inl).toRingHom (lawS A K π hq m i))
    (M.law.toFun i)) ∧
  (∀ a i, IsPushforward φ (map (MvPolynomial.rename Sum.inl).toRingHom (smulS A K π hq m a i))
    (M.smul a i)) ∧
  ∀ i, PowerSeries.map (φ : MvPolynomial (SCIdx m) A →+* B) (universalCurve A m i) = γ.toFun i

/-- `f_π(γ(t)) = φ*(f_π(γ_C(t)))` for `φ` classifying `(F, ρ_F, γ)`, where
`f_π(γ_C(t)) = (f^S)⁻¹(Σ π x_{qn} tⁿ)`, `f^S(γ_C(t)) = Σ x_n tⁿ` over `K[S; C]`.
See more: Hazewinkel, Formal Groups and Applications, (25.5.3)-(25.5.12).
Catalogue: ht-con-definition-of-the-frobenius-operator-f-on-curves-of-a-formal. -/
def frobenius (M : MvFormalAModule A B m) (γ : M.law.Curve) : M.law.Curve :=
  @Classical.epsilon _ ⟨0⟩ fun δ ↦ ∃ φ, M.IsClassifying K π hq φ γ ∧ ∀ i, IsPushforward φ
    (frobeniusOfLog (fun j ↦ map (MvPolynomial.rename Sum.inl).toRingHom (logSSharp A K π hq m j))
      (algebraMap A _ π) q (universalCurve K m) i) (δ.toFun i)

/-- `e^q_F(γ(t)) = φ*(e^q_{F^S}(γ_C(t)))` for `φ` classifying `(F, ρ_F, γ)`, where
`e^q_{F^S}(γ_C(t)) = (f^S)⁻¹(Σ_{i ≥ 0} x_{qⁱ} t^{qⁱ})`, `f^S(γ_C(t)) = Σ x_n tⁿ` over `K[S; C]`.
See more: Hazewinkel, Formal Groups and Applications, (25.5.17)-(25.5.19).
Catalogue: ht-def-q-typical-curves-and-q-typification-higher-dimensional-case. -/
def qTypification (M : MvFormalAModule A B m) (γ : M.law.Curve) : M.law.Curve :=
  @Classical.epsilon _ ⟨0⟩ fun δ ↦ ∃ φ, M.IsClassifying K π hq φ γ ∧ ∀ i, IsPushforward φ
    (typificationOfLog (fun j ↦ map (MvPolynomial.rename Sum.inl).toRingHom
      (logSSharp A K π hq m j)) q (universalCurve K m) i) (δ.toFun i)

/-- `𝒞_q(F; B)`: the q-typical curves, those with `e^q_F(γ(t)) = γ(t)`.
See more: Hazewinkel, Formal Groups and Applications, (25.5.17)-(25.5.19).
Catalogue: ht-def-q-typical-curves-and-q-typification-higher-dimensional-case. -/
def qTypicalCurves (M : MvFormalAModule A B m) : Set M.law.Curve :=
  {γ | M.qTypification K π hq γ = γ}

/-- `f_π` on `W^F_{A,∞}(B) = B^ℕ` transported along `ε`: `ε(f_π b) = f_π(ε(b))`, where `ε(b)` is
the `q`-typification of `Σ^F_i b_i t^{qⁱ}`.
See more: Hazewinkel, Formal Groups and Applications, (25.6.4)-(25.6.7).
Catalogue: ht-con-frobenius-f-and-verschiebung-v-q-on-the-witt-functor-w-f-a-i. -/
def wittFrobenius (M : MvFormalAModule A B 1) (b : ℕ → B) : ℕ → B :=
  Classical.epsilon fun b' ↦ M.qTypification K π hq (M.law.wittToCurve hq b') =
    M.frobenius K π hq (M.qTypification K π hq (M.law.wittToCurve hq b))

end MvFormalAModule
