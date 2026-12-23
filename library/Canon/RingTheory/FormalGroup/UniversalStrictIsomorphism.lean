import Canon.RingTheory.FormalGroup.Universal
import Canon.RingTheory.FormalGroup.PTypical
import Mathlib.RingTheory.Localization.FractionRing

noncomputable section

open MvPowerSeries

namespace MvFormalGroup

variable (R : Type*) [CommSemiring R] (m : ℕ)

/-- The index type of the indeterminates `V_r(i, j)`, `i, j = 1, …, m`, `r ≥ 1`, of
`ℤ[V] = MvPolynomial (HazewinkelVIndex m) ℤ`, the ring of the universal `p`-typical law `F_V`.
See more: Hazewinkel, Formal Groups and Applications, §16.4 (16.4.2).
Catalogue: ht-con-the-projection-rho-z-u-z-v-killing-non-p-typical-universal-g. -/
abbrev HazewinkelVIndex : Type := Fin m × Fin m × ℕ+

open Classical in
/-- `ρ(U(i, n))`: `V_r(i, j)` if `n = p^r e(j)` (then `r ≥ 1`, as `|n| ≥ 2`), else `0`.
See more: Hazewinkel, Formal Groups and Applications, §16.4 (16.4.2).
Catalogue: ht-con-the-projection-rho-z-u-z-v-killing-non-p-typical-universal-g. -/
def hazewinkelRhoGen (p : ℕ) (x : HazewinkelIndex m) : MvPolynomial (HazewinkelVIndex m) R :=
  if h : ∃ y : Fin m × ℕ+, x.2.1 = p ^ (y.2 : ℕ) • Finsupp.single y.1 1 then
    MvPolynomial.X (x.1, h.choose.1, h.choose.2) else 0

/-- The projection `ρ : ℤ[U] → ℤ[V]`, `ρ(U(i, p^r e(j))) = V_r(i, j)` and `ρ(U(i, n)) = 0` for `n`
not of the form `p^r e(j)`; then `ρ_* H_U = F_V` when `χ.n l = 1` for every list `l` of powers
of `p` (Hazewinkel's choice; false for admissible `χ` with `n([p, p]) ≠ 1`).
See more: Hazewinkel, Formal Groups and Applications, §16.4 (16.4.2).
Catalogue: ht-con-the-projection-rho-z-u-z-v-killing-non-p-typical-universal-g. -/
def hazewinkelRho (p : ℕ) :
    MvPolynomial (HazewinkelIndex m) R →ₐ[R] MvPolynomial (HazewinkelVIndex m) R :=
  MvPolynomial.aeval (hazewinkelRhoGen R m p)

open Classical in
/-- The `R`-algebra map `a ↦ â` setting `U(i, d) = 0` for `d ∈ D` (`|d| ≥ 2`) and fixing the
`U(i, q e(j))`, `q` a prime power; `â_n(U)` is the image of `a_n(U)`.
See more: Hazewinkel, Formal Groups and Applications, Remark (19.1.7).
Catalogue: ht-not-the-matrix-a-n-u. -/
def hazewinkelHat : MvPolynomial (HazewinkelIndex m) R →ₐ[R] MvPolynomial (HazewinkelIndex m) R :=
  MvPolynomial.aeval fun x ↦ if x.2.1 ∈ Finsupp.nonPrimePowerIndices (Fin m) then 0 else .X x

/-- `A_n(U)`: the `m × m` matrix whose `j`-th column is `â_{n e(j)}(U)`.
See more: Hazewinkel, Formal Groups and Applications, Remark (19.1.7).
Catalogue: ht-not-the-matrix-a-n-u. -/
def hazewinkelA (χ : HazewinkelChoice) (n : ℕ) :
    Matrix (Fin m) (Fin m) (MvPolynomial (HazewinkelIndex m) ℚ) :=
  Matrix.of fun i j ↦ hazewinkelHat ℚ m (hazewinkelLogCoeff m χ (n • .single j 1) i)

/-- `S(i, n)` in `R[U;S]`: the indeterminate for `|n| ≥ 2`; `S_{e(j)} = e(j)`, i.e.
`S(i, e(j)) = δᵢⱼ`; `S(i, 0) = 0` (unused).
See more: Hazewinkel, Formal Groups and Applications, Constructions (19.1.10).
Catalogue: ht-con-the-universal-pair-h-u-s-x-y-u-s-x. -/
def hazewinkelS (i : Fin m) (n : Fin m →₀ ℕ) :
    MvPolynomial (HazewinkelIndex m ⊕ HazewinkelIndex m) R :=
  MvPolynomial.rename Sum.inr (hazewinkelU R m i n)

/-- `a_n(U, S) = Σ_{k n' = n} A_k(U) S_{n'}`, over `k ∈ ℕ`, `k ≥ 1`, dividing `n`.
See more: Hazewinkel, Formal Groups and Applications, Constructions (19.1.10).
Catalogue: ht-con-the-universal-pair-h-u-s-x-y-u-s-x. -/
def hazewinkelLogCoeffUS (χ : HazewinkelChoice) (n : Fin m →₀ ℕ) :
    Fin m → MvPolynomial (HazewinkelIndex m ⊕ HazewinkelIndex m) ℚ :=
  ∑ᶠ k ∈ {k : ℕ × (Fin m →₀ ℕ) | 1 ≤ k.1 ∧ k.1 • k.2 = n},
    ((hazewinkelA m χ k.1).map (MvPolynomial.rename Sum.inl)).mulVec fun i ↦
      hazewinkelS ℚ m i k.2 ^ k.1

/-- `h_{U,S}(X) = Σ_{|n| ≥ 1} a_n(U, S) X^n` over `ℚ[U;S]`.
See more: Hazewinkel, Formal Groups and Applications, Constructions (19.1.10).
Catalogue: ht-con-the-universal-pair-h-u-s-x-y-u-s-x. -/
def hazewinkelLogUS (χ : HazewinkelChoice) :
    Fin m → MvPowerSeries (Fin m) (MvPolynomial (HazewinkelIndex m ⊕ HazewinkelIndex m) ℚ) :=
  fun i n ↦ hazewinkelLogCoeffUS m χ n i

/-- `H_{U,S}(X, Y) = h_{U,S}⁻¹(h_{U,S}(X) + h_{U,S}(Y))`: the law over `ℤ[U;S]` whose image
over `ℚ[U;S]` satisfies `h_{U,S}(H_{U,S}(X, Y)) = h_{U,S}(X) + h_{U,S}(Y)` (chosen).
See more: Hazewinkel, Formal Groups and Applications, Constructions (19.1.10).
Catalogue: ht-con-the-universal-pair-h-u-s-x-y-u-s-x. -/
def hazewinkelUniversalUS (χ : HazewinkelChoice) :
    MvFormalGroup (MvPolynomial (HazewinkelIndex m ⊕ HazewinkelIndex m) ℤ) m :=
  @Classical.epsilon _ ⟨additive _ m⟩ fun F ↦ ∀ i,
    (hazewinkelLogUS m χ i).subst (fun j ↦ (F.toFun j).map (MvPolynomial.map (Int.castRingHom ℚ))) =
      (hazewinkelLogUS m χ i).subst (fun j ↦ (X (0, j) : MvPowerSeries (Fin 2 × Fin m) _)) +
        (hazewinkelLogUS m χ i).subst (fun j ↦ (X (1, j) : MvPowerSeries (Fin 2 × Fin m) _))

/-- `α_{U,S}(X) = h_{U,S}⁻¹(h_U(X))`: the `m`-tuple over `ℤ[U;S]` without constant term whose
image over `ℚ[U;S]` satisfies `h_{U,S}(α(X)) = h_U(X)` (chosen).
See more: Hazewinkel, Formal Groups and Applications, Constructions (19.1.10).
Catalogue: ht-con-the-universal-pair-h-u-s-x-y-u-s-x. -/
def hazewinkelAlphaUS (χ : HazewinkelChoice) :
    Fin m → MvPowerSeries (Fin m) (MvPolynomial (HazewinkelIndex m ⊕ HazewinkelIndex m) ℤ) :=
  Classical.epsilon fun α ↦ (∀ i, coeff 0 (α i) = 0) ∧ ∀ i,
    (hazewinkelLogUS m χ i).subst (fun j ↦ (α j).map (MvPolynomial.map (Int.castRingHom ℚ))) =
      (hazewinkelLog m χ i).map (MvPolynomial.rename Sum.inl).toRingHom

/-- The elementary universal strict isomorphism `ξ(X) = Σ_n S_n X^n` (so `ξ(X) ≡ X`).
See more: Hazewinkel, Formal Groups and Applications, Remark (19.1.21).
Catalogue: ht-con-an-elementary-universal-strict-isomorphism-of-h-u-x-y. -/
def hazewinkelXi :
    Fin m → MvPowerSeries (Fin m) (MvPolynomial (HazewinkelIndex m ⊕ HazewinkelIndex m) R) :=
  fun i n ↦ hazewinkelS R m i n

/-- The target `ξ(H_U(ξ⁻¹(X), ξ⁻¹(Y)))` of `ξ`: the law `G` over `ℤ[U;S]` with
`G(ξ(X), ξ(Y)) = ξ(H_U(X, Y))` (chosen; it exists and is unique, `ξ` being invertible).
See more: Hazewinkel, Formal Groups and Applications, Remark (19.1.21).
Catalogue: ht-con-an-elementary-universal-strict-isomorphism-of-h-u-x-y. -/
def hazewinkelXiLaw (χ : HazewinkelChoice) :
    MvFormalGroup (MvPolynomial (HazewinkelIndex m ⊕ HazewinkelIndex m) ℤ) m :=
  @Classical.epsilon _ ⟨additive _ m⟩ fun G ↦ ∀ i,
    subst₂ G.toFun (fun j ↦ (hazewinkelXi ℤ m j).subst fun k ↦
        (X (0, k) : MvPowerSeries (Fin 2 × Fin m) _))
      (fun j ↦ (hazewinkelXi ℤ m j).subst fun k ↦ X (1, k)) i =
    (hazewinkelXi ℤ m i).subst fun j ↦
      ((hazewinkelUniversal m χ).toFun j).map (MvPolynomial.rename Sum.inl).toRingHom

/-- `ρ : ℤ[U;S] → ℤ[V;T]`: `ρ(U(i, p^r e(j))) = V_r(i, j)`, `ρ(S(i, p^r e(j))) = T_r(i, j)`, and
`ρ(U(i, n)) = 0 = ρ(S(i, n))` for `n` not of the form `p^r e(j)`.
See more: Hazewinkel, Formal Groups and Applications, (19.2.4).
Catalogue: ht-con-the-homomorphisms-z-u-s-z-v-t-and-z-v-t-z-u-s. -/
def hazewinkelRhoUS (p : ℕ) : MvPolynomial (HazewinkelIndex m ⊕ HazewinkelIndex m) R →ₐ[R]
    MvPolynomial (HazewinkelVIndex m ⊕ HazewinkelVIndex m) R :=
  MvPolynomial.aeval (Sum.elim (fun x ↦ MvPolynomial.rename Sum.inl (hazewinkelRhoGen R m p x))
    fun x ↦ MvPolynomial.rename Sum.inr (hazewinkelRhoGen R m p x))

/-- `ι : ℤ[V;T] → ℤ[U;S]`: `ι(V_r(i, j)) = U(i, p^r e(j))`, `ι(T_r(i, j)) = S(i, p^r e(j))`.
See more: Hazewinkel, Formal Groups and Applications, (19.2.4).
Catalogue: ht-con-the-homomorphisms-z-u-s-z-v-t-and-z-v-t-z-u-s. -/
def hazewinkelIotaUS (p : ℕ) : MvPolynomial (HazewinkelVIndex m ⊕ HazewinkelVIndex m) R →ₐ[R]
    MvPolynomial (HazewinkelIndex m ⊕ HazewinkelIndex m) R :=
  MvPolynomial.aeval (Sum.elim
    (fun v ↦ MvPolynomial.rename Sum.inl (hazewinkelU R m v.1 (p ^ (v.2.2 : ℕ) • .single v.2.1 1)))
    fun v ↦ hazewinkelS R m v.1 (p ^ (v.2.2 : ℕ) • .single v.2.1 1))

end MvFormalGroup

namespace FormalAModule

variable {K : Type*} [Field K]

/-- `f_V(X) = f^q_A(X) = X + Σ_{i ≥ 1} π⁻¹ Vᵢ σ^i_* f_V(X^{qⁱ})` over `K[V]`, `σ(Vᵢ) = Vᵢ^q`.
See more: Hazewinkel, Formal Groups and Applications, (22.3.1).
Catalogue: ht-con-the-universal-isomorphism-coefficients-i-v-t-of-a-typical-fo. -/
def aTypicalLogV (π : K) (q : ℕ) (hq : 1 < q) : PowerSeries (MvPolynomial ℕ+ K) :=
  PowerSeries.functionalEquationSeries (MvPolynomial.expand q).toRingHom q hq
    (fun i ↦ MvPolynomial.C π⁻¹ * MvPolynomial.X i) (PowerSeries.X : PowerSeries K)

/-- `f_{V,T}(X) = X + Σ_j T_j X^{q^j} + Σ_{i ≥ 1} π⁻¹ Vᵢ σ^i_* f_{V,T}(X^{qⁱ})` over `K[V;T]`,
`Vᵢ = X (.inl i)`, `Tᵢ = X (.inr i)`.
See more: Hazewinkel, Formal Groups and Applications, (22.3.1).
Catalogue: ht-con-the-universal-isomorphism-coefficients-i-v-t-of-a-typical-fo. -/
def aTypicalLogVT (π : K) (q : ℕ) (hq : 1 < q) : PowerSeries (MvPolynomial (ℕ+ ⊕ ℕ+) K) :=
  PowerSeries.functionalEquationSeries (MvPolynomial.expand q).toRingHom q hq
    (fun i ↦ MvPolynomial.C π⁻¹ * MvPolynomial.X (Sum.inl i))
    (PowerSeries.mk fun n ↦ (if n = 1 then 1 else 0) +
      ∑ i ∈ Finset.range n, if q ^ (i + 1) = n then MvPolynomial.X (Sum.inr i.succPNat) else 0 :
      PowerSeries (MvPolynomial (ℕ+ ⊕ ℕ+) K))

/-- `η_n` over `K[V;T]`, by the recursion `η_n = π (d_{qⁿ}(V, T) - a_n(η₁, …, η_{n-1}, 0, …))`,
`d_{qⁿ}`, `a_n(V)` the coefficients of `X^{qⁿ}` in `f_{V,T}`, `f_V` (`a_n = π⁻¹ V_n + ⋯`).
See more: Hazewinkel, Formal Groups and Applications, (22.3.1).
Catalogue: ht-con-the-universal-isomorphism-coefficients-i-v-t-of-a-typical-fo. -/
def universalIsoCoeffFrac (π : K) (q : ℕ) (hq : 1 < q) (n : ℕ) : MvPolynomial (ℕ+ ⊕ ℕ+) K :=
  MvPolynomial.C π * (PowerSeries.coeff (q ^ n) (aTypicalLogVT π q hq) -
    MvPolynomial.aeval (fun j : ℕ+ ↦ if h : (j : ℕ) < n then universalIsoCoeffFrac π q hq j else 0)
      (PowerSeries.coeff (q ^ n) (aTypicalLogV π q hq)))
termination_by n
decreasing_by exact h

/-- `η_n(V;T) ∈ A[V;T]`: the `η` with `F_{V,T} = F_η`, i.e. `f_V(η) = f_{V,T}`; the preimage of
`universalIsoCoeffFrac` under `A[V;T] ↪ K[V;T]`, `K` the fraction field (chosen; it is unique).
See more: Hazewinkel, Formal Groups and Applications, (22.3.1).
Catalogue: ht-con-the-universal-isomorphism-coefficients-i-v-t-of-a-typical-fo. -/
def universalIsoCoeff {A : Type*} [CommRing A] (K : Type*) [Field K] [Algebra A K]
    [IsFractionRing A K] (π : A) (q : ℕ) (hq : 1 < q) (n : ℕ+) : MvPolynomial (ℕ+ ⊕ ℕ+) A :=
  Classical.epsilon fun x ↦
    MvPolynomial.map (algebraMap A K) x = universalIsoCoeffFrac (algebraMap A K π) q hq n

end FormalAModule
