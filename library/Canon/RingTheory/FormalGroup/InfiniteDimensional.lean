import Canon.RingTheory.FormalGroup.FormalAModule.Curves
import Canon.RingTheory.FormalGroup.Universal
import Canon.RingTheory.MvPowerSeries.MultiIndex
import Canon.RingTheory.WittVector.Big.Basic
import Mathlib.RingTheory.MvPowerSeries.Substitution

noncomputable section

open MvPowerSeries

namespace InfiniteDimFormalGroup

/-- The `I`-vector `P(a, b)` obtained by substituting the `I`-vectors `a` for `X` and `b` for `Y`
in an `I`-vector `P(X, Y)` of power series in `X_j = X (0, j)` and `Y_j = X (1, j)`.
See more: Hazewinkel, Formal Groups and Applications, Definition (9.6.1).
Catalogue: ht-def-infinite-dimensional-formal-group-law. -/
def subst₂ {A I τ : Type*} [CommRing A] (P : I → MvPowerSeries (Fin 2 × I) A)
    (a b : I → MvPowerSeries τ A) : I → MvPowerSeries τ A :=
  fun i ↦ (P i).subst fun p ↦ ![a, b] p.1 p.2

end InfiniteDimFormalGroup

open InfiniteDimFormalGroup in
/-- A formal group law with (possibly infinite) index set `I` over `A`: power series `F(i)(X, Y)`,
`i ∈ I`, in `X_j, Y_j` (`j ∈ I`) with `F(i)(X, Y) ≡ X_i + Y_i` modulo degree `2` (9.6.2), each
monomial `X^m Y^n` occurring in only finitely many `F(i)` (9.6.3), and
`F(F(X, Y), Z) = F(X, F(Y, Z))` (9.6.4). Commutativity (9.6.5) is the class `IsComm`.
See more: Hazewinkel, Formal Groups and Applications, Definition (9.6.1).
Catalogue: ht-def-infinite-dimensional-formal-group-law. -/
@[ext]
structure InfiniteDimFormalGroup (A : Type*) [CommRing A] (I : Type*) where
  /-- The components `F(i)(X, Y)`, in `X_j = X (0, j)` and `Y_j = X (1, j)`. -/
  law : I → MvPowerSeries (Fin 2 × I) A
  /-- (9.6.2): `F(i)(X, Y) ≡ X_i + Y_i` modulo degree `2`. -/
  modEqDegree_law (i : I) : ModEqDegree 2 (law i) (X (0, i) + X (1, i))
  /-- (9.6.3): each monomial occurs in only finitely many `F(i)` (and `F(0, 0) = 0`). -/
  hasSubst_law : HasSubst law
  /-- (9.6.4): `F(F(X, Y), Z) = F(X, F(Y, Z))`, with `Z_j = X (2, j)`. -/
  assoc : subst₂ law (subst₂ law (fun i ↦ (X (0, i) : MvPowerSeries (Fin 3 × I) A))
      fun i ↦ X (1, i)) (fun i ↦ X (2, i)) =
    subst₂ law (fun i ↦ (X (0, i) : MvPowerSeries (Fin 3 × I) A))
      (subst₂ law (fun i ↦ X (1, i)) fun i ↦ X (2, i))

namespace InfiniteDimFormalGroup

variable {I : Type*}

/-- (9.6.5): a formal group law with index set `I` is commutative when `F(Y, X) = F(X, Y)`.
See more: Hazewinkel, Formal Groups and Applications, Definition (9.6.1).
Catalogue: ht-def-infinite-dimensional-formal-group-law. -/
class IsComm {A : Type*} [CommRing A] (F : InfiniteDimFormalGroup A I) : Prop where
  /-- `F(Y, X) = F(X, Y)`. -/
  comm : subst₂ F.law (fun i ↦ (X (1, i) : MvPowerSeries (Fin 2 × I) A)) (fun i ↦ X (0, i)) =
    F.law

variable (I) in
/-- The index type of the indeterminates `U(i, n)` of `F_U`: `i ∈ I` and `n` a multi-index on `I`
with `|n| ≥ 2`.
See more: Hazewinkel, Formal Groups and Applications, Remark (9.6.8), equations (9.6.9)-(9.6.11).
Catalogue: ht-con-the-substitute-i-vector-f-u-x-y-for-a-universal-infinite-dim. -/
abbrev SubstituteIndex : Type _ := I × {n : I →₀ ℕ // 2 ≤ n.degree}

open scoped Classical in
/-- `U(i, n)` in `ℚ⟦U⟧`: the indeterminate for `|n| ≥ 2`, `U(i, e(j)) = 1` if `i = j` and `0` if
`i ≠ j`, and `U(i, 0) = 0` (never used).
See more: Hazewinkel, Formal Groups and Applications, Remark (9.6.8), equations (9.6.9)-(9.6.11).
Catalogue: ht-con-the-substitute-i-vector-f-u-x-y-for-a-universal-infinite-dim. -/
def substituteU (i : I) (n : I →₀ ℕ) : MvPowerSeries (SubstituteIndex I) ℚ :=
  if h : 2 ≤ n.degree then X (i, ⟨n, h⟩) else if n = .single i 1 then 1 else 0

/-- `(U_{q₁} U_{q₂}^{(q₁)} ⋯ U_{q_t}^{(q₁⋯q_{t-1})} U_d^{(q₁⋯q_t)})_i` over the index set `I`, by
the recursion `(U_q M^{(q)})_i = Σ_{j ∈ I} U(i, q e(j)) M_j^{(q)}`, `M^{(q)}` substituting
`U ↦ U^q`; the sum over `j` is taken coefficientwise (each coefficient receives finitely many
nonzero terms).
See more: Hazewinkel, Formal Groups and Applications, Remark (9.6.8), equations (9.6.9)-(9.6.11).
Catalogue: ht-con-the-substitute-i-vector-f-u-x-y-for-a-universal-infinite-dim. -/
def substituteMonomial : List ℕ → (I →₀ ℕ) → I → MvPowerSeries (SubstituteIndex I) ℚ
  | [], d, i => substituteU i d
  | q :: l, d, i => fun e ↦ ∑ᶠ j, coeff e (substituteU i (q • .single j 1) *
      (substituteMonomial l d j).subst fun u ↦ (X u : MvPowerSeries (SubstituteIndex I) ℚ) ^ q)

/-- The coefficient `a_n(i) = Σ d(q₁, …, q_t) (U_{q₁} ⋯ U_d^{(q₁⋯q_t)})_i ∈ ℚ⟦U⟧` of `X^n` in
`f_U(X)_i`, over the finitely many `(q₁, …, q_t, d)`, `qᵢ` prime powers, `d ∈ D`, `q₁⋯q_t d = n`.
See more: Hazewinkel, Formal Groups and Applications, Remark (9.6.8), equations (9.6.9)-(9.6.11).
Catalogue: ht-con-the-substitute-i-vector-f-u-x-y-for-a-universal-infinite-dim. -/
def substituteLogCoeff (χ : MvFormalGroup.HazewinkelChoice) (n : I →₀ ℕ) (i : I) :
    MvPowerSeries (SubstituteIndex I) ℚ :=
  ∑ᶠ x ∈ {x : List ℕ × (I →₀ ℕ) | (∀ q ∈ x.1, IsPrimePow q) ∧
      x.2 ∈ Finsupp.nonPrimePowerIndices I ∧ x.1.prod • x.2 = n},
    (χ.seqCoeff x.1 : ℚ) • substituteMonomial x.1 x.2 i

/-- The logarithm `f_U(X)_i = Σ_n a_n(i) X^n` of `F_U`, in `ℚ⟦U; X⟧` (`U`-variables `Sum.inl`,
`X`-variables `Sum.inr`).
See more: Hazewinkel, Formal Groups and Applications, Remark (9.6.8), equations (9.6.9)-(9.6.11).
Catalogue: ht-con-the-substitute-i-vector-f-u-x-y-for-a-universal-infinite-dim. -/
def substituteLog (χ : MvFormalGroup.HazewinkelChoice) :
    I → MvPowerSeries (SubstituteIndex I ⊕ I) ℚ :=
  fun i e ↦ coeff (Finsupp.sumFinsuppEquivProdFinsupp e).1
    (substituteLogCoeff χ (Finsupp.sumFinsuppEquivProdFinsupp e).2 i)

/-- The substitute `F_U(X, Y) = f_U⁻¹(f_U(X) + f_U(Y))` in `ℤ⟦U; X; Y⟧` (`X_j = Sum.inr (0, j)`,
`Y_j = Sum.inr (1, j)`): the `I`-vector satisfying (9.6.9) whose image over `ℚ` satisfies
`f_U(F_U(X, Y)) = f_U(X) + f_U(Y)`. It is unique (`ℤ ⊂ ℚ`, `f_U ≡ X` mod degree `2`); that it
exists is Hazewinkel's result; this chooses it.
See more: Hazewinkel, Formal Groups and Applications, Remark (9.6.8), equations (9.6.9)-(9.6.11).
Catalogue: ht-con-the-substitute-i-vector-f-u-x-y-for-a-universal-infinite-dim. -/
def substitute (χ : MvFormalGroup.HazewinkelChoice) :
    I → MvPowerSeries (SubstituteIndex I ⊕ (Fin 2 × I)) ℤ :=
  Classical.epsilon fun F ↦ HasSubst F ∧ ∀ i,
    (substituteLog χ i).subst (Sum.elim (fun u ↦ X (.inl u)) fun j ↦
        (F j).map (Int.castRingHom ℚ)) =
      (substituteLog χ i).subst (Sum.elim (fun u ↦ X (.inl u)) fun j ↦
          (X (.inr (0, j)) : MvPowerSeries (SubstituteIndex I ⊕ (Fin 2 × I)) ℚ)) +
        (substituteLog χ i).subst (Sum.elim (fun u ↦ X (.inl u)) fun j ↦
          (X (.inr (1, j)) : MvPowerSeries (SubstituteIndex I ⊕ (Fin 2 × I)) ℚ))

/-- The indeterminates `U(n, i)` kept in `F_{U,K}`: those with `i ∈ K(n)`, for a choice of finite
subsets `K(n) ⊆ I`.
See more: Hazewinkel, Formal Groups and Applications, (9.6.12).
Catalogue: ht-con-genuine-infinite-dimensional-formal-group-laws-obtained-by-t. -/
abbrev TruncatedIndex (K : (I →₀ ℕ) → Finset I) : Type _ :=
  {u : SubstituteIndex I // u.1 ∈ K u.2.1}

/-- `F_{U,K}(X, Y)`: `F_U(X, Y)` with `U(n, i) = 0` for all `i ∉ K(n)`, in
`ℤ⟦U(n, i) | i ∈ K(n); X; Y⟧` (a monomial keeps its coefficient iff it avoids the killed `U`s).
See more: Hazewinkel, Formal Groups and Applications, (9.6.12).
Catalogue: ht-con-genuine-infinite-dimensional-formal-group-laws-obtained-by-t. -/
def truncatedSubstitute (χ : MvFormalGroup.HazewinkelChoice) (K : (I →₀ ℕ) → Finset I) :
    I → MvPowerSeries (TruncatedIndex K ⊕ (Fin 2 × I)) ℤ :=
  fun i e ↦ coeff (e.mapDomain (Sum.map Subtype.val id)) (substitute χ i)

variable {B : Type*} [CommRing B]

/-- `γ(t) ≡ δ(t) mod π` for `I`-vectors of power series `γ(t) = Σ a_i t^i`, `δ(t) = Σ b_i t^i`
over `B`: `a_i ≡ b_i mod π` for every coefficient of every component.
See more: Hazewinkel, Formal Groups and Applications, (25.6.15) Remark on notation.
Catalogue: ht-not-notation-for-congruence-of-curves-mod-n-and-mod-n-f. -/
def CurveModEq (π : B) (γ δ : I → PowerSeries B) : Prop :=
  ∀ i n, PowerSeries.coeff n (γ i) - PowerSeries.coeff n (δ i) ∈ Ideal.span {π}

/-- `γ(t) ≡ δ(t) mod [π]𝒞(F; B)` for a law `F` with any (possibly infinite) index set `I` and an
endomorphism series `φ = [π]_F` of `F`: `δ(t)` is a curve (zero constant terms, compact support
`HasSubst δ`), `φ` satisfies the finite-support condition `HasSubst φ`, and
`γ(t) = δ(t) +_F [π]_F(ε(t))` for some curve `ε(t)`. Outside this domain (`δ` not a curve, or `φ`
not substitutable) the relation is false. `InfiniteDimFormalGroup` carries no `A`-module
structure, so `[π]_F` is passed as `φ` (for a formal `A`-module with index set `I`, §29.1, it is
`ρ_F(π)`); for `I = Fin m` and a formal `A`-module the source's relation is
`MvFormalAModule.CurveModEqSMul`.
See more: Hazewinkel, Formal Groups and Applications, (25.6.15) Remark on notation.
Catalogue: ht-not-notation-for-congruence-of-curves-mod-n-and-mod-n-f. -/
def CurveModEqSMul (F : InfiniteDimFormalGroup B I) (φ : I → MvPowerSeries I B)
    (γ δ : I → PowerSeries B) : Prop :=
  (∀ i, (δ i).constantCoeff = 0) ∧ HasSubst δ ∧ HasSubst φ ∧
    ∃ ε : I → PowerSeries B, (∀ i, (ε i).constantCoeff = 0) ∧ HasSubst ε ∧
      γ = subst₂ F.law δ fun i ↦ (φ i).subst ε

end InfiniteDimFormalGroup

namespace MvFormalAModule

variable {A B : Type*} [CommRing A] [CommRing B] [Algebra A B] {m : ℕ}

/-- `γ(t) ≡ δ(t) mod [π]𝒞(F; B)` for curves `γ, δ ∈ 𝒞(F; B)` of a formal `A`-module `F` over
`B`: `γ(t) = δ(t) +_F [π]_F(ε(t))` for some curve `ε(t) ∈ 𝒞(F; B)`.
See more: Hazewinkel, Formal Groups and Applications, (25.6.15) Remark on notation.
Catalogue: ht-not-notation-for-congruence-of-curves-mod-n-and-mod-n-f. -/
def CurveModEqSMul (M : MvFormalAModule A B m) (π : A) (γ δ : M.law.Curve) : Prop :=
  ∃ ε : M.law.Curve, γ = δ + M.curveSMul π ε

/-- `γ(t) ≡ δ(t) mod [π]𝒞_q(F; B)` for curves of a formal `A`-module `F` over `B`:
`γ(t) = δ(t) +_F [π]_F(ε(t))` for some q-typical curve `ε(t) ∈ 𝒞_q(F; B)` (q-typicality taken
with respect to `K` and `π`, as in `qTypicalCurves`). The source applies it to `γ, δ ∈ 𝒞_q(F; B)`.
See more: Hazewinkel, Formal Groups and Applications, (25.6.15) Remark on notation.
Catalogue: ht-not-notation-for-congruence-of-curves-mod-n-and-mod-n-f. -/
def CurveModEqSMulQTypical (K : Type*) [Field K] [Algebra A K] (π : A) {q : ℕ} (hq : 2 ≤ q)
    (M : MvFormalAModule A B m) (γ δ : M.law.Curve) : Prop :=
  ∃ ε ∈ M.qTypicalCurves K π hq, γ = δ + M.curveSMul π ε

end MvFormalAModule

/-- The formal group law `W(X, Y)` of big Witt vectors over `A`, index set `ℕ+`: its `n`-th
component is the Witt addition polynomial `L_n(X; Y)` (over `ℤ`, mapped to `A`).
See more: Hazewinkel, Formal Groups and Applications, (17.1.18).
Catalogue: ht-con-the-formal-group-law-w-x-y-of-big-witt-vectors. -/
def BigWittVector.formalGroupLaw (A : Type*) [CommRing A] :
    ℕ+ → MvPowerSeries (Fin 2 × ℕ+) A :=
  fun n ↦ (MvPolynomial.map (Int.castRingHom A) (wittAdd n) : MvPolynomial (Fin 2 × ℕ+) A)
