import Canon.RingTheory.FormalGroup.FormalAModule.Frobenius
import Mathlib.Algebra.Category.CommAlgCat.Basic
import Mathlib.Algebra.MvPolynomial.Basic
import Mathlib.Data.Matrix.Mul
import Mathlib.Data.Nat.Log
import Mathlib.RingTheory.Localization.FractionRing
import Mathlib.RingTheory.MvPowerSeries.Substitution

noncomputable section

universe u v

open CategoryTheory

namespace RamifiedWittVector

variable {A : Type u} [CommRing A]

/-- The `n`-th ramified ghost polynomial `w^A_n(Z) = Z_0^{q^n} + π Z_1^{q^{n-1}} + ⋯ + π^n Z_n`.
See more: Hazewinkel, Formal Groups and Applications, §29.6, (29.6.1).
Catalogue: ht-con-ramified-witt-vector-functor. -/
def ghostPolynomial (π : A) (q n : ℕ) : MvPolynomial ℕ A :=
  ∑ i ∈ Finset.range (n + 1), MvPolynomial.C (π ^ i) * MvPolynomial.X i ^ q ^ (n - i)

end RamifiedWittVector

/-- The ramified Witt vector functor `W^A_{q,∞} : Alg_A ⥤ Alg_A` with its Frobenius `f_π`: a
functor whose value at `B` is, as a set, `B^ℕ`, with `W(φ)(b_0, b_1, …) = (φ(b_0), φ(b_1), …)`,
such that the ghost components `w^A_n` are `A`-algebra maps `W(B) → B`, together with a natural
`A`-algebra endomorphism `f_π` with `w^A_n ∘ f_π = w^A_{n+1}`.
See more: Hazewinkel, Formal Groups and Applications, §29.6, (29.6.1).
Catalogue: ht-con-ramified-witt-vector-functor. -/
structure RamifiedWittVectorFunctor (A : Type u) [CommRing A] (π : A) (q : ℕ) where
  /-- The functor `B ↦ W^A_{q,∞}(B)`. -/
  toFunctor : CommAlgCat.{v} A ⥤ CommAlgCat.{v} A
  /-- The identification of `W^A_{q,∞}(B)` with the set of sequences `(b_0, b_1, …)`. -/
  coord (B : CommAlgCat.{v} A) : toFunctor.obj B ≃ (ℕ → B)
  /-- `W(φ)` acts coordinatewise. -/
  coord_map {B C : CommAlgCat.{v} A} (φ : B ⟶ C) (x : toFunctor.obj B) :
    coord C ((toFunctor.map φ).hom x) = φ.hom ∘ coord B x
  /-- The ghost component `w^A_n`, an `A`-algebra map. -/
  ghost (n : ℕ) (B : CommAlgCat.{v} A) : toFunctor.obj B →ₐ[A] B
  /-- `w^A_n(b) = Σ_{i ≤ n} π^i b_i^{q^{n-i}}`. -/
  ghost_apply (n : ℕ) (B : CommAlgCat.{v} A) (x : toFunctor.obj B) :
    ghost n B x = MvPolynomial.aeval (coord B x) (RamifiedWittVector.ghostPolynomial π q n)
  /-- The Frobenius `f_π`, a natural `A`-algebra endomorphism. -/
  frobenius : toFunctor ⟶ toFunctor
  /-- `w^A_n ∘ f_π = w^A_{n+1}`. -/
  ghost_frobenius (n : ℕ) (B : CommAlgCat.{v} A) (x : toFunctor.obj B) :
    ghost n B ((frobenius.app B).hom x) = ghost (n + 1) B x

namespace RamifiedWittVectorFunctor

variable {A : Type u} [CommRing A] {π : A} {q : ℕ}

/-- The Verschiebung `V_q(b_0, b_1, b_2, …) = (0, b_0, b_1, …)` on `W^A_{q,∞}(B)`.
See more: Hazewinkel, Formal Groups and Applications, §29.6, (29.6.1).
Catalogue: ht-con-ramified-witt-vector-functor. -/
def verschiebung (W : RamifiedWittVectorFunctor.{u, v} A π q) (B : CommAlgCat.{v} A)
    (x : W.toFunctor.obj B) : W.toFunctor.obj B :=
  (W.coord B).symm fun k ↦ if k = 0 then 0 else W.coord B x (k - 1)

end RamifiedWittVectorFunctor

namespace FormalAModule

variable {A : Type u} [CommRing A] (K : Type v) [Field K] [Algebra A K]

/-- The coefficient matrices `a_k(V)` of the logarithm of the universal `n`-dimensional `A`-typical
formal `A`-module specialised at `V`: `a_0 = 1`, `a_k(V) = π⁻¹ Σ_{i=1}^k V_i a_{k-i}(V^{(q^i)})`,
where `V^{(q^i)}` raises every entry of every `V_j` to the power `q^i`.
See more: Hazewinkel, Formal Groups and Applications, §29.8, (29.8.2).
Catalogue: ht-con-the-explicit-simple-formal-a-module-g-n-m-x-y. -/
def typicalLogCoeff (π : A) (q : ℕ) {n : ℕ} :
    ℕ → (ℕ → Matrix (Fin n) (Fin n) A) → Matrix (Fin n) (Fin n) K
  | 0, _ => 1
  | k + 1, V => (algebraMap A K π)⁻¹ • ∑ i : Fin (k + 1),
      (V (i + 1)).map (algebraMap A K) *
        typicalLogCoeff π q (k - i) fun j ↦ (V j).map (· ^ q ^ ((i : ℕ) + 1))
termination_by k => k
decreasing_by omega

/-- The logarithm `f_V(X) = Σ_k a_k(V) X^{q^k}`, `X^{q^k} = (X_1^{q^k}, …, X_n^{q^k})`: its `i`-th
component has coefficient `a_k(V)_{ij}` at `X_j^{q^k}` and `0` at every other monomial.
See more: Hazewinkel, Formal Groups and Applications, §29.8, (29.8.2).
Catalogue: ht-con-the-explicit-simple-formal-a-module-g-n-m-x-y. -/
def typicalLog (π : A) (q : ℕ) {n : ℕ} (V : ℕ → Matrix (Fin n) (Fin n) A) (i : Fin n) :
    MvPowerSeries (Fin n) K := fun e ↦
  ∑ j, if e = Finsupp.single j (q ^ Nat.log q (e j)) then
    typicalLogCoeff K π q (Nat.log q (e j)) V i j else 0

/-- The formal `A`-module `F_V(X, Y)` over `A` obtained from the universal `n`-dimensional
`A`-typical formal `A`-module by substituting `V`: the law `F(X, Y)` and the series `[a]_F(X)`
over `A`, without constant terms, with `f_V(F(X, Y)) = f_V(X) + f_V(Y)`, `f_V([a]_F(X)) = a f_V(X)`.
`A` is a domain and `K = Frac A`, so these identities determine `F` and `[a]_F`.
See more: Hazewinkel, Formal Groups and Applications, §29.8, (29.8.2).
Catalogue: ht-con-the-explicit-simple-formal-a-module-g-n-m-x-y. -/
structure TypicalSpecialization [IsDomain A] [IsFractionRing A K] (π : A) (q n : ℕ)
    (V : ℕ → Matrix (Fin n) (Fin n) A) where
  /-- The law `F(X, Y)`; `X_j` is `X (0, j)` and `Y_j` is `X (1, j)`. -/
  law : Fin n → MvPowerSeries (Fin 2 × Fin n) A
  /-- The series `[a]_F(X)`. -/
  smul : A → Fin n → MvPowerSeries (Fin n) A
  /-- `F(0, 0) = 0`. -/
  constantCoeff_law (i : Fin n) : MvPowerSeries.constantCoeff (law i) = 0
  /-- `[a]_F(0) = 0`. -/
  constantCoeff_smul (a : A) (i : Fin n) : MvPowerSeries.constantCoeff (smul a i) = 0
  /-- `f_V(F(X, Y)) = f_V(X) + f_V(Y)`. -/
  log_law (i : Fin n) :
    (typicalLog K π q V i).subst (fun j ↦ MvPowerSeries.map (algebraMap A K) (law j)) =
      (typicalLog K π q V i).subst
          (fun j ↦ (MvPowerSeries.X (0, j) : MvPowerSeries (Fin 2 × Fin n) K)) +
        (typicalLog K π q V i).subst
          (fun j ↦ (MvPowerSeries.X (1, j) : MvPowerSeries (Fin 2 × Fin n) K))
  /-- `f_V([a]_F(X)) = a f_V(X)`. -/
  log_smul (a : A) (i : Fin n) :
    (typicalLog K π q V i).subst (fun j ↦ MvPowerSeries.map (algebraMap A K) (smul a j)) =
      algebraMap A K a • typicalLog K π q V i

variable {K} in
/-- The logarithm `f_V` of `F_V`.
See more: Hazewinkel, Formal Groups and Applications, §29.8, (29.8.2).
Catalogue: ht-con-the-explicit-simple-formal-a-module-g-n-m-x-y. -/
def TypicalSpecialization.log [IsDomain A] [IsFractionRing A K] {π : A} {q n : ℕ}
    {V : ℕ → Matrix (Fin n) (Fin n) A}
    (_F : TypicalSpecialization K π q n V) : Fin n → MvPowerSeries (Fin n) K :=
  typicalLog K π q V

variable {K} in
/-- The coefficient `a_k(V)` of `X^{q^k}` in the logarithm of `F_V`.
See more: Hazewinkel, Formal Groups and Applications, §29.8, (29.8.2).
Catalogue: ht-con-the-explicit-simple-formal-a-module-g-n-m-x-y. -/
def TypicalSpecialization.logCoeff [IsDomain A] [IsFractionRing A K] {π : A} {q n : ℕ}
    {V : ℕ → Matrix (Fin n) (Fin n) A}
    (_F : TypicalSpecialization K π q n V) (k : ℕ) : Matrix (Fin n) (Fin n) K :=
  typicalLogCoeff K π q k V

/-- The `n × n` shift matrix `N`: ones on the superdiagonal, zeros elsewhere (`N = 0` if `n = 1`).
See more: Hazewinkel, Formal Groups and Applications, §29.8, (29.8.2).
Catalogue: ht-con-the-explicit-formal-a-module-g-n-x-y-of-infinite-a-height. -/
def shiftMatrix (n : ℕ) : Matrix (Fin n) (Fin n) A :=
  Matrix.of fun a b ↦ if (b : ℕ) = a + 1 then 1 else 0

/-- The `n × n` matrix `E` with a single one, in the lower-left corner.
See more: Hazewinkel, Formal Groups and Applications, §29.8, (29.8.2).
Catalogue: ht-con-the-explicit-simple-formal-a-module-g-n-m-x-y. -/
def cornerMatrix (n : ℕ) : Matrix (Fin n) (Fin n) A :=
  Matrix.of fun a b ↦ if (a : ℕ) + 1 = n ∧ (b : ℕ) = 0 then 1 else 0

/-- The substitution for `G_{n,m}`: `V_1 = N`, `V_{m+1} = E`, all other `V_i = 0`.
See more: Hazewinkel, Formal Groups and Applications, §29.8, (29.8.2).
Catalogue: ht-con-the-explicit-simple-formal-a-module-g-n-m-x-y. -/
def dieudonneManinMatrices (n m : ℕ) (i : ℕ) : Matrix (Fin n) (Fin n) A :=
  (if i = 1 then shiftMatrix n else 0) + (if i = m + 1 then cornerMatrix n else 0)

/-- The simple formal `A`-module `G_{n,m}(X, Y)` of dimension `n` and `A`-height `n + m`
(`n, m ≥ 1` coprime in the source), with Dieudonné module `D_A(k')/D_A(k')(f_q^n - V_q^m)`.
See more: Hazewinkel, Formal Groups and Applications, §29.8, (29.8.2).
Catalogue: ht-con-the-explicit-simple-formal-a-module-g-n-m-x-y. -/
abbrev DieudonneManinSimple [IsDomain A] [IsFractionRing A K] (π : A) (q n m : ℕ) : Type _ :=
  TypicalSpecialization K π q n (dieudonneManinMatrices n m)

/-- The one-dimensional formal `A`-module `G_{1,0}(X, Y)` of `A`-height `1` (`V_1 = 1`, all other
`V_i = 0`), with Dieudonné module `D_A(k')/D_A(k')(f_q - 1)`.
See more: Hazewinkel, Formal Groups and Applications, §29.8, (29.8.2).
Catalogue: ht-con-lubin-tate-formal-group-law-height-one-case. -/
abbrev LubinTateHeightOne [IsDomain A] [IsFractionRing A K] (π : A) (q : ℕ) : Type _ :=
  TypicalSpecialization K π q 1 (dieudonneManinMatrices 1 0)

/-- The substitution for `G_{n,∞}`: `V_1 = N`, all other `V_i = 0`.
See more: Hazewinkel, Formal Groups and Applications, §29.8, (29.8.2).
Catalogue: ht-con-the-explicit-formal-a-module-g-n-x-y-of-infinite-a-height. -/
def infiniteHeightMatrices (n : ℕ) (i : ℕ) : Matrix (Fin n) (Fin n) A :=
  if i = 1 then shiftMatrix n else 0

/-- The formal `A`-module `G_{n,∞}(X, Y)` of dimension `n` and infinite `A`-height, with Dieudonné
module `D_A(k')/D_A(k')f_q^n`; `G_{1,∞}` is the additive formal group law.
See more: Hazewinkel, Formal Groups and Applications, §29.8, (29.8.2).
Catalogue: ht-con-the-explicit-formal-a-module-g-n-x-y-of-infinite-a-height. -/
abbrev DieudonneManinInfinite [IsDomain A] [IsFractionRing A K] (π : A) (q n : ℕ) : Type _ :=
  TypicalSpecialization K π q n (infiniteHeightMatrices n)

end FormalAModule
