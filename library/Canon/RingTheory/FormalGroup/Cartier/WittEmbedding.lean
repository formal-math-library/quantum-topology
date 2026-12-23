import Canon.RingTheory.FormalGroup.Cartier.Ring
import Canon.RingTheory.LambdaRing.Basic
import Mathlib.RingTheory.PowerSeries.Exp
import Mathlib.RingTheory.PowerSeries.Substitution

noncomputable section

open CategoryTheory

universe u v

namespace PowerSeries

variable (p : ℕ)

/-- The series `d(X) = d_0 X + d_1 X^p + d_2 X^{p^2} + ⋯ ∈ ℚ⟦X⟧` of a sequence `d_i ∈ ℚ`: the
coefficient of `X^n` is `d_i` if `n = p^i` and `0` otherwise (so `d(0) = 0`).
See more: Hazewinkel, Formal Groups and Applications, §2.3, unnumbered / (2.3.2).
Catalogue: ht-con-artin-hasse-whaples-witt-exponential. -/
def artinHasseWhaplesWittArg (d : ℕ → ℚ) : ℚ⟦X⟧ :=
  mk fun n ↦ if p ^ Nat.log p n = n then d (Nat.log p n) else 0

/-- The generalized Artin–Hasse–Whaples–Witt exponential `exp(d(X)) = ∑_{n ≥ 0} c_n X^n ∈ ℚ⟦X⟧`,
`d(X) = d_0 X + d_1 X^p + d_2 X^{p^2} + ⋯`: the exponential series with `d(X)` substituted; its
coefficient of `X^n` is `c_n`.
See more: Hazewinkel, Formal Groups and Applications, §2.3, unnumbered / (2.3.2).
Catalogue: ht-con-artin-hasse-whaples-witt-exponential. -/
def artinHasseWhaplesWittExp (d : ℕ → ℚ) : ℚ⟦X⟧ :=
  (exp ℚ).subst (artinHasseWhaplesWittArg p d)

variable {A : Type*} [CommRing A]

/-- The canonical λ-ring homomorphism `L_A : Λ(A) → Λ(Λ(A))`,
`L_A(f) = 1 - λ^1(f) t + λ^2(f) t^2 - λ^3(f) t^3 + ⋯`, built from the λ-operations of `Λ(A)` and
recorded as the power series `∑_n (-1)^n λ^n(f) t^n ∈ Λ(A)⟦t⟧` (constant term `λ^0 f = 1 - t`, the
unit of `Λ(A)`); `Λ(A)` is not yet a ring in the library, so this series is not yet packaged as an
element of `Λ(Λ(A))`.
See more: Hazewinkel, Formal Groups and Applications, Remark (17.6.29).
Catalogue: ht-def-canonical-ring-homomorphism-l-a-a-a. -/
def lambdaLambdaSeries (f : Lambda A) : (Lambda A)⟦X⟧ :=
  mk fun n ↦ ((-1 : ℤ) ^ n) • lambdaOp n f

end PowerSeries

namespace InfiniteDimFormalGroup.FGA.CartierRing

attribute [local instance] FGA.isComm

variable (A : Type u) [CommRing A]

/-- The subring `R(A) = {∑_{n ≥ 1} V_n⟨a_n⟩ f_n : a_n ∈ A}` of `Cart(A)`: the operators `x` for
which there are `a_1, a_2, … ∈ A` such that, for every formal group law `F`, every curve `γ` and
the Frobenius operators `f_n` of every Cartier–Dieudonné module of `F`, `x(γ)` is the limit of the
partial `F`-sums `V_1⟨a_1⟩ f_1 γ +_F ⋯ +_F V_N⟨a_N⟩ f_N γ`.
See more: Hazewinkel, Formal Groups and Applications, (28.1.2).
Catalogue: ht-con-the-subring-r-a-cart-a. -/
def wittSubring : Set (CartierRing.{u, v} A) :=
  {x | ∃ a : ℕ+ → A, ∀ (F : FGA.{u, v} A) (M : F.law.CartierDieudonneModule) (γ : F.law.Curve),
    Filter.Tendsto (fun N : ℕ ↦ (List.range N).foldr (fun i (σ : F.law.Curve) ↦ Mor.add F.law
        (NatTrans.app (verschiebungOperator (A := A) i.succPNat * homothetyOperator (a i.succPNat))
          F (M.frobenius i.succPNat γ)) σ) (0 : F.law.Curve))
      Filter.atTop (nhds (X := F.law.Curve) (NatTrans.app x F γ))}

end InfiniteDimFormalGroup.FGA.CartierRing
