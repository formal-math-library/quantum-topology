import Canon.RingTheory.FormalGroup.Groupoid
import Mathlib.Algebra.Algebra.Rat
import Mathlib.Algebra.Ring.TransferInstance
import Mathlib.AlgebraicGeometry.EllipticCurve.Weierstrass
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

noncomputable section

open Finset PowerSeries

/-- The twisted (skew) power series ring `A_σ[[T]]` over a ring `A` with a ring endomorphism `σ`:
power series `Σ aₙ Tⁿ` (recorded by their coefficients) multiplied subject to `T a = σ(a) T`, so
`(Σ aᵢ Tⁱ)(Σ bⱼ Tʲ) = Σ aᵢ σⁱ(bⱼ) Tⁱ⁺ʲ`; the ring structure is the instance below.
See more: Hazewinkel, Formal groups and applications, I.1.2.
Catalogue: ht-def-skew-power-series-ring. -/
@[ext]
structure SkewPowerSeries {A : Type*} [Ring A] (σ : A →+* A) where
  /-- The coefficient `aₙ` of `Tⁿ`. -/
  coeff : ℕ → A

namespace SkewPowerSeries

variable {A : Type*} [Ring A]

/-- The additive endomorphism `x ↦ a σⁿ(x)` of `A`, by which the monomial `a Tⁿ` of `A_σ[[T]]`
acts on `A`; the only place the twist `σ` enters the ring structure.
See more: Hazewinkel, Formal groups and applications, I.1.2.
Catalogue: ht-def-skew-power-series-ring. -/
def op (σ : A →+* A) (a : A) (n : ℕ) : Module.End ℤ A where
  toFun x := a * (σ ^ n) x
  map_add' x y := by rw [map_add, mul_add]
  map_smul' m x := by rw [map_zsmul, mul_smul_comm, RingHom.id_apply]

variable (σ : A →+* A)

/-- The image of `A_σ[[T]]` in `(Module.End ℤ A)[[t]]`, `Σ aₙ Tⁿ ↦ Σ (x ↦ aₙ σⁿ(x)) tⁿ`; it is a
subring because `(x ↦ a σⁱ(x)) ∘ (x ↦ b σʲ(x)) = (x ↦ a σⁱ(b) σⁱ⁺ʲ(x))`.
See more: Hazewinkel, Formal groups and applications, I.1.2.
Catalogue: ht-def-skew-power-series-ring. -/
def image : Subring (PowerSeries (Module.End ℤ A)) where
  carrier := Set.range fun f : ℕ → A => PowerSeries.mk fun n => op σ (f n) n
  mul_mem' := by
    rintro _ _ ⟨f, rfl⟩ ⟨g, rfl⟩
    refine ⟨fun n => ∑ p ∈ antidiagonal n, f p.1 * op σ 1 p.1 (g p.2),
      PowerSeries.ext fun n => LinearMap.ext fun x => ?_⟩
    simp only [PowerSeries.coeff_mk, PowerSeries.coeff_mul, LinearMap.sum_apply,
      Module.End.mul_apply, op, LinearMap.coe_mk, AddHom.coe_mk, Finset.sum_mul, one_mul, map_mul]
    refine Finset.sum_congr rfl fun p hp => ?_
    rw [← mem_antidiagonal.1 hp, pow_add, RingHom.coe_mul, Function.comp_apply, mul_assoc]
  one_mem' := ⟨fun n => if n = 0 then 1 else 0, PowerSeries.ext fun n => LinearMap.ext fun x => by
    rcases n with _ | n <;>
      simp only [op, ite_mul, one_mul, zero_mul, coeff_mk, Nat.add_eq_zero_iff, one_ne_zero,
        and_false, ↓reduceIte, pow_zero, RingHom.coe_one, id_eq, LinearMap.coe_mk, AddHom.coe_mk,
        coeff_one, Module.End.one_apply, LinearMap.zero_apply]⟩
  add_mem' := by
    rintro _ _ ⟨f, rfl⟩ ⟨g, rfl⟩
    exact ⟨f + g, PowerSeries.ext fun n => LinearMap.ext fun x => by
      simp only [op, Pi.add_apply, RingHom.coe_pow, add_mul, coeff_mk, LinearMap.coe_mk,
        AddHom.coe_mk, map_add, LinearMap.add_apply]⟩
  zero_mem' := ⟨0, PowerSeries.ext fun n => LinearMap.ext fun x => by
    simp only [op, Pi.zero_apply, RingHom.coe_pow, zero_mul, coeff_mk, LinearMap.coe_mk,
      AddHom.coe_mk, map_zero, LinearMap.zero_apply]⟩
  neg_mem' := by
    rintro _ ⟨f, rfl⟩
    exact ⟨-f, PowerSeries.ext fun n => LinearMap.ext fun x => by
      simp only [op, Pi.neg_apply, RingHom.coe_pow, neg_mul, coeff_mk, LinearMap.coe_mk,
        AddHom.coe_mk, map_neg, LinearMap.neg_apply]⟩

/-- `A_σ[[T]]` is in bijection with its image: `aₙ` is read off as `(x ↦ aₙ σⁿ(x))(1)`.
See more: Hazewinkel, Formal groups and applications, I.1.2.
Catalogue: ht-def-skew-power-series-ring. -/
def equivImage : SkewPowerSeries σ ≃ image σ where
  toFun f := ⟨_, f.coeff, rfl⟩
  invFun g := ⟨fun n => PowerSeries.coeff n (g : PowerSeries (Module.End ℤ A)) 1⟩
  left_inv f := by
    ext n; simp only [op, coeff_mk, LinearMap.coe_mk, AddHom.coe_mk, map_one, mul_one]
  right_inv := by
    rintro ⟨_, f, rfl⟩
    refine Subtype.ext (PowerSeries.ext fun n => LinearMap.ext fun x => ?_)
    simp only [op, coeff_mk, LinearMap.coe_mk, AddHom.coe_mk, map_one, mul_one]

/-- The ring `A_σ[[T]]`, transported from `image σ`: `(Σ aᵢ Tⁱ)(Σ bⱼ Tʲ) = Σ aᵢ σⁱ(bⱼ) Tⁱ⁺ʲ`.
See more: Hazewinkel, Formal groups and applications, I.1.2.
Catalogue: ht-def-skew-power-series-ring. -/
instance : Ring (SkewPowerSeries σ) := (equivImage σ).ring

variable {σ}

/-- The indeterminate `T` of `A_σ[[T]]`.
See more: Hazewinkel, Formal groups and applications, I.1.2.
Catalogue: ht-def-skew-power-series-ring. -/
def T : SkewPowerSeries σ := ⟨fun n => if n = 1 then 1 else 0⟩

/-- The constant `a ∈ A` as an element of `A_σ[[T]]`.
See more: Hazewinkel, Formal groups and applications, I.1.2.
Catalogue: ht-def-skew-power-series-ring. -/
def C (a : A) : SkewPowerSeries σ := ⟨fun n => if n = 0 then a else 0⟩

end SkewPowerSeries

namespace FormalGroup

open SkewPowerSeries

variable {K : Type*} [Field K] {σ : K →+* K}

/-- Honda's coefficients: for `u(T) = π + Σ_{i ≥ 1} sᵢ Tⁱ ∈ K_σ[[T]]`, the coefficients `bₙ` of
`u(T)⁻¹ π = Σ bₙ Tⁿ` (7.2.1), i.e. `b₀ = 1` and `π bₙ₊₁ + Σ_{i=0}^{n} sᵢ₊₁ σⁱ⁺¹(bₙ₋ᵢ) = 0`
(`π = 0` gives `bₙ = 0` for `n ≥ 1`).
See more: Hazewinkel, Formal groups and applications, §7.2, equations (7.2.1)-(7.2.3).
Catalogue: ht-con-honda-formal-group-law-2. -/
def hondaCoeff (u : SkewPowerSeries σ) : ℕ → K
  | 0 => 1
  | n + 1 => -(u.coeff 0)⁻¹ *
      ∑ i ∈ range (n + 1), u.coeff (i + 1) * (σ ^ (i + 1)) (hondaCoeff u (n - i))
decreasing_by omega

/-- Honda's logarithm `f(X) = X + Σ_{i ≥ 1} bᵢ X^{qⁱ}` (7.2.2), with `bᵢ` from `hondaCoeff`
(`q ≥ 2` in the source; for `q ≤ 1` the exponents collide and the formula is not the source's).
See more: Hazewinkel, Formal groups and applications, §7.2, equations (7.2.1)-(7.2.3).
Catalogue: ht-con-honda-formal-group-law-2. -/
def hondaLog (u : SkewPowerSeries σ) (q : ℕ) : PowerSeries K :=
  PowerSeries.mk fun m => ∑ n ∈ range (m + 1), if q ^ n = m then hondaCoeff u n else 0

/-- `F` is the formal group law obtained from `u(T)` by Honda's method, `F = f⁻¹(f(X) + f(Y))`
(7.2.3) with `f = hondaLog u q`, stated without the inverse: `f(F(X, Y)) = f(X) + f(Y)` in
`K[[X, Y]]`. Honda's theorem is that such `F` exists with coefficients in `A`.
See more: Hazewinkel, Formal groups and applications, §7.2, equations (7.2.1)-(7.2.3).
Catalogue: ht-con-honda-formal-group-law-2. -/
def IsHonda (u : SkewPowerSeries σ) (q : ℕ) (F : FormalGroup K) : Prop :=
  (hondaLog u q).subst F.toPowerSeries =
    (hondaLog u q).subst (MvPowerSeries.X 0 : MvPowerSeries (Fin 2) K) +
      (hondaLog u q).subst (MvPowerSeries.X 1 : MvPowerSeries (Fin 2) K)

end FormalGroup

/-- The power series `f_L(X) = Σ_{n ≥ 1} n⁻¹ a(n) Xⁿ` associated to the formal Dirichlet series
`L(s) = Σ_{n ≥ 1} a(n) n⁻ˢ`, over a `ℚ`-algebra; `a 0` is ignored, as in Mathlib's `LSeries`.
The Euler factor (33.1.2)-(33.1.3) is a hypothesis of the results about `f_L`, not of `f_L`.
See more: Hazewinkel, Formal groups and applications, (33.1.1), (33.1.4).
Catalogue: ht-con-power-series-fl-x-associated-to-a-dirichlet-series-with-an-e. -/
def LSeries.powerSeries {R : Type*} [CommRing R] [Algebra ℚ R] (a : ℕ → R) : PowerSeries R :=
  PowerSeries.mk fun n => (n : ℚ)⁻¹ • a n

/-- `F` is the formal group law of the Weierstrass curve `W` (Silverman IV.1, parameter
`z = -x/y`, `w = -1/y`): with `w(z)` the solution, without constant term, of
`w = z³ + a₁zw + a₂z²w + a₃w² + a₄zw² + a₆w³`, the points `(z₁, w(z₁))`, `(z₂, w(z₂))` and
`-P(F(z₁, z₂)) = (-F, -w(F)) / (1 - a₁F - a₃w(F))` are collinear in the `(z, w)`-plane (third row
cleared of the unit denominator), i.e. `P(z₁) + P(z₂) = P(F(z₁, z₂))`.
See more: Rezk, Notes on the Hopkins–Miller theorem, Example 3.4.
Catalogue: ht-con-formal-group-law-of-an-elliptic-curve-2. -/
def WeierstrassCurve.IsFormalGroupLaw {R : Type*} [CommRing R] (W : WeierstrassCurve R)
    (F : FormalGroup R) : Prop :=
  ∃ w : PowerSeries R, PowerSeries.constantCoeff w = 0 ∧
    w = X ^ 3 + W.a₁ • (X * w) + W.a₂ • (X ^ 2 * w) + W.a₃ • w ^ 2 + W.a₄ • (X * w ^ 2) +
      W.a₆ • w ^ 3 ∧
    Matrix.det !![1, MvPowerSeries.X 0, w.subst (MvPowerSeries.X 0 : MvPowerSeries (Fin 2) R);
      1, MvPowerSeries.X 1, w.subst (MvPowerSeries.X 1 : MvPowerSeries (Fin 2) R);
      1 - W.a₁ • F.toPowerSeries - W.a₃ • w.subst F.toPowerSeries, -F.toPowerSeries,
        -w.subst F.toPowerSeries] = 0

end
