import Mathlib.Algebra.Category.CommAlgCat.Basic
import Mathlib.Algebra.Category.Grp.Basic
import Mathlib.RingTheory.MvPolynomial.Symmetric.FundamentalTheorem
import Mathlib.RingTheory.PowerSeries.Derivative
import Mathlib.RingTheory.PowerSeries.Inverse

noncomputable section

open PowerSeries CategoryTheory

universe v

/-- A pre-λ-ring: a commutative ring `R` with maps `λ^n : R → R` (`n ≥ 0`) such that `λ^0 x = 1`,
`λ^1 x = x` and `λ^n (x + y) = ∑_{i + j = n} λ^i x · λ^j y`.
See more: Hazewinkel, Formal Groups and Applications, (E.2.1), unnumbered.
Catalogue: ht-def-ring. -/
class PreLambdaRing (R : Type*) [CommRing R] where
  /-- The operation `λ^n`. -/
  lambda : ℕ → R → R
  lambda_zero (x : R) : lambda 0 x = 1
  lambda_one (x : R) : lambda 1 x = x
  lambda_add (n : ℕ) (x y : R) :
    lambda n (x + y) = ∑ ij ∈ Finset.antidiagonal n, lambda ij.1 x * lambda ij.2 y

/-- A homomorphism of pre-λ-rings: a ring homomorphism `φ` with `φ ∘ λ^i = λ^i ∘ φ` for all `i`.
See more: Hazewinkel, Formal Groups and Applications, (E.2.1), unnumbered.
Catalogue: ht-def-homomorphism-of-pre-rings. -/
structure PreLambdaRingHom (R S : Type*) [CommRing R] [CommRing S] [PreLambdaRing R]
    [PreLambdaRing S] extends R →+* S where
  map_lambda' (n : ℕ) (x : R) :
    toFun (PreLambdaRing.lambda n x) = PreLambdaRing.lambda n (toFun x)

namespace PowerSeries

variable (A : Type*) [CommRing A]

/-- The underlying group of `Λ(A) = 1 + tA⟦t⟧`: units of `A⟦t⟧` with constant coefficient `1`;
its multiplication (of power series) is the addition of `Λ(A)`.
See more: Hazewinkel, Formal Groups and Applications, (E.2.1), unnumbered.
Catalogue: ht-con-the-pre-ring-structure-on-a-1-ta-t. -/
def lambdaGroup : Subgroup A⟦X⟧ˣ where
  carrier := {f | constantCoeff (f : A⟦X⟧) = 1}
  mul_mem' {f g} hf hg := by
    simp only [Set.mem_ofPred_eq, Units.val_mul, map_mul] at hf hg ⊢
    rw [hf, hg, mul_one]
  one_mem' := by simp only [Set.mem_ofPred_eq, Units.val_one, constantCoeff_one]
  inv_mem' {f} hf := by
    have h := congrArg constantCoeff f.mul_inv
    rwa [map_mul, hf, one_mul, map_one] at h

/-- `Λ(A) = 1 + tA⟦t⟧` as an additive group: `lambdaGroup A` with the product of power series
written `+` and the series `1` written `0`, leaving `*` free for the product of `Λ(A)`.
See more: Hazewinkel, Formal Groups and Applications, (E.2.1), unnumbered.
Catalogue: ht-con-the-pre-ring-structure-on-a-1-ta-t. -/
def Lambda : Type _ := Additive (lambdaGroup A)

/-- The addition of `Λ(A)`: the product of power series.
See more: Hazewinkel, Formal Groups and Applications, (E.2.1), unnumbered.
Catalogue: ht-con-the-pre-ring-structure-on-a-1-ta-t. -/
instance : AddCommGroup (Lambda A) := inferInstanceAs (AddCommGroup (Additive (lambdaGroup A)))

variable {A}

/-- The unit power series underlying an element of `Λ(A)`.
See more: Hazewinkel, Formal Groups and Applications, (E.2.1), unnumbered.
Catalogue: ht-con-the-pre-ring-structure-on-a-1-ta-t. -/
@[coe] def Lambda.toUnits (f : Lambda A) : A⟦X⟧ˣ := (Additive.toMul f : lambdaGroup A)

/-- Elements of `Λ(A)` coerce to units of `A⟦t⟧`.
See more: Hazewinkel, Formal Groups and Applications, (E.2.1), unnumbered.
Catalogue: ht-con-the-pre-ring-structure-on-a-1-ta-t. -/
instance : CoeOut (Lambda A) A⟦X⟧ˣ := ⟨Lambda.toUnits⟩

/-- The element `1 + c_1 t + c_2 t^2 + ⋯` of `Λ(A)` (the value `c 0` is ignored).
See more: Hazewinkel, Formal Groups and Applications, (E.2.1), unnumbered.
Catalogue: ht-con-the-pre-ring-structure-on-a-1-ta-t. -/
def lambdaMk (c : ℕ → A) : Lambda A :=
  have h : constantCoeff (mk fun n ↦ if n = 0 then (1 : A) else c n) = 1 := by
    simp only [constantCoeff_mk, ↓reduceIte]
  Additive.ofMul ⟨⟨mk fun n ↦ if n = 0 then 1 else c n,
    invOfUnit (mk fun n ↦ if n = 0 then 1 else c n) 1,
    mul_invOfUnit _ 1 (by rw [h, Units.val_one]), invOfUnit_mul _ 1 (by rw [h, Units.val_one])⟩, h⟩

variable (A) in
/-- The element `1 - a t` of `Λ(A)`; `1 - t` is the unit element of `Λ(A)`.
See more: Hazewinkel, Formal Groups and Applications, (E.2.1), unnumbered; (E.2.2), unnumbered.
Catalogue: ht-con-the-pre-ring-structure-on-a-1-ta-t. -/
def lambdaLinear (a : A) : Lambda A := lambdaMk fun n ↦ if n = 1 then -a else 0

/-- A symmetric polynomial `p` in `N` formal roots `ξ_i` of `f = ∏ (1 - ξ_i t)`, evaluated: the
polynomial `q` with `q(e_1, …, e_N) = p` (unique: `esymmAlgHom` is injective; it exists when `p`
is symmetric) evaluated at `e_i = (-1)^i a_i`, `a_i` the coefficient of `t^i` in `f`.
See more: Hazewinkel, Formal Groups and Applications, (E.2.1), unnumbered.
Catalogue: ht-con-the-pre-ring-structure-on-a-1-ta-t. -/
def evalSymmAtRoots (f : A⟦X⟧) {N : ℕ} (p : MvPolynomial (Fin N) A) : A :=
  MvPolynomial.aeval (fun i : Fin N ↦ (-1) ^ (i.val + 1) * coeff (i.val + 1) f)
    (Function.invFun (fun q ↦ (MvPolynomial.esymmAlgHom (Fin N) A N q : MvPolynomial (Fin N) A)) p)

/-- The product of `Λ(A)`: `f ∗ g = ∏_{i,j} (1 - ξ_i η_j t) = ∏_i g(ξ_i t)`, the coefficient of
`t^k` computed in `k` formal roots `ξ_i` of `f`.
See more: Hazewinkel, Formal Groups and Applications, (E.2.1), unnumbered.
Catalogue: ht-con-the-pre-ring-structure-on-a-1-ta-t. -/
def lambdaMul (f g : Lambda A) : Lambda A :=
  lambdaMk fun k ↦ evalSymmAtRoots ((f : A⟦X⟧ˣ) : A⟦X⟧)
    (coeff k (∏ i : Fin k, rescale (MvPolynomial.X i : MvPolynomial (Fin k) A)
      (PowerSeries.map MvPolynomial.C ((g : A⟦X⟧ˣ) : A⟦X⟧))))

/-- The λ-operations of `Λ(A)`: `λ^r f = ∏_{i_1 < ⋯ < i_r} (1 - ξ_{i_1} ⋯ ξ_{i_r} t)`, the
coefficient of `t^k` computed in `k r` formal roots `ξ_i` of `f`; `λ^0 f = 1 - t`.
See more: Hazewinkel, Formal Groups and Applications, (E.2.1), unnumbered.
Catalogue: ht-con-the-pre-ring-structure-on-a-1-ta-t. -/
def lambdaOp (r : ℕ) (f : Lambda A) : Lambda A :=
  lambdaMk fun k ↦ evalSymmAtRoots ((f : A⟦X⟧ˣ) : A⟦X⟧)
    (coeff k (∏ S ∈ (Finset.univ : Finset (Fin (k * r))).powersetCard r,
      (1 - C (∏ i ∈ S, (MvPolynomial.X i : MvPolynomial (Fin (k * r)) A)) * X)))

/-- The coefficients of `lambdaMk c`.
See more: Hazewinkel, Formal Groups and Applications, (E.2.1), unnumbered.
Catalogue: ht-con-the-pre-ring-structure-on-a-1-ta-t. -/
@[simp] theorem coeff_lambdaMk (c : ℕ → A) (n : ℕ) :
    coeff n ((lambdaMk c : A⟦X⟧ˣ) : A⟦X⟧) = if n = 0 then 1 else c n :=
  coeff_mk n fun n ↦ if n = 0 then 1 else c n

end PowerSeries

namespace PreLambdaRing

variable {R : Type*} [CommRing R] [PreLambdaRing R]

/-- The map `L_R : R → Λ(R)`, `x ↦ 1 - λ^1(x) t + λ^2(x) t^2 - λ^3(x) t^3 + ⋯`.
See more: Hazewinkel, Formal Groups and Applications, (E.2.1), unnumbered.
Catalogue: ht-def-special-ring. -/
def lambdaSeries (x : R) : Lambda R := lambdaMk fun n ↦ (-1) ^ n * lambda n x

/-- The Adams operations `ψ^n x`: `∑_{i ≥ 1} ψ^i(x) t^i = -t (d/dt) log L_R(x)`, i.e. the
coefficient of `t^n` in `-t L_R(x)' L_R(x)⁻¹` (so `ψ^0 x = 0`).
See more: Hazewinkel, Formal Groups and Applications, (E.2.1), unnumbered.
Catalogue: ht-def-adams-operations-2. -/
def adams (n : ℕ) (x : R) : R :=
  coeff n (-(X * d⁄dX R ((lambdaSeries x : R⟦X⟧ˣ) : R⟦X⟧)) *
    (((lambdaSeries x : R⟦X⟧ˣ)⁻¹ : R⟦X⟧ˣ) : R⟦X⟧))

end PreLambdaRing

open PreLambdaRing in
/-- A λ-ring (special λ-ring): a pre-λ-ring `R` for which `L_R : R → Λ(R)` is a homomorphism of
pre-λ-rings, i.e. (additivity being automatic) sends `1` to `1 - t`, products to `∗`-products and
`λ^n` to `λ^n`.
See more: Hazewinkel, Formal Groups and Applications, (E.2.1), unnumbered.
Catalogue: ht-def-special-ring. -/
class IsLambdaRing (R : Type*) [CommRing R] [PreLambdaRing R] : Prop where
  lambdaSeries_one : lambdaSeries (1 : R) = lambdaLinear R 1
  lambdaSeries_mul (x y : R) : lambdaSeries (x * y) = lambdaMul (lambdaSeries x) (lambdaSeries y)
  lambdaSeries_lambda (n : ℕ) (x : R) : lambdaSeries (lambda n x) = lambdaOp n (lambdaSeries x)

namespace PowerSeries

/-- `Λ(φ) : Λ(B) → Λ(C)` for a ring homomorphism `φ`, applying `φ` to coefficients.
See more: Hazewinkel, Formal Groups and Applications, (E.2.2), unnumbered.
Catalogue: ht-con-the-functors-a-a-1-d-a-and-the-natural-transformation-a. -/
def lambdaMap {B C : Type*} [CommRing B] [CommRing C] (φ : B →+* C) :
    Lambda B →+ Lambda C :=
  MonoidHom.toAdditive <|
    ((Units.map (PowerSeries.map φ).toMonoidHom).comp (lambdaGroup B).subtype).codRestrict _
    fun f ↦ by
      have hf : constantCoeff ((f : B⟦X⟧ˣ) : B⟦X⟧) = 1 := f.2
      show constantCoeff (PowerSeries.map φ ((f : B⟦X⟧ˣ) : B⟦X⟧)) = 1
      rw [← coeff_zero_eq_constantCoeff_apply, coeff_map, coeff_zero_eq_constantCoeff_apply, hf,
        map_one]

variable (A : Type*) [CommRing A]

/-- The functor `Λ_A^1 : Alg_A → Group`, `B ↦ (Λ(B), +)`, the underlying (abelian) group of `Λ_A`.
See more: Hazewinkel, Formal Groups and Applications, (E.2.2), unnumbered.
Catalogue: ht-con-the-functors-a-a-1-d-a-and-the-natural-transformation-a. -/
def lambdaFunctor : CommAlgCat.{v} A ⥤ AddCommGrpCat.{v} where
  obj B := AddCommGrpCat.of (Lambda B)
  map φ := AddCommGrpCat.ofHom (lambdaMap (φ.hom : _ →+* _))
  map_id _ := rfl
  map_comp _ _ := rfl

/-- The functor morphism `λ_A : D_A → Λ_A^1`, `b ↦ 1 - b t`, with `D_A = forget (CommAlgCat A)`.
See more: Hazewinkel, Formal Groups and Applications, (E.2.2), unnumbered.
Catalogue: ht-con-the-functors-a-a-1-d-a-and-the-natural-transformation-a. -/
def lambdaNatTrans : forget (CommAlgCat.{v} A) ⟶ lambdaFunctor A ⋙ forget AddCommGrpCat.{v} where
  app B := TypeCat.ofHom fun b : B ↦ lambdaLinear B b
  naturality B C φ := by
    ext b
    change lambdaLinear C (φ.hom b) = lambdaMap (φ.hom : B →+* C) (lambdaLinear B b)
    apply Subtype.ext
    apply Units.ext
    ext n
    change coeff n ((lambdaMk (A := C) _ : C⟦X⟧ˣ) : C⟦X⟧) =
      coeff n (PowerSeries.map (φ.hom : B →+* C) ((lambdaMk (A := B) _ : B⟦X⟧ˣ) : B⟦X⟧))
    rw [coeff_map, coeff_lambdaMk, coeff_lambdaMk]
    split_ifs <;> simp only [RingHom.coe_coe, map_one, map_neg, map_zero]

end PowerSeries
