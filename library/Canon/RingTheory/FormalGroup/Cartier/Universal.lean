import Canon.RingTheory.FormalGroup.Cartier.Curves
import Mathlib.NumberTheory.Divisors
import Mathlib.RingTheory.MvPolynomial.WeightedHomogeneous

noncomputable section

/-- An expression `Σ_{s ≥ 1, j} V_s⟨a_{s,j}⟩δ_j`, `a_{s,j} ∈ R`, by its coefficients; `C n r j i` is
the structure constant `C(n, r)_{j,i}`, the coefficient of `V_rδ_j` in `f_nδ_i`.
See more: Hazewinkel, Formal Groups and Applications, (27.5.16).
Catalogue: ht-con-construction-of-the-universal-curve-module-lc. -/
@[ext]
structure CurveExpression (R : Type*) (m : ℕ) (C : ℕ+ → ℕ+ → Fin m → Fin m → R) where
  /-- The coefficient `a_{s,j}`. -/
  coeff : ℕ+ → Fin m → R

namespace CurveExpression
variable {R : Type*} [CommRing R] {m : ℕ} {C : ℕ+ → ℕ+ → Fin m → Fin m → R}
/-- `P · ∏_{d ≤ n} (1 - r_d X^d)⁻¹`, `r_d = -coeff d` of the stage before.
See more: Hazewinkel, Formal Groups and Applications, (27.5.16).
Catalogue: ht-con-construction-of-the-universal-curve-module-lc. -/
def teichmullerSumAux (P : PowerSeries R) : ℕ → PowerSeries R
  | 0 => P
  | n + 1 => teichmullerSumAux P n * PowerSeries.mk fun k ↦
      if n + 1 ∣ k then (-PowerSeries.coeff (n + 1) (teichmullerSumAux P n)) ^ (k / (n + 1)) else 0

/-- `r_n(a_1, …, a_k)` of (27.5.20), `Σ_t a_tⁿ = Σ_{d ∣ n} d r_d^{n/d}`, defined integrally by
`∏_t (1 - a_t X) = ∏_{n ≥ 1} (1 - r_n Xⁿ)`; `r_1 = Σ_t a_t`.
See more: Hazewinkel, Formal Groups and Applications, (27.5.16).
Catalogue: ht-con-construction-of-the-universal-curve-module-lc. -/
def teichmullerSumCoeff (s : Multiset R) (n : ℕ) : R :=
  -PowerSeries.coeff n
    (teichmullerSumAux (s.map fun a ↦ 1 - PowerSeries.C a * PowerSeries.X).prod (n - 1))

variable (C) in
/-- The terms at `(s, j)` after rewriting (27.5.19)–(27.5.22) the terms `input s j`: the input plus
`r_i(b)^{s/(di)} C(i, s/(di))_{j,k}` for `d ∣ s`, `d < s`, `2 ≤ i ∣ s/d`, `b` the terms at `(d, k)`.
See more: Hazewinkel, Formal Groups and Applications, (27.5.16).
Catalogue: ht-con-construction-of-the-universal-curve-module-lc. -/
def rewriteTerms (input : ℕ → Fin m → Multiset R) (s : ℕ) (j : Fin m) : Multiset R :=
  input s j + ∑ d ∈ s.properDivisors.attach, ∑ i ∈ (s / (d : ℕ)).divisors with 2 ≤ i,
    ∑ k : Fin m, {teichmullerSumCoeff (rewriteTerms input d.1 k) i ^ (s / d / i) *
      C i.toPNat' (s / d / i).toPNat' j k}
termination_by s
decreasing_by exact (Nat.mem_properDivisors.1 d.2).2

/-- The standard form of a sum of terms: `a_{s,j}` is the sum of the rewritten terms at `(s, j)`.
See more: Hazewinkel, Formal Groups and Applications, (27.5.16).
Catalogue: ht-con-construction-of-the-universal-curve-module-lc. -/
def normalize (input : ℕ → Fin m → Multiset R) : CurveExpression R m C :=
  ⟨fun s j ↦ (rewriteTerms C input s j).sum⟩

/-- The coefficient `a_{s,j}` at `s : ℕ`, zero at `s = 0`.
See more: Hazewinkel, Formal Groups and Applications, (27.5.16).
Catalogue: ht-con-construction-of-the-universal-curve-module-lc. -/
def coeffNat (x : CurveExpression R m C) (s : ℕ) (j : Fin m) : R :=
  if h : 0 < s then x.coeff ⟨s, h⟩ j else 0

/-- The sum of two expressions: the rewriting of the union of their terms.
See more: Hazewinkel, Formal Groups and Applications, (27.5.16).
Catalogue: ht-con-construction-of-the-universal-curve-module-lc. -/
instance : Add (CurveExpression R m C) :=
  ⟨fun x y ↦ normalize fun s j ↦ {x.coeffNat s j, y.coeffNat s j}⟩

/-- The zero, the empty expression: all `a_{s,j} = 0`.
See more: Hazewinkel, Formal Groups and Applications, (27.5.16).
Catalogue: ht-con-construction-of-the-universal-curve-module-lc. -/
instance : Zero (CurveExpression R m C) :=
  ⟨⟨fun _ _ ↦ 0⟩⟩

/-- The topology: coefficientwise with `R` discrete (neighbourhoods of `0`: `a_{s,j} = 0`, `s < n`).
See more: Hazewinkel, Formal Groups and Applications, (27.5.16).
Catalogue: ht-con-construction-of-the-universal-curve-module-lc. -/
instance : TopologicalSpace (CurveExpression R m C) :=
  TopologicalSpace.induced coeff
    (@Pi.topologicalSpace ℕ+ _ fun _ ↦ @Pi.topologicalSpace (Fin m) _ fun _ ↦ ⊥)

/-- The basis element `δ_i`.
See more: Hazewinkel, Formal Groups and Applications, (27.5.16).
Catalogue: ht-con-construction-of-the-universal-curve-module-lc. -/
def basis (i : Fin m) : CurveExpression R m C := ⟨fun s j ↦ if (s : ℕ) = 1 ∧ j = i then 1 else 0⟩

/-- `V_r(Σ V_s⟨a_s⟩δ_j) = Σ V_{rs}⟨a_s⟩δ_j`.
See more: Hazewinkel, Formal Groups and Applications, (27.5.16).
Catalogue: ht-con-construction-of-the-universal-curve-module-lc. -/
def verschiebung (r : ℕ+) (x : CurveExpression R m C) : CurveExpression R m C :=
  ⟨fun s j ↦ if (r : ℕ) ∣ s then x.coeffNat (s / r) j else 0⟩

/-- `⟨a⟩(Σ V_s⟨a_s⟩δ_j) = Σ V_s⟨aˢ a_s⟩δ_j`.
See more: Hazewinkel, Formal Groups and Applications, (27.5.16).
Catalogue: ht-con-construction-of-the-universal-curve-module-lc. -/
def homothety (a : R) (x : CurveExpression R m C) : CurveExpression R m C :=
  ⟨fun s j ↦ a ^ (s : ℕ) * x.coeff s j⟩

/-- `f_n(Σ V_s⟨a_s⟩δ_j) = Σ d V_{s/d}⟨a_s^{n/d}⟩f_{n/d}δ_j`, `d = (s, n)` (27.5.23): `d` copies of
`a_s^{rn/d} C(n/d, r)_{k,j}` at position `rs/d`, then rewritten.
See more: Hazewinkel, Formal Groups and Applications, (27.5.16).
Catalogue: ht-con-construction-of-the-universal-curve-module-lc. -/
def frobenius (n : ℕ+) (x : CurveExpression R m C) : CurveExpression R m C :=
  normalize fun N k ↦ ∑ d ∈ (n : ℕ).divisors, ∑ e ∈ N.divisors with (e * d).gcd n = d,
    ∑ j : Fin m, Multiset.replicate d
      (x.coeffNat (e * d) j ^ (N / e * (n / d)) * C (n / d : ℕ).toPNat' (N / e).toPNat' k j)

end CurveExpression
/-- The ring `Lc = ℤ[C(n, r)_{j,i} | n ∈ ℕ \ {1}, r ∈ ℕ, i, j ∈ {1, …, m}]`.
See more: Hazewinkel, Formal Groups and Applications, (27.5.16).
Catalogue: ht-con-construction-of-the-universal-curve-module-lc. -/
abbrev UniversalCurveRing (m : ℕ) : Type := MvPolynomial ({n : ℕ+ // n ≠ 1} × ℕ+ × Fin m × Fin m) ℤ

namespace UniversalCurveRing
variable {m : ℕ}
/-- `C(n, r)_{j,i} ∈ Lc`: the indeterminate for `n ≠ 1`; `C(1, r)_{j,i} = δ_{r,1} δ_{j,i}`.
See more: Hazewinkel, Formal Groups and Applications, (27.5.16).
Catalogue: ht-con-construction-of-the-universal-curve-module-lc. -/
def structureConst (n r : ℕ+) (j i : Fin m) : UniversalCurveRing m :=
  if h : n = 1 then (if r = 1 ∧ j = i then 1 else 0) else MvPolynomial.X (⟨n, h⟩, r, j, i)

/-- The grading of `Lc`: `C(n, r)_{j,i}` has degree `nr - 1`.
See more: Hazewinkel, Formal Groups and Applications, (27.5.16).
Catalogue: ht-con-construction-of-the-universal-curve-module-lc. -/
def weight (v : {n : ℕ+ // n ≠ 1} × ℕ+ × Fin m × Fin m) : ℕ := (v.1.1 : ℕ) * v.2.1 - 1

variable (m) in
/-- The universal curve module `𝔊e`: expressions over `Lc` with sums, `⟨a⟩`, `V_n`, `f_n` and
`f_nδ_i = Σ V_s⟨C(n, s)_{j,i}⟩δ_j`; not a `Cart(Lc)`-module.
See more: Hazewinkel, Formal Groups and Applications, (27.5.16).
Catalogue: ht-con-construction-of-the-universal-curve-module-lc. -/
abbrev curveModule : Type := CurveExpression (UniversalCurveRing m) m structureConst

/-- `Y_{n,l,s,j,i} ∈ Lc`: `f_nf_lδ_i = Σ_{s,j} V_s⟨Y_{n,l,s,j,i}⟩δ_j` in `𝔊e`.
See more: Hazewinkel, Formal Groups and Applications, (27.5.28).
Catalogue: ht-def-the-universal-ring-l-c. -/
def frobeniusComp (n l s : ℕ+) (j i : Fin m) : UniversalCurveRing m :=
  (((CurveExpression.basis i : curveModule m).frobenius l).frobenius n).coeff s j

variable (m) in
/-- The ideal `𝔞 ⊆ Lc` generated by the `C(nl, t)_{j,i} - Y_{n,l,t,j,i}`.
See more: Hazewinkel, Formal Groups and Applications, (27.5.28).
Catalogue: ht-def-the-universal-ring-l-c. -/
def ideal : Ideal (UniversalCurveRing m) :=
  Ideal.span (Set.range fun p : ℕ+ × ℕ+ × ℕ+ × Fin m × Fin m ↦
    structureConst (p.1 * p.2.1) p.2.2.1 p.2.2.2.1 p.2.2.2.2 -
      frobeniusComp p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2)

end UniversalCurveRing
/-- The universal ring `L̄c = Lc ⧸ 𝔞`.
See more: Hazewinkel, Formal Groups and Applications, (27.5.28).
Catalogue: ht-def-the-universal-ring-l-c. -/
abbrev UniversalCartierRing (m : ℕ) : Type := UniversalCurveRing m ⧸ UniversalCurveRing.ideal m

/-- The universal `Cart(L̄c)`-module `𝔊̄e`: the construction of `𝔊e` over `L̄c`, with the classes
of the `C(n, r)_{j,i}`.
See more: Hazewinkel, Formal Groups and Applications, Remark (27.5.33).
Catalogue: ht-con-the-universal-cart-l-c-module-e. -/
abbrev UniversalCartierRing.cartierModule (m : ℕ) : Type :=
  CurveExpression (UniversalCartierRing m) m fun n r j i ↦
    Ideal.Quotient.mk _ (UniversalCurveRing.structureConst n r j i)

namespace InfiniteDimFormalGroup
variable {A : Type*} [CommRing A] {m : ℕ}
/-- The structure coefficients of an `m`-dimensional commutative law `F`: the unique `c(n, r, j, i)`
with `f_nδ_i(t) = Σ_{r,j} V_r⟨c(n, r, j, i)⟩δ_j(t)` (`f_n` of `D`; every `n ≥ 1`).
See more: Hazewinkel, Formal Groups and Applications, (27.4.1)-(27.4.2).
Catalogue: ht-def-structure-coefficients-of-a-formal-group-law-s-cartier-modul. -/
def structureCoeff (F : InfiniteDimFormalGroup A (Fin m)) [F.IsComm]
    (D : F.CartierDieudonneModule) (hδ : F.IsVBasis (Curve.standard F))
    (n r : ℕ+) (j i : Fin m) : A :=
  (hδ (D.frobenius n (Curve.standard F i))).exists.choose r j

/-- `Lc → A`, `C(n, s)_{j,i} ↦ c(n, s)_{j,i}`, the structure coefficients of `F`.
See more: Hazewinkel, Formal Groups and Applications, (27.5.34).
Catalogue: ht-con-the-homomorphism-f-l-c-a-and-its-specialization-c-l-c-z-r. -/
def structureCoeffHom (F : InfiniteDimFormalGroup A (Fin m)) [F.IsComm]
    (D : F.CartierDieudonneModule) (hδ : F.IsVBasis (Curve.standard F)) :
    UniversalCurveRing m →+* A :=
  MvPolynomial.eval₂Hom (Int.castRingHom A) fun v ↦ F.structureCoeff D hδ v.1 v.2.1 v.2.2.1 v.2.2.2

/-- `η_F : L̄c → A` induced by `structureCoeffHom`, which kills `𝔞` (a result: `f_nf_l = f_{nl}`).
See more: Hazewinkel, Formal Groups and Applications, (27.5.34).
Catalogue: ht-con-the-homomorphism-f-l-c-a-and-its-specialization-c-l-c-z-r. -/
def universalCartierHom (F : InfiniteDimFormalGroup A (Fin m)) [F.IsComm]
    (D : F.CartierDieudonneModule) (hδ : F.IsVBasis (Curve.standard F))
    (h : ∀ a ∈ UniversalCurveRing.ideal m, F.structureCoeffHom D hδ a = 0) :
    UniversalCartierRing m →+* A :=
  Ideal.Quotient.lift _ _ h

end InfiniteDimFormalGroup
