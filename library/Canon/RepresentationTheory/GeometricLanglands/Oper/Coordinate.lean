import Canon.RepresentationTheory.GeometricLanglands.Oper.Basic
import Canon.RepresentationTheory.GeometricLanglands.Oper.Local
import Canon.RepresentationTheory.GeometricLanglands.Oper.DScheme
import Mathlib.Algebra.Lie.Basic
import Mathlib.AlgebraicGeometry.Scheme

noncomputable section

universe u
open scoped PowerSeries LaurentSeries Polynomial

namespace AlgebraicGeometry
/-- A differential operator `Σ_{i ≤ n} vᵢ(t) ∂ₜⁱ` of order `≤ n` in a fixed coordinate `t`, with
coefficients in `R`; for `n = 2`, `R = k⟦t⟧` Frenkel's `v₂ ∂ₜ² + v₁ ∂ₜ + v₀ : Ω^{-1/2} → Ω^{3/2}`.
See more: frenkel-langlands-loop-groups, §3.5.7, p. 97, prose.
Catalogue: rt-def-principal-symbol. -/
structure CoordDiffOperator (R : Type*) [CommRing R] (n : ℕ) where
  /-- The coefficient `vᵢ` of `∂ₜⁱ`. -/
  coeff : ℕ → R
  coeff_eq_zero (i : ℕ) : n < i → coeff i = 0

namespace CoordDiffOperator
variable {k R : Type*} [CommRing k] [CommRing R] [Algebra k R] {n : ℕ}

/-- The action `f ↦ Σ vᵢ ∂ⁱ f` of the operator for the derivation `∂ = ∂ₜ`.
See more: frenkel-langlands-loop-groups, §3.5.7, p. 97, prose.
Catalogue: rt-def-principal-symbol. -/
def toLinearMap (P : CoordDiffOperator R n) (d : Derivation k R R) : Module.End k R :=
  ∑ i ∈ Finset.range (n + 1), LinearMap.mulLeft k (P.coeff i) * d.toLinearMap ^ i

/-- The principal symbol `v_n` of `Σ_{i ≤ n} vᵢ ∂ₜⁱ`, the coefficient of the top-order term.
See more: frenkel-langlands-loop-groups, §3.5.7, p. 97, prose.
Catalogue: rt-def-principal-symbol. -/
def principalSymbol (P : CoordDiffOperator R n) : R := P.coeff n

/-- The subprincipal symbol `v_{n-1}` of `Σ_{i ≤ n} vᵢ ∂ₜⁱ` (once `v_n = 1`); `0` for `n = 0`.
See more: frenkel-langlands-loop-groups, §3.5.7, p. 97, prose.
Catalogue: rt-def-subprincipal-symbol. -/
def subprincipalSymbol : {n : ℕ} → CoordDiffOperator R n → R
  | 0, _ => 0
  | n + 1, P => P.coeff n

end CoordDiffOperator

/-- An `sl_n`-oper in the coordinate `t`: an operator `∂ₜⁿ + Σ_{i ≤ n-2} vᵢ ∂ₜⁱ`
(`Ω^{-(n-1)/2} → Ω^{(n+1)/2}`), principal symbol `1` and subprincipal symbol `0`.
See more: frenkel-lectures-langlands-cft, §8.3, p. 90, prose, formula (8.6).
Catalogue: rt-def-oper-10. -/
def CoordSlOper (R : Type*) [CommRing R] (n : ℕ) : Type _ :=
  {P : CoordDiffOperator R n // P.principalSymbol = 1 ∧ P.subprincipalSymbol = 0}

/-- `ω^{⊗m}(m)`: `m`-differentials `f(t) dtᵐ` on `D°` with a pole of order `≤ m`, `f ∈ t^{-m}k⟦t⟧`.
See more: frenkel-langlands-loop-groups, p. 254, unnumbered, introduced before Corollary 9.1.2.
Catalogue: rt-not-projective-connections-differentials-bounded-pole-order-orig. -/
def boundedPoleDifferentials (k : Type*) [CommRing k] (m : ℕ) : Submodule k k⸨X⸩ where
  carrier := {f | ∀ i : ℤ, i < -(m : ℤ) → f.coeff i = 0}
  add_mem' {f g} hf hg i hi := by rw [HahnSeries.coeff_add, hf i hi, hg i hi, add_zero]
  zero_mem' _ _ := HahnSeries.coeff_zero
  smul_mem' a f hf i hi := by rw [HahnSeries.coeff_smul, hf i hi, smul_zero]

@[simp] theorem mem_boundedPoleDifferentials {k : Type*} [CommRing k] {m : ℕ} {f : k⸨X⸩} :
    f ∈ boundedPoleDifferentials k m ↔ ∀ i : ℤ, i < -(m : ℤ) → f.coeff i = 0 := Iff.rfl

/-- `Proj_m`: projective connections `∂ₜ² - v(t)` on `D°` with a pole of order `≤ m` at the origin
(`v ∈ t^{-m} k⟦t⟧`); Frenkel's `Proj_2` is `m = 2`.
See more: frenkel-langlands-loop-groups, p. 254, unnumbered, introduced before Corollary 9.1.2.
Catalogue: rt-not-projective-connections-differentials-bounded-pole-order-orig. -/
def ProjConnPoleLE (k : Type*) [CommRing k] (m : ℕ) : Type _ :=
  {P : CoordSlOper k⸨X⸩ 2 // P.1.coeff 0 ∈ boundedPoleDifferentials k m}

/-- The standard disc `D = Spf k⟦t⟧` with coordinate `t` and `∂ = d/dt`, as a chart.
See more: frenkel-langlands-loop-groups, §4.2.2, unnumbered, p. 110.
Catalogue: rt-con-space-op-g-g-opers-standard-disc-gauge-equivalence-quotient. -/
def discCoordinate (k : Type u) [CommRing k] : CurveCoordinate k k⟦X⟧ where
  coord := PowerSeries.X
  deriv := PowerSeries.derivative k
  deriv_coord := PowerSeries.derivative_X
  eq_smul_deriv ξ := by
    obtain ⟨E, hE⟩ : ∃ E : Derivation k k⟦X⟧ k⟦X⟧,
      E = ξ - ξ PowerSeries.X • PowerSeries.derivative k := ⟨_, rfl⟩
    have hX : E PowerSeries.X = 0 := by simp [hE]
    have hP (p : k[X]) : E (p : k⟦X⟧) = 0 := by
      induction p using Polynomial.induction_on' with
      | add p q hp hq => rw [Polynomial.coe_add, map_add, hp, hq, add_zero]
      | monomial j a =>
        rw [Polynomial.coe_monomial, ← mul_one a, ← smul_eq_mul, LinearMap.map_smul, ←
          PowerSeries.X_pow_eq, E.map_smul, Derivation.leibniz_pow, hX, smul_zero, smul_zero,
          smul_zero]
    rw [← sub_eq_zero, ← hE]
    ext f j
    obtain ⟨g, hg⟩ := (PowerSeries.X_pow_dvd_iff (n := j + 1)
      (φ := f - (PowerSeries.trunc (j + 1) f : k⟦X⟧))).mpr fun i hi => by
        rw [map_sub, Polynomial.coeff_coe, PowerSeries.coeff_trunc, if_pos hi, sub_self]
    have h1 : E f = PowerSeries.X ^ (j + 1) * E g := by
      rw [← sub_zero (E f), ← hP (PowerSeries.trunc (j + 1) f), ← map_sub, hg, Derivation.leibniz,
        Derivation.leibniz_pow, hX, smul_zero, smul_zero, smul_zero, add_zero, smul_eq_mul]
    simp [h1, PowerSeries.coeff_X_pow_mul']

variable {k A : Type u} [CommRing k] [CommRing A] [Algebra k A]

/-- `B_ad`-gauge equivalence `Nonempty (AdGauge c F F')` of `PGL₂`-opers on a chart: the relation
`∂ₜ + A' = ∂ₜ + g A g⁻¹ - (∂ₜ g) g⁻¹` (up to the scalar of `PGL₂`), the conjugate
`g (∂ₜ + A) g⁻¹`. The page prints another last term, `g⁻¹∂ₜg`: see `PGLTwoOpers`.
See more: frenkel-langlands-loop-groups, §4.2.2, unnumbered, p. 110.
Catalogue: rt-con-space-op-g-g-opers-standard-disc-gauge-equivalence-quotient. -/
def SlTwoOperForm.adGaugeSetoid (c : CurveCoordinate k A) : Setoid (SlTwoOperForm A) where
  r F F' := Nonempty (SlTwoOperForm.AdGauge c F F')
  iseqv := ⟨fun F => ⟨.id c F⟩, fun ⟨g⟩ => ⟨g.symm⟩, fun ⟨g⟩ ⟨g'⟩ => ⟨g.comp g'⟩⟩

/-- `Op_G(D)`, `G = PGL₂`: operators `∂ₜ + φ(t) f + v(t)`, `φ` a unit, `v ∈ 𝔟`, modulo the gauge
action `g · (∂ₜ + A) = ∂ₜ + g A g⁻¹ - (∂ₜ g) g⁻¹` of `B_ad`; on the disc, `c = discCoordinate k`.
Note that this differs from the printed source: on p. 110 the last term is printed as `g⁻¹∂ₜg`.
The last term `(∂ₜ g) g⁻¹` used here is the one in the same book's definition of gauge
transformations (§1.2.4, p. 15). It is the conjugate `g (∂ₜ + A) g⁻¹`
(as `∂ₜ(g⁻¹) = -g⁻¹ (∂ₜ g) g⁻¹`), hence an action of the group: `gh` acts as `h` followed by `g`.
The formula of p. 110 is not an action of the non-commutative group `B`: with
`h = (1, t; 0, 1)`, the constant `g = diag(a, 1)` and `e = (0, 1; 0, 0)` it sends `∂ₜ` to
`∂ₜ - a·e` in two steps (`h`, then `g`), to `∂ₜ - e` for `gh` and to `∂ₜ - a⁻¹·e` for `hg`.
The two formulas agree when `g` takes values in a commutative subgroup.
See more: frenkel-langlands-loop-groups, §4.2.2, unnumbered, p. 110.
Catalogue: rt-con-space-op-g-g-opers-standard-disc-gauge-equivalence-quotient. -/
def PGLTwoOpers (c : CurveCoordinate k A) : Type u := Quotient (SlTwoOperForm.adGaugeSetoid c)

/-- `Op^reg_𝔤 := Op_𝔤(D)`, `𝔤 = 𝔰𝔩₂`: the regular opers, defined as the `PGL₂`-opers
`PGLTwoOpers` on the disc `D`, i.e. for the coordinate `discCoordinate k`.
See more: frenkel-gaitsgory-local-geometric-langlands, section 2.4, unnumbered.
Catalogue: rt-not-notation-op-reg-g-honest-opers-disc. -/
abbrev RegOpers (k : Type u) [CommRing k] : Type u := PGLTwoOpers (discCoordinate k)

/-- The λ-oper condition at the origin, `G = PGL₂`, `m = ⟨α, λ⟩`: for `∇ = ∂ₜ + M` on `D` in a
trivialisation of `F_B`, the `𝔤/𝔟`-component `M₁₀ dt` of `∇/F_B` vanishes to order exactly `m`.
See more: frenkel-langlands-loop-groups, §9.2.5, unnumbered, pp. 264-265.
Catalogue: rt-def-oper-condition-origin. -/
def IsLambdaOper {k : Type*} [CommRing k] (m : ℕ) (M : Matrix (Fin 2) (Fin 2) k⟦X⟧) : Prop :=
  ∃ v : k⟦X⟧, IsUnit v ∧ M 1 0 = PowerSeries.X ^ m * v

/-- A `PGL₂`-oper `∂ₜ + M` on `D°` has no monodromy: some `g ∈ PGL₂(k⸨t⸩)` (a representative in
`GL₂`) gauges it to a connection `∂ₜ + N` regular on `D`, `N g = g M - ∂ₜ g - s g`.
See more: gaitsgory-outline-gl2, §10.5.1.
Catalogue: rt-def-oper-13. -/
def SlTwoOperForm.IsMonodromyFree {k : Type*} [CommRing k] (F : SlTwoOperForm k⸨X⸩) : Prop :=
  ∃ (g : Matrix (Fin 2) (Fin 2) k⸨X⸩) (s : k⸨X⸩) (N : Matrix (Fin 2) (Fin 2) k⟦X⟧),
    IsUnit g.det ∧ N.map (HahnSeries.ofPowerSeries ℤ k) * g =
      g * F.form - g.map (LaurentSeries.derivative k) - s • g

/-- `B_ad(k⸨t⸩)`-gauge equivalence of `PGL₂`-opers `∂ₜ + M`, `∂ₜ + M'` on `D°`: some
`g ∈ B(GL₂)(k⸨t⸩)` (`g₁₀ = 0`, `det g` a unit; `g` and `u g`, `u` a unit, are the same element
of `B_ad`) and a scalar `s` with `M' g = g M - ∂ₜ g - s g`, `∂ₜ = LaurentSeries.derivative k`.
See more: gaitsgory-outline-gl2, §10.5.1.
Catalogue: rt-def-oper-13. -/
def SlTwoOperForm.laurentGaugeSetoid (k : Type u) [CommRing k] : Setoid (SlTwoOperForm k⸨X⸩) where
  r F F' := ∃ (g : Matrix (Fin 2) (Fin 2) k⸨X⸩) (s : k⸨X⸩), g 1 0 = 0 ∧ IsUnit g.det ∧
    F'.form * g = g * F.form - g.map (LaurentSeries.derivative k) - s • g
  iseqv := by
    have hc (x : k⸨X⸩) (n : ℤ) : (LaurentSeries.derivative k x).coeff n =
        ((n + 1 : ℤ) : k) * x.coeff (n + 1) := by
      rw [LaurentSeries.derivative_apply, LaurentSeries.hasseDeriv_coeff, Nat.cast_one,
        Ring.choose_one_right, zsmul_eq_mul]
    have hs (b n : ℤ) (r : k) (x : k⸨X⸩) :
        (HahnSeries.single b r * x).coeff n = r * x.coeff (n - b) := by
      rw [show n = (n - b) + b by ring, HahnSeries.coeff_single_mul_add, add_sub_cancel_right]
    have hP (p : k⟦X⟧) : LaurentSeries.derivative k (HahnSeries.ofPowerSeries ℤ k p) =
        HahnSeries.ofPowerSeries ℤ k (PowerSeries.derivative k p) := by
      ext n
      rw [hc]
      rcases lt_or_ge n 0 with hn | hn
      · rw [PowerSeries.coeff_coe, PowerSeries.coeff_coe, if_pos hn]
        split_ifs with h
        · rw [mul_zero]
        · rw [show n = -1 by omega]; simp
      · obtain ⟨m, rfl⟩ := Int.eq_ofNat_of_zero_le hn
        rw [show (m : ℤ) + 1 = ((m + 1 : ℕ) : ℤ) by push_cast; ring,
          LaurentSeries.coeff_coe_powerSeries, LaurentSeries.coeff_coe_powerSeries,
          PowerSeries.coeff_derivative]
        push_cast
        ring
    have hM (a : ℤ) (x : k⸨X⸩) : LaurentSeries.derivative k (HahnSeries.single a 1 * x) =
        HahnSeries.single (a - 1) (a : k) * x +
          HahnSeries.single a 1 * LaurentSeries.derivative k x := by
      ext n
      rw [HahnSeries.coeff_add, hc, hs, hs, hs, hc, show n + 1 - a = n - (a - 1) by ring,
        show n - a + 1 = n - (a - 1) by ring]
      push_cast
      ring
    have hS (a : ℤ) : HahnSeries.single (a - 1) (a : k) =
        HahnSeries.C (a : k) * HahnSeries.single (-1) 1 * HahnSeries.single a 1 := by
      rw [HahnSeries.C_apply, HahnSeries.single_mul_single, HahnSeries.single_mul_single, mul_one,
        mul_one]
      congr 2
      ring
    have hab (a b : ℤ) : HahnSeries.single (a + b) (1 : k) =
        HahnSeries.single a 1 * HahnSeries.single b 1 := by
      rw [HahnSeries.single_mul_single, one_mul]
    have hlb (f h : k⸨X⸩) : LaurentSeries.derivative k (f * h) =
        LaurentSeries.derivative k f * h + f * LaurentSeries.derivative k h := by
      rw [← LaurentSeries.single_order_mul_powerSeriesPart f,
        ← LaurentSeries.single_order_mul_powerSeriesPart h]
      have e : HahnSeries.single f.order (1 : k) * HahnSeries.ofPowerSeries ℤ k f.powerSeriesPart *
          (HahnSeries.single h.order 1 * HahnSeries.ofPowerSeries ℤ k h.powerSeriesPart) =
          HahnSeries.single (f.order + h.order) 1 *
            HahnSeries.ofPowerSeries ℤ k (f.powerSeriesPart * h.powerSeriesPart) := by
        rw [map_mul, hab]
        ring
      rw [e, hM, hM, hM, hP, hP, hP, Derivation.leibniz, hS, hS, hS, hab]
      simp only [smul_eq_mul, map_add, map_mul, Int.cast_add]
      ring
    set D := LaurentSeries.derivative k (V := k)
    have h1 : (1 : Matrix (Fin 2) (Fin 2) k⸨X⸩).map D = 0 := by
      ext i j : 1
      rw [Matrix.map_apply, Matrix.one_apply, Matrix.zero_apply]
      split_ifs
      · ext n
        rw [hc, ← HahnSeries.single_zero_one, HahnSeries.coeff_single, HahnSeries.coeff_zero]
        split_ifs with h
        · rw [h, Int.cast_zero, zero_mul]
        · rw [mul_zero]
      · exact map_zero D
    have hL (g g' : Matrix (Fin 2) (Fin 2) k⸨X⸩) :
        (g' * g).map D = g'.map D * g + g' * g.map D := by
      ext i j : 1
      simp only [Matrix.map_apply, Matrix.mul_apply, Fin.sum_univ_two, Matrix.add_apply,
        map_add, hlb]
      ring
    refine ⟨fun F => ⟨1, 0, Matrix.one_apply_ne (by decide),
      by rw [Matrix.det_one]; exact isUnit_one,
      by rw [h1, Matrix.mul_one, Matrix.one_mul, sub_zero, zero_smul, sub_zero]⟩, ?_, ?_⟩
    · rintro F F' ⟨g, s, h10, hu, hconj⟩
      refine ⟨g⁻¹, -s, ?_, Matrix.isUnit_nonsing_inv_det g hu, ?_⟩
      · rw [Matrix.inv_def, Matrix.smul_apply, Matrix.adjugate_fin_two, Matrix.of_apply,
          Matrix.cons_val_one, Matrix.cons_val_zero, Matrix.cons_val_zero, h10, neg_zero,
          smul_zero]
      have hl : g⁻¹ * g = 1 := Matrix.nonsing_inv_mul g hu
      have hr : g * g⁻¹ = 1 := Matrix.mul_nonsing_inv g hu
      have hL' := hL g⁻¹ g
      rw [hr, h1] at hL'
      have hDi : g⁻¹.map D = -(g⁻¹ * g.map D * g⁻¹) := by
        have h2 := congrArg (g⁻¹ * ·) hL'
        simp only [Matrix.mul_zero, Matrix.mul_add, ← Matrix.mul_assoc, hl, Matrix.one_mul] at h2
        rw [eq_neg_iff_add_eq_zero, add_comm, ← h2]
      have hgM : g * F.form = F'.form * g + g.map D + s • g := by
        rw [hconj]; abel
      calc F.form * g⁻¹ = g⁻¹ * (g * F.form) * g⁻¹ := by
            rw [← Matrix.mul_assoc g⁻¹ g F.form, hl, Matrix.one_mul]
        _ = _ := by
            rw [hgM, hDi]
            simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul,
              Matrix.mul_assoc, hr, Matrix.mul_one, neg_smul, sub_neg_eq_add]
    · rintro F F' F'' ⟨g, s, h10, hu, hconj⟩ ⟨g', s', h10', hu', hconj'⟩
      refine ⟨g' * g, s + s', ?_, ?_, ?_⟩
      · rw [Matrix.mul_apply, Fin.sum_univ_two, h10', h10, zero_mul, mul_zero, add_zero]
      · rw [Matrix.det_mul]; exact hu'.mul hu
      · rw [hL, ← Matrix.mul_assoc, hconj', Matrix.sub_mul, Matrix.sub_mul,
          Matrix.mul_assoc g' _ g, hconj]
        simp only [Matrix.mul_sub, Matrix.mul_smul, Matrix.smul_mul, add_smul, Matrix.mul_assoc]
        abel

/-- `Op(Ǧ)^loc_{X^I}` for `I = {1}`, `Ǧ = PGL₂`, in the coordinate: opers on `D°` with a
singularity at the origin but without monodromy, modulo `B_ad(k⸨t⸩)`-gauge equivalence.
See more: gaitsgory-outline-gl2, §10.5.1.
Catalogue: rt-def-oper-13. -/
def MonodromyFreeOpers (k : Type u) [CommRing k] : Type u :=
  Quotient ((SlTwoOperForm.laurentGaugeSetoid k).comap
    (Subtype.val : {F : SlTwoOperForm k⸨X⸩ // F.IsMonodromyFree} → SlTwoOperForm k⸨X⸩))

end AlgebraicGeometry

namespace LieAlgebra
variable {k L ι : Type*} [Field k] [LieRing L] [LieAlgebra k L] [Fintype ι]

/-- The infinitesimal coadjoint action of `x ∈ 𝔤` on `Fun 𝔤 = k[ξᵢ]` (coordinates `ξᵢ` of the basis
`b`): the derivation `ξⱼ ↦ ξⱼ ∘ ad x = Σᵢ ξⱼ⁅x, bᵢ⁆ ξᵢ`.
See more: frenkel-langlands-loop-groups, p. 243, prose, §8.2.6.
Catalogue: rt-def-scheme-c-g-g-invariant-functionals-g. -/
def adDerivationPoly (b : Module.Basis ι k L) (x : L) :
    Derivation k (MvPolynomial ι k) (MvPolynomial ι k) :=
  MvPolynomial.mkDerivation k fun j =>
    ∑ i, MvPolynomial.C (b.coord j ⁅x, b i⁆) * MvPolynomial.X i

/-- `(Fun 𝔤)^G`, the `G`-invariant polynomial functions on `𝔤` (`G` connected, characteristic
`0`): those killed by the infinitesimal action of every `x ∈ 𝔤`.
See more: frenkel-langlands-loop-groups, p. 243, prose, §8.2.6.
Catalogue: rt-def-scheme-c-g-g-invariant-functionals-g. -/
def invariantPolynomials [CharZero k] (b : Module.Basis ι k L) :
    Subalgebra k (MvPolynomial ι k) where
  carrier := {f | ∀ x, adDerivationPoly b x f = 0}
  mul_mem' {f g} hf hg x := by rw [Derivation.leibniz, hf x, hg x, smul_zero, smul_zero, add_zero]
  add_mem' {f g} hf hg x := by rw [map_add, hf x, hg x, add_zero]
  algebraMap_mem' r x := Derivation.map_algebraMap _ r

@[simp] theorem mem_invariantPolynomials [CharZero k] {b : Module.Basis ι k L}
    {f : MvPolynomial ι k} : f ∈ invariantPolynomials b ↔ ∀ x, adDerivationPoly b x f = 0 :=
  Iff.rfl

/-- `C_𝔤^∨ = 𝔤/G = Spec (Fun 𝔤)^G`, the affine adjoint quotient of `𝔤`.
See more: frenkel-langlands-loop-groups, p. 243, prose, §8.2.6.
Catalogue: rt-def-scheme-c-g-g-invariant-functionals-g. -/
def adjointQuotientSpec [CharZero k] (b : Module.Basis ι k L) : AlgebraicGeometry.Scheme :=
  AlgebraicGeometry.Spec (CommRingCat.of (invariantPolynomials b))

end LieAlgebra
