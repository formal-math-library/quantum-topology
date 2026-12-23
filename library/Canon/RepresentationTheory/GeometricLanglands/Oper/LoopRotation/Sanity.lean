import Canon.RepresentationTheory.GeometricLanglands.Oper.LoopRotation
import Mathlib.Algebra.MvPolynomial.PDeriv
import Mathlib.RingTheory.Derivation.Lie

noncomputable section

open AlgebraicGeometry MvPolynomial

universe u

namespace OperLoopRotationSanity

section LoopRotation

variable (R : Type u) [CommRing R]

/-- The loop rotation: `c ∈ 𝔾_m` sends the coordinate `t` to `ct`.
Catalogue: rt-con-action-aut-op-g-loop-rotation-gm-action. -/
theorem loopRotation_apply_t (c : Rˣ) :
    ((loopRotation R c : discAut R) : LaurentSeries R ≃ₐ[R] LaurentSeries R)
      (HahnSeries.single 1 1) = HahnSeries.single 1 (c : R) := by
  refine HahnSeries.ext (funext fun n => ?_)
  change ((c ^ n : Rˣ) : R) * (HahnSeries.single (1 : ℤ) (1 : R)).coeff n =
    (HahnSeries.single (1 : ℤ) (c : R)).coeff n
  rw [HahnSeries.coeff_single, HahnSeries.coeff_single]
  split_ifs with h
  · rw [h, zpow_one, mul_one]
  · rw [mul_zero]

/-- The loop rotation `𝔾_m → Aut(D)` is injective: only `c = 1` rotates trivially.
Catalogue: rt-con-action-aut-op-g-loop-rotation-gm-action. -/
theorem loopRotation_eq_one_iff (c : Rˣ) : loopRotation R c = 1 ↔ c = 1 := by
  refine ⟨fun h => Units.ext ?_, fun h => by rw [h, map_one]⟩
  have e := congrArg (fun σ : discAut R =>
    (((σ : LaurentSeries R ≃ₐ[R] LaurentSeries R) (HahnSeries.single 1 1)).coeff 1)) h
  simp only [loopRotation_apply_t, OneMemClass.coe_one, AlgEquiv.one_apply,
    HahnSeries.coeff_single, ↓reduceIte] at e
  rw [e, Units.val_one]

end LoopRotation

section Weyl

variable {ι A : Type*} [Ring A] (W : BetaGamma.WeylGenerators ι A)

open scoped Classical in
/-- `[a_α(z), a*_β(w)] = δ_{α,β} δ(z - w)`, `δ(z - w) = Σ_n z^n w^{-n-1}`: the commutator of the
coefficients of `z^m` and `w^{m'}` is `1` if `α = β` and `m + m' = -1`, and `0` otherwise.
Catalogue: rt-not-generating-functions-weyl-algebra-generators. -/
theorem field_conjField_commutator (α β : ι) (m m' : ℤ) :
    W.field α m * W.conjField β m' - W.conjField β m' * W.field α m =
      if α = β ∧ m + m' = -1 then 1 else 0 := by
  simp only [BetaGamma.WeylGenerators.field_apply, BetaGamma.WeylGenerators.conjField_apply]
  split_ifs with h
  · obtain ⟨rfl, hm⟩ := h
    have e : -m' = -(-m - 1) := by omega
    rw [e]
    exact W.a_aStar_self α (-m - 1)
  · refine W.a_aStar_of_ne α β (-m - 1) (-m') fun e => h ?_
    obtain ⟨h1, h2⟩ := Prod.mk.inj e
    exact ⟨h1, by omega⟩

/-- `Res_{z=0} a_α(z) = a_{α,0}`: the coefficient of `z^{-1}` in `a_α(z)` is `a_{α,0}`.
Catalogue: rt-not-generating-functions-weyl-algebra-generators. -/
theorem field_neg_one (α : ι) : W.field α (-1) = W.a α 0 := by
  rw [BetaGamma.WeylGenerators.field_apply]
  norm_num

/-- `[a_α(z), a_β(w)] = 0` and `[a*_α(z), a*_β(w)] = 0`: the coefficients of `z^m` and `w^{m'}`
commute.
Catalogue: rt-not-generating-functions-weyl-algebra-generators. -/
theorem field_comm_and_conjField_comm (α β : ι) (m m' : ℤ) :
    W.field α m * W.field β m' = W.field β m' * W.field α m ∧
      W.conjField α m * W.conjField β m' = W.conjField β m' * W.conjField α m := by
  simp only [BetaGamma.WeylGenerators.field_apply, BetaGamma.WeylGenerators.conjField_apply]
  exact ⟨W.a_comm _ _ _ _, W.aStar_comm _ _ _ _⟩

/-- Degenerate case: with no roots (`ι` empty) the relations are vacuous, so every ring carries
Weyl generators.
Catalogue: rt-not-generating-functions-weyl-algebra-generators. -/
theorem nonempty_weylGenerators_empty (A : Type*) [Ring A] :
    Nonempty (BetaGamma.WeylGenerators Empty A) :=
  ⟨⟨fun e => e.elim, fun e => e.elim, fun e => e.elim, fun e => e.elim, fun e => e.elim,
    fun e => e.elim⟩⟩

/-- Degenerate case: a nonzero commutative ring such as `ℚ` carries no Weyl generators for one
root, since there `[a_{α,0}, a*_{α,0}] = 0 ≠ 1`.
Catalogue: rt-not-generating-functions-weyl-algebra-generators. -/
theorem isEmpty_weylGenerators_unit_rat : IsEmpty (BetaGamma.WeylGenerators Unit ℚ) := by
  refine ⟨fun W => ?_⟩
  have h := W.a_aStar_self () 0
  rw [mul_comm, sub_self] at h
  exact zero_ne_one h

variable (R : Type*) [CommRing R] (ι)

/-- At the library's `A_𝔤 = BetaGamma.WeylAlgebra R ι`, the coefficient of `z^m` in `a_α(z)` is
the generator `a_{α,-m-1}` of `A_𝔤`.
Catalogue: rt-not-generating-functions-weyl-algebra-generators. -/
theorem weylAlgebraGenerators_field (α : ι) (m : ℤ) :
    (BetaGamma.weylAlgebraGenerators R ι).field α m = BetaGamma.a R ι α (-m - 1) :=
  rfl

/-- Partial derivatives on `R[x_i]` commute. -/
theorem pderiv_pderiv_comm {σ : Type*} (i j : σ) (f : MvPolynomial σ R) :
    pderiv i (pderiv j f) = pderiv j (pderiv i f) := by
  have h : ⁅pderiv i, pderiv j⁆ = (0 : Derivation R (MvPolynomial σ R) (MvPolynomial σ R)) :=
    MvPolynomial.derivation_ext fun l => by
      classical
      have hc : ∀ a b c : σ, pderiv a (Pi.single (M := fun _ => MvPolynomial σ R) b 1 c) = 0 :=
        fun a b c => by
          rw [Pi.single_apply]
          split_ifs
          · exact pderiv_one
          · exact map_zero _
      rw [Derivation.commutator_apply, pderiv_X, pderiv_X, hc, hc, sub_zero, Derivation.zero_apply]
  have e := congrArg (fun D : Derivation R (MvPolynomial σ R) (MvPolynomial σ R) => D f) h
  simp only [Derivation.commutator_apply, Derivation.zero_apply] at e
  exact sub_eq_zero.1 e

/-- The realisation of the Weyl generators by `a_{α,n} = ∂/∂x_{α,n}` and
`a*_{α,n} = x_{α,-n}` (multiplication) on `R[x_{α,n}]`. -/
def polynomialWeylGenerators :
    BetaGamma.WeylGenerators ι (Module.End R (MvPolynomial (ι × ℤ) R)) where
  a α n := (pderiv (α, n) : Derivation R (MvPolynomial (ι × ℤ) R) _)
  aStar α n := LinearMap.mulLeft R (X (α, -n))
  a_comm α β n m := LinearMap.ext fun f => pderiv_pderiv_comm R (α, n) (β, m) f
  aStar_comm α β n m := LinearMap.ext fun f => by
    simp only [Module.End.mul_apply, LinearMap.mulLeft_apply]
    ring
  a_aStar_self α n := LinearMap.ext fun f => by
    simp only [LinearMap.sub_apply, Module.End.mul_apply, LinearMap.mulLeft_apply,
      Derivation.coeFn_coe, neg_neg, pderiv_mul, pderiv_X_self, one_mul, add_sub_cancel_right,
      Module.End.one_apply]
  a_aStar_of_ne α β n m h := LinearMap.ext fun f => by
    simp only [LinearMap.sub_apply, Module.End.mul_apply, LinearMap.mulLeft_apply,
      Derivation.coeFn_coe, pderiv_mul, pderiv_X_of_ne (Ne.symm h), zero_mul, zero_add, sub_self,
      LinearMap.zero_apply]

variable {ι}

/-- In the polynomial realisation, the coefficient of `z^m` in `a*_α(z)` is multiplication by
`x_{α,m}` and that of `a_α(z)` is `∂/∂x_{α,-m-1}`.
Catalogue: rt-not-generating-functions-weyl-algebra-generators. -/
theorem polynomialWeylGenerators_fields (α : ι) (m : ℤ) :
    (polynomialWeylGenerators ι R).conjField α m 1 = X (α, m) ∧
      (polynomialWeylGenerators ι R).field α m (X (α, -m - 1)) = 1 := by
  constructor
  · change X (α, -(-m)) * 1 = X (α, m)
    rw [neg_neg, mul_one]
  · change pderiv (α, -m - 1) (X (α, -m - 1) : MvPolynomial (ι × ℤ) R) = 1
    exact pderiv_X_self _

end Weyl

/-- The Weyl generators for `𝔤 = 𝔰𝔩₂` (`Δ₊ = {α}`, `ι = Fin 1`) in `End_ℚ ℚ[x_n : n ∈ ℤ]`:
`a_n = ∂/∂x_n` and `a*_n = x_{-n}` (the Fock realisation of `A_{𝔰𝔩₂}` on functions on `𝔫[[t]]`).
See more: frenkel-langlands-loop-groups, §5.3.3, p. 139, formulas (5.3-4), (5.3-5).
Catalogue: rt-not-generating-functions-weyl-algebra-generators. -/
def sl2PolynomialWeylGenerators :
    BetaGamma.WeylGenerators (Fin 1) (Module.End ℚ (MvPolynomial (Fin 1 × ℤ) ℚ)) :=
  polynomialWeylGenerators (Fin 1) ℚ

end OperLoopRotationSanity
