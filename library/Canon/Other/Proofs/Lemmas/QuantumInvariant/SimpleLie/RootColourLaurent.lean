import Canon.Other.Proofs.Lemmas.QuantumInvariant.ColouredLaurent
import Canon.Other.Proofs.Lemmas.QuantumInvariant.SimpleLie.RootColourParity
import Mathlib.RingTheory.LaurentSeries
import Mathlib.RingTheory.RootsOfUnity.Complex

/-!
# Coloured numbers of root colours are Laurent polynomials in `q`

The coloured number of a closed braid in Weyl modules is a Laurent polynomial in a root `s` of
the parameter with integer coefficients. Multiplying `s` by a primitive root of unity of order
twice the denominator of the weight lattice changes the sign of `ζ`, which root colours do not
notice; so for root colours only the powers of `q = ζ ^ 2` occur.

## Main statements

* `Canon.LusztigSpecialisation.exists_laurentPolynomial_sq_of_root`
-/

noncomputable section

open TensorProduct

namespace Canon

/-- The value of a Laurent polynomial as a sum over its monomials. -/
lemma eval₂_eq_finsuppSum {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S) (u : Sˣ)
    (P : LaurentPolynomial R) :
    LaurentPolynomial.eval₂ f u P =
      Finsupp.sum (AddMonoidAlgebra.coeff P) fun m c => f c * ((u ^ m : Sˣ) : S) := by
  induction P using LaurentPolynomial.induction_on' with
  | add a b ha hb =>
    rw [map_add, ha, hb, AddMonoidAlgebra.coeff_add, Finsupp.sum_add_index'] <;>
      simp [add_mul]
  | C_mul_T m c =>
    rw [LaurentPolynomial.eval₂_C_mul_T, ← LaurentPolynomial.single_eq_C_mul_T,
      AddMonoidAlgebra.coeff_single, Finsupp.sum_single_index (by simp)]

/-- The Laurent series of a monomial. -/
lemma coe_C_mul_X_zpow (u : ℂ) (j : ℤ) :
    ((RatFunc.C u * RatFunc.X ^ j : RatFunc ℂ) : LaurentSeries ℂ) = HahnSeries.single j u := by
  rw [map_mul, map_zpow₀, RatFunc.coe_X, ← RatFunc.single_zpow, ← RatFunc.algebraMap_C,
    ← IsScalarTower.algebraMap_apply]
  simp [Polynomial.algebraMap_hahnSeries_apply, HahnSeries.single_mul_single]

/-- The coefficients of the Laurent series of a sum of monomials. -/
lemma coeff_coe_finsuppSum {A : Type*} [Zero A] {c : ℤ →₀ A} (φ : ℤ → A → ℂ)
    (hφ : ∀ j, φ j 0 = 0) (m : ℤ) :
    ((c.sum fun j x => RatFunc.C (φ j x) * RatFunc.X ^ j : RatFunc ℂ) : LaurentSeries ℂ).coeff m =
      φ m (c m) := by
  simp only [Finsupp.sum, map_sum, coe_C_mul_X_zpow, HahnSeries.coeff_sum,
    HahnSeries.coeff_single]
  refine (Finset.sum_eq_single m (fun b _ hb => if_neg (Ne.symm hb)) fun h => ?_).trans
    (if_pos rfl)
  rw [Finsupp.notMem_support_iff.1 h, hφ]
  exact ite_self 0

/-- A power series variable multiplied by `ω` fixes an integral Laurent polynomial only if the
exponents of its monomials kill `ω`. -/
lemma zpow_eq_one_of_eval₂_mul_X {ω : ℂˣ} {P : LaurentPolynomial ℤ}
    (h : LaurentPolynomial.eval₂ (Int.castRingHom (RatFunc ℂ))
        (Units.mk0 RatFunc.X RatFunc.X_ne_zero * Units.map RatFunc.C.toMonoidHom ω) P =
      LaurentPolynomial.eval₂ (Int.castRingHom (RatFunc ℂ))
        (Units.mk0 RatFunc.X RatFunc.X_ne_zero) P)
    {m : ℤ} (hm : AddMonoidAlgebra.coeff P m ≠ 0) : ω ^ m = 1 := by
  classical
  rw [eval₂_eq_finsuppSum, eval₂_eq_finsuppSum] at h
  have e := congrArg (fun z : RatFunc ℂ => ((z : LaurentSeries ℂ)).coeff m) h
  have h1 : ∀ (j c : ℤ), Int.castRingHom (RatFunc ℂ) c *
      (((Units.mk0 RatFunc.X RatFunc.X_ne_zero * Units.map RatFunc.C.toMonoidHom ω) ^ j :
        (RatFunc ℂ)ˣ) : RatFunc ℂ) = RatFunc.C ((c : ℂ) * (ω : ℂ) ^ j) * RatFunc.X ^ j := by
    intro j c
    simp [mul_zpow, map_zpow₀]
    ring
  have h2 : ∀ (j c : ℤ), Int.castRingHom (RatFunc ℂ) c *
      (((Units.mk0 RatFunc.X RatFunc.X_ne_zero) ^ j : (RatFunc ℂ)ˣ) : RatFunc ℂ) =
        RatFunc.C (c : ℂ) * RatFunc.X ^ j := by
    intro j c
    simp
  rw [funext₂ h1, funext₂ h2,
    coeff_coe_finsuppSum (fun (j c : ℤ) => (c : ℂ) * (ω : ℂ) ^ j) (fun _ => by simp),
    coeff_coe_finsuppSum (fun (_ c : ℤ) => (c : ℂ)) (fun _ => by simp)] at e
  exact Units.ext (by simpa [hm] using e)

namespace LusztigSpecialisation

variable {I : Type} [Fintype I] {D : CartanDatum I} {J : Type} [Fintype J] {n : ℕ}

/-- The coloured number of root colours is one Laurent polynomial in `q = ζ ^ 2`. -/
theorem exists_laurentPolynomial_sq_of_root (hD : D.IsFiniteType) {g : J → I → ℕ}
    (hg : ∀ j, (fun i => (g j i : ℤ)) ∈ LinearMap.range D.weightLattice.rootHom)
    (β : BraidGroup n) (colour : Fin n → J) :
    ∃ P : LaurentPolynomial ℤ, ∀ {k : Type} [Field k] [CharZero k] (ζ s : kˣ),
      Function.Injective (evalLaurent s) → ∀ x,
        IsColouredInvariant D ζ s (fun j => WeylModule D ζ (g j)) β colour x →
          x = LaurentPolynomial.eval₂ (Int.castRingHom k) (ζ ^ 2) P := by
  classical
  by_cases hcol : ∀ p, colour (BraidGroup.toPerm β p) = colour p
  swap
  · exact ⟨0, fun {k} _ _ ζ s _ x hx => absurd hx.2.2.2.1 hcol⟩
  obtain ⟨P, hP'⟩ := exists_laurent_isColouredInvariant hD g β colour hcol
  have hP : ∀ {k : Type} [Field k] [CharZero k] (ζ s : kˣ) (x : k),
      IsColouredInvariant D ζ s (fun j => WeylModule D ζ (g j)) β colour x →
        x = LaurentPolynomial.eval₂ (Int.castRingHom k) s P := fun ζ s x hx => by
    obtain ⟨-, -, -, -, _, _, _, ⟨hs, -⟩, -⟩ := hx.exists_eq_trace
    exact hx.unique hD (hP' ζ s hs)
  set L := D.weightDenominator with hL
  have hLpos : 0 < L := D.weightDenominator_pos
  -- a root of unity of order twice the denominator, and the substitution
  obtain ⟨ω₀, hω₀⟩ : ∃ ω : ℂ, IsPrimitiveRoot ω (2 * L) :=
    ⟨_, Complex.isPrimitiveRoot_exp _ (by positivity)⟩
  let ω : ℂˣ := Units.mk0 ω₀ (hω₀.ne_zero (by positivity))
  have hω : (ω : ℂ) ^ L = -1 :=
    (hω₀.pow (by positivity) (mul_comm 2 L)).eq_neg_one_of_two_right
  let X₀ : (RatFunc ℂ)ˣ := Units.mk0 RatFunc.X RatFunc.X_ne_zero
  have hX : Function.Injective (evalLaurent X₀) := fun a b hab => by
    refine AddMonoidAlgebra.coeff_injective (Finsupp.ext fun m => ?_)
    have hcoe : ∀ c : LaurentPolynomial ℚ, evalLaurent X₀ c =
        (AddMonoidAlgebra.coeff c).sum fun j r => RatFunc.C (r : ℂ) * RatFunc.X ^ j := fun c => by
      rw [evalLaurent, eval₂_eq_finsuppSum]
      exact Finsupp.sum_congr fun j _ => by simp [X₀]
    have e := congrArg (fun z : RatFunc ℂ => (z : LaurentSeries ℂ).coeff m) hab
    simp only [hcoe, coeff_coe_finsuppSum (fun _ (r : ℚ) => (r : ℂ)) (fun _ => Rat.cast_zero)] at e
    exact_mod_cast e
  have hζ : Function.Injective (evalLaurent (X₀ ^ L)) := fun a b hab => by
    obtain ⟨τ, hτ⟩ := exists_powerSubstitution L
    have h : ∀ c, Function.Injective (evalLaurent (qVar ^ L : (RatFunc ℚ)ˣ)) →
        τ c = 0 → c = 0 := fun c hi hc => hi (by rw [← hτ, hc, map_zero, map_zero])
    exact sub_eq_zero.1 (h _ (evalLaurent_qVar_pow_injective hLpos)
      (hX (by rw [hτ, map_zero, map_sub, hab, sub_self])))
  let u : Polynomial ℂ →+* RatFunc ℂ :=
    Polynomial.eval₂RingHom RatFunc.C (RatFunc.X * RatFunc.C (ω : ℂ))
  have hu : Function.Injective u := by
    refine (injective_iff_map_eq_zero u).2 fun p hp => ?_
    have e : ∀ p : Polynomial ℂ, algebraMap (Polynomial ℂ) (RatFunc ℂ)
        (p.comp (Polynomial.C (ω : ℂ) * Polynomial.X)) = u p := fun p => by
      induction p using Polynomial.induction_on' with
      | add p q hp hq => rw [Polynomial.add_comp, map_add, map_add, hp, hq]
      | monomial j c =>
        simp only [u, Polynomial.monomial_comp, map_mul, map_pow, RatFunc.algebraMap_C,
          RatFunc.algebraMap_X, Polynomial.coe_eval₂RingHom, Polynomial.eval₂_monomial]
        ring
    have h0 := (map_eq_zero_iff _ (RatFunc.algebraMap_injective ℂ)).1 ((e p).trans hp)
    exact (Polynomial.comp_C_mul_X_eq_zero_iff (mem_nonZeroDivisors_of_ne_zero ω.ne_zero)).1 h0
  let σ : RatFunc ℂ →+* RatFunc ℂ := IsFractionRing.lift hu
  have hσX : σ RatFunc.X = RatFunc.X * RatFunc.C (ω : ℂ) := by
    rw [← RatFunc.algebraMap_X, IsFractionRing.lift_algebraMap]
    simp [u]
  have hσζ : σ ((X₀ ^ L : (RatFunc ℂ)ˣ) : RatFunc ℂ) = -((X₀ ^ L : (RatFunc ℂ)ˣ) : RatFunc ℂ) := by
    rw [Units.val_pow_eq_pow_val, map_pow]
    show σ RatFunc.X ^ L = -(RatFunc.X ^ L)
    rw [hσX, mul_pow, ← map_pow, hω, map_neg, map_one, mul_neg_one]
  obtain ⟨x₀, hx₀⟩ := exists_isColouredInvariant_weylModule g hD (s := X₀) rfl β colour hcol
  have hfix := hx₀.map_eq_self_of_root hζ hD hσζ hg
  rw [hP _ _ x₀ hx₀] at hfix
  have hmul : LaurentPolynomial.eval₂ (Int.castRingHom (RatFunc ℂ))
      (X₀ * Units.map RatFunc.C.toMonoidHom ω) P =
        LaurentPolynomial.eval₂ (Int.castRingHom (RatFunc ℂ)) X₀ P := by
    refine Eq.trans ?_ hfix
    rw [eval₂_eq_finsuppSum, eval₂_eq_finsuppSum, map_finsuppSum]
    refine Finsupp.sum_congr fun m _ => ?_
    simp [X₀, map_zpow₀, hσX, mul_zpow]
  have hdvd : ∀ m ∈ (AddMonoidAlgebra.coeff P).support, ((2 * L : ℕ) : ℤ) ∣ m := fun m hm =>
    (hω₀.zpow_eq_one_iff_dvd m).1 (by
      simpa [ω, Units.ext_iff] using
        zpow_eq_one_of_eval₂_mul_X hmul (Finsupp.mem_support_iff.1 hm))
  refine ⟨(AddMonoidAlgebra.coeff P).sum fun m c =>
    LaurentPolynomial.C c * LaurentPolynomial.T (m / ((2 * L : ℕ) : ℤ)),
    fun {k} _ _ ζ s hs x hx => ?_⟩
  rw [hP ζ s x hx, eval₂_eq_finsuppSum, map_finsuppSum]
  refine Finsupp.sum_congr fun m hm => ?_
  rw [LaurentPolynomial.eval₂_C_mul_T]
  congr 2
  obtain ⟨-, -, -, -, word, R, ρ, ⟨hsζ, -⟩, -⟩ := hx.exists_eq_trace
  rw [← hsζ, ← pow_mul, ← zpow_natCast, ← zpow_mul, ← hL, Nat.mul_comm L 2,
    Int.mul_ediv_cancel' (hdvd m hm)]

end LusztigSpecialisation

end Canon

end
