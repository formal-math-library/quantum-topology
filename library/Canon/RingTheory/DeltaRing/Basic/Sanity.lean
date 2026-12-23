import Canon.RingTheory.DeltaRing.Basic
import Mathlib.Algebra.Polynomial.Expand
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.RingTheory.WittVector.Basic

open MvPolynomial

universe u

namespace DeltaStructure

variable (p : ℕ) [hp : Fact p.Prime]

/-- Characterisation: `p · binomialCorrection p x y = x^p + y^p - (x+y)^p`.

See more: Bhatt–Scholze, Prisms and prismatic cohomology, §2.1, Definition 2.1.
Catalogue: nt-def-ring. -/
theorem mul_binomialCorrection {R : Type*} [CommRing R] (x y : R) :
    (p : R) * binomialCorrection p x y = x ^ p + y ^ p - (x + y) ^ p := by
  rw [add_pow_prime_eq' hp.out x y, binomialCorrection]; ring

/-- Low degree: for `p = 2` the correction `(x^2 + y^2 - (x+y)^2)/2` is `-xy`.

See more: Bhatt–Scholze, Prisms and prismatic cohomology, §2.1, Definition 2.1.
Catalogue: nt-def-ring. -/
theorem binomialCorrection_two {R : Type*} [CommRing R] (x y : R) :
    binomialCorrection 2 x y = -(x * y) := by
  rw [binomialCorrection, show Finset.Ioo 0 2 = {1} by decide, Finset.sum_singleton]; norm_num

omit hp in
/-- A Frobenius lift `ψ` determines a function `d` with `ψ x = x^p + p d(x)`. -/
theorem exists_delta_of_lift {R : Type*} [CommRing R] (ψ : R →+* R)
    (hψ : ∀ x, ∃ r, ψ x = x ^ p + p * r) : ∃ d : R → R, ∀ x, ψ x = x ^ p + p * d x :=
  ⟨fun x => (hψ x).choose, fun x => (hψ x).choose_spec⟩

/-- The δ-structure `δ(x) = (ψ(x) - x^p)/p` of a Frobenius lift `ψ` on a `p`-torsionfree
ring. -/
noncomputable def ofFrobeniusLift {R : Type*} [CommRing R]
    (hR : ∀ r : R, (p : R) * r = 0 → r = 0) (ψ : R →+* R)
    (hψ : ∀ x, ∃ r, ψ x = x ^ p + p * r) : DeltaStructure p R :=
  have cancel : ∀ a b : R, (p : R) * a = p * b → a = b := fun a b h =>
    sub_eq_zero.1 (hR _ (by rw [mul_sub, h, sub_self]))
  have hs := (exists_delta_of_lift p ψ hψ).choose_spec
  { delta := (exists_delta_of_lift p ψ hψ).choose
    delta_zero := cancel _ _ (by
      have h := hs 0; rw [map_zero, zero_pow hp.out.ne_zero] at h; linear_combination -h)
    delta_one := cancel _ _ (by have h := hs 1; rw [map_one, one_pow] at h; linear_combination -h)
    delta_mul := fun x y => cancel _ _ (by
      have h := hs (x * y); rw [map_mul] at h
      linear_combination ψ y * hs x + (x ^ p + p * (exists_delta_of_lift p ψ hψ).choose x) * hs y - h)
    delta_add := fun x y => cancel _ _ (by
      have h := hs (x + y); rw [map_add] at h
      linear_combination hs x + hs y - h - mul_binomialCorrection p x y) }

/-- `ψ x = x^p + p δ(x)` for the δ-structure of a Frobenius lift `ψ`. -/
theorem ofFrobeniusLift_spec {R : Type*} [CommRing R] (hR : ∀ r : R, (p : R) * r = 0 → r = 0)
    (ψ : R →+* R) (hψ : ∀ x, ∃ r, ψ x = x ^ p + p * r) (x : R) :
    ψ x = x ^ p + p * (ofFrobeniusLift p hR ψ hψ).delta x :=
  (exists_delta_of_lift p ψ hψ).choose_spec x

/-- `ℤ` is `p`-torsionfree. -/
theorem int_torsionFree : ∀ r : ℤ, (p : ℤ) * r = 0 → r = 0 :=
  fun _ h => (mul_eq_zero.1 h).resolve_left (by exact_mod_cast hp.out.ne_zero)

/-- Fermat, `p ∣ x - x^p` in `ℤ`. -/
theorem int_dvd_sub_pow (x : ℤ) : (p : ℤ) ∣ x - x ^ p := by
  rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]; push_cast; rw [ZMod.pow_card, sub_self]

/-- `id` is a Frobenius lift on `ℤ`. -/
theorem int_lift (x : ℤ) : ∃ r, RingHom.id ℤ x = x ^ p + p * r := by
  obtain ⟨r, hr⟩ := int_dvd_sub_pow p x
  exact ⟨r, by rw [RingHom.id_apply]; linear_combination hr⟩

/-- The δ-structure on `ℤ` with Frobenius `id`. -/
noncomputable def intDelta : DeltaStructure p ℤ :=
  ofFrobeniusLift p (int_torsionFree p) (RingHom.id ℤ) (int_lift p)

/-- Test (Example 2.6, restricted from `ℤ_(p)` to `ℤ`): `δ(x) = (x - x^p)/p` is a δ-structure.

See more: Bhatt–Scholze, Prisms and prismatic cohomology, §2.1, Definition 2.1.
Catalogue: nt-def-ring. -/
theorem int_delta_test : ∃ D : DeltaStructure p ℤ, ∀ x, D.delta x = (x - x ^ p) / p := by
  refine ⟨intDelta p, fun x => ?_⟩
  have h := ofFrobeniusLift_spec p (int_torsionFree p) (RingHom.id ℤ) (int_lift p) x
  rw [RingHom.id_apply] at h
  unfold intDelta
  rw [show x - x ^ p = p * (ofFrobeniusLift p (int_torsionFree p) (RingHom.id ℤ) (int_lift p)).delta x
      by linear_combination h,
    Int.mul_ediv_cancel_left _ (by exact_mod_cast hp.out.ne_zero)]

/-- Non-instance: `δ = 0` is not a δ-structure on `ℤ` (the additivity defect `(2 - 2^p)/p ≠ 0`).

See more: Bhatt–Scholze, Prisms and prismatic cohomology, §2.1, Definition 2.1.
Catalogue: nt-def-ring. -/
theorem not_exists_zero_delta : ¬ ∃ D : DeltaStructure p ℤ, ∀ x, D.delta x = 0 := by
  rintro ⟨D, hD⟩
  have h := D.delta_add 1 1
  simp only [hD] at h
  have h2 := mul_binomialCorrection p (1 : ℤ) 1
  rw [show binomialCorrection p (1 : ℤ) 1 = 0 by linarith, mul_zero, one_pow,
    show (1 : ℤ) + 1 = 2 by norm_num] at h2
  have h4 : (4 : ℤ) ≤ 2 ^ p :=
    calc (4 : ℤ) = 2 ^ 2 := by norm_num
      _ ≤ 2 ^ p := pow_le_pow_right₀ (by norm_num) hp.out.two_le
  linarith

omit hp in
/-- `binomialCorrection` commutes with `ℤ → T`. -/
theorem intCast_binomialCorrection {T : Type*} [CommRing T] (a b : ℤ) :
    ((binomialCorrection p a b : ℤ) : T) = binomialCorrection p (a : T) (b : T) := by
  have h : Int.castRingHom T (binomialCorrection p a b) =
      binomialCorrection p (Int.castRingHom T a) (Int.castRingHom T b) := by
    simp only [binomialCorrection, map_neg, map_sum, map_mul, map_pow, map_natCast]
  simpa only [eq_intCast] using h

omit hp in
/-- Agreement: every δ-structure on a ring `T` is compatible with every δ-structure on `ℤ` along
`ℤ → T`.

See more: Bhatt–Scholze, Prisms and prismatic cohomology, §2.1, Definition 2.1.
Catalogue: nt-def-ring. -/
theorem delta_intCast {T : Type*} [CommRing T] (D : DeltaStructure p ℤ) (E : DeltaStructure p T)
    (m : ℤ) : E.delta (m : T) = ((D.delta m : ℤ) : T) := by
  refine Int.induction_on m ?_ ?_ ?_
  · simp [E.delta_zero, D.delta_zero]
  · intro i ih
    rw [Int.cast_add, Int.cast_one, E.delta_add, D.delta_add, ih, E.delta_one, D.delta_one,
      Int.cast_add, Int.cast_add, Int.cast_zero, intCast_binomialCorrection, Int.cast_one]
  · intro i ih
    have e1 := E.delta_add ((-(i : ℤ) - 1 : ℤ) : T) 1
    have d1 := D.delta_add (-(i : ℤ) - 1) 1
    rw [E.delta_one] at e1
    rw [D.delta_one] at d1
    rw [show ((-(i : ℤ) - 1 : ℤ) : T) + 1 = ((-(i : ℤ) : ℤ) : T) by push_cast; ring, ih] at e1
    rw [show -(i : ℤ) - 1 + 1 = -(i : ℤ) by ring] at d1
    rw [d1, Int.cast_add, Int.cast_add, Int.cast_zero, intCast_binomialCorrection,
      Int.cast_one] at e1
    linear_combination -e1

omit hp in
/-- Characterisation: `ℤ` has exactly one δ-structure.

See more: Bhatt–Scholze, Prisms and prismatic cohomology, §2.1, Definition 2.1.
Catalogue: nt-def-ring. -/
theorem int_delta_unique (D E : DeltaStructure p ℤ) : D = E := by
  have h : D.delta = E.delta := funext fun m => by simpa using delta_intCast p E D m
  cases D; cases E; cases h; rfl

omit hp in
/-- Characterisation: a morphism of δ-rings commutes with the Frobenius lifts.

See more: Bhatt–Scholze, Prisms and prismatic cohomology, §2.1, Definition 2.1.
Catalogue: nt-def-ring. -/
theorem hom_map_frobenius {R S : Type*} [CommRing R] [CommRing S] {D : DeltaStructure p R}
    {E : DeltaStructure p S} (g : D.Hom E) (x : R) :
    g.toRingHom (D.frobenius x) = E.frobenius (g.toRingHom x) := by
  have h : g.toRingHom (D.delta x) = E.delta (g.toRingHom x) := g.map_delta' x
  show g.toRingHom (x ^ p + p * D.delta x) = g.toRingHom x ^ p + p * E.delta (g.toRingHom x)
  rw [map_add, map_pow, map_mul, map_natCast, h]

/-- Characterisation (Remark 2.2): the Frobenius lift `x ↦ x^p + p δ(x)` is a ring endomorphism.

See more: Bhatt–Scholze, Prisms and prismatic cohomology, §2.1, Remark 2.2.
Catalogue: nt-con-frobenius-lift-of-a-ring. -/
theorem frobenius_isRingHom {R : Type*} [CommRing R] (D : DeltaStructure p R) :
    ∃ f : R →+* R, ⇑f = D.frobenius :=
  ⟨{ toFun := D.frobenius
     map_one' := by
       show (1 : R) ^ p + p * D.delta 1 = 1
       rw [D.delta_one, one_pow, mul_zero, add_zero]
     map_mul' := fun x y => by
       show (x * y) ^ p + p * D.delta (x * y) = (x ^ p + p * D.delta x) * (y ^ p + p * D.delta y)
       rw [D.delta_mul]; ring
     map_zero' := by
       show (0 : R) ^ p + p * D.delta 0 = 0
       rw [D.delta_zero, zero_pow hp.out.ne_zero, mul_zero, add_zero]
     map_add' := fun x y => by
       show (x + y) ^ p + p * D.delta (x + y) = (x ^ p + p * D.delta x) + (y ^ p + p * D.delta y)
       rw [D.delta_add, add_pow_prime_eq' hp.out x y, binomialCorrection]; ring }, rfl⟩

/-- Characterisation: the Frobenius of the δ-structure attached to a Frobenius lift `ψ` is `ψ`.

See more: Bhatt–Scholze, Prisms and prismatic cohomology, §2.1, Remark 2.2.
Catalogue: nt-con-frobenius-lift-of-a-ring. -/
theorem frobenius_ofFrobeniusLift {R : Type*} [CommRing R]
    (hR : ∀ r : R, (p : R) * r = 0 → r = 0) (ψ : R →+* R) (hψ : ∀ x, ∃ r, ψ x = x ^ p + p * r)
    (x : R) : (ofFrobeniusLift p hR ψ hψ).frobenius x = ψ x :=
  (ofFrobeniusLift_spec p hR ψ hψ x).symm

/-- The Frobenius of the (unique) δ-structure on `ℤ` is the identity.

See more: Bhatt–Scholze, Prisms and prismatic cohomology, §2.1, Remark 2.2.
Catalogue: nt-con-frobenius-lift-of-a-ring. -/
theorem frobenius_int (D : DeltaStructure p ℤ) (x : ℤ) : D.frobenius x = x := by
  rw [int_delta_unique p D (intDelta p), intDelta, frobenius_ofFrobeniusLift, RingHom.id_apply]

omit hp in
/-- Characterisation (Remark 2.3): a rank-one element satisfies `φ(x) = x^p`.

See more: Bhatt–Scholze, Prisms and prismatic cohomology, §2.1, Remark 2.3.
Catalogue: nt-def-rank-1-element-of-a-ring. -/
theorem frobenius_of_isRankOne {R : Type*} [CommRing R] (D : DeltaStructure p R) (x : R)
    (h : D.IsRankOne x) : D.frobenius x = x ^ p := by
  show x ^ p + p * D.delta x = x ^ p
  rw [show D.delta x = 0 from h, mul_zero, add_zero]

omit hp in
/-- Test (Remark 2.3): in a `p`-torsionfree δ-ring, `φ(x) = x^p` implies that `x` has rank 1.

See more: Bhatt–Scholze, Prisms and prismatic cohomology, §2.1, Remark 2.3.
Catalogue: nt-def-rank-1-element-of-a-ring. -/
theorem isRankOne_of_frobenius_eq {R : Type*} [CommRing R] (D : DeltaStructure p R)
    (hR : ∀ r : R, (p : R) * r = 0 → r = 0) (x : R) (h : D.frobenius x = x ^ p) :
    D.IsRankOne x := by
  apply hR
  have h' : x ^ p + p * D.delta x = x ^ p := h
  linear_combination h'

/-- `ℤ[X]` is `p`-torsionfree. -/
theorem poly_torsionFree : ∀ r : Polynomial ℤ, (p : Polynomial ℤ) * r = 0 → r = 0 :=
  fun _ h => (mul_eq_zero.1 h).resolve_left (by exact_mod_cast hp.out.ne_zero)

/-- `f ↦ f(X^p)` is a Frobenius lift on `ℤ[X]`. -/
theorem poly_lift (f : Polynomial ℤ) :
    ∃ r, (Polynomial.expand ℤ p).toRingHom f = f ^ p + p * r := by
  have hdvd : Polynomial.C (p : ℤ) ∣ Polynomial.expand ℤ p f - f ^ p := by
    rw [Polynomial.C_dvd_iff_dvd_coeff]
    intro i
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    have h : Polynomial.map (Int.castRingHom (ZMod p)) (Polynomial.expand ℤ p f - f ^ p) = 0 := by
      rw [Polynomial.map_sub, Polynomial.map_expand, Polynomial.map_pow, ZMod.expand_card,
        sub_self]
    simpa only [Polynomial.coeff_map, Polynomial.coeff_zero, eq_intCast] using
      congrArg (fun g => Polynomial.coeff g i) h
  obtain ⟨r, hr⟩ := hdvd
  refine ⟨r, ?_⟩
  rw [← map_natCast Polynomial.C p]
  show Polynomial.expand ℤ p f = _
  linear_combination hr

/-- The δ-structure on `ℤ[X]` with Frobenius `X ↦ X^p`. -/
noncomputable def polyDelta : DeltaStructure p (Polynomial ℤ) :=
  ofFrobeniusLift p (poly_torsionFree p) (Polynomial.expand ℤ p).toRingHom (poly_lift p)

/-- On `ℤ[X]` with `φ(f) = f(X^p)`, the Frobenius of `X` is `X^p`, not `X`.

See more: Bhatt–Scholze, Prisms and prismatic cohomology, §2.1, Remark 2.2.
Catalogue: nt-con-frobenius-lift-of-a-ring. -/
theorem frobenius_X : (polyDelta p).frobenius Polynomial.X = Polynomial.X ^ p := by
  rw [polyDelta, frobenius_ofFrobeniusLift]; simp

/-- `X ∈ ℤ[X]` (with `φ(X) = X^p`) has rank 1, although `X^p ≠ X`.

See more: Bhatt–Scholze, Prisms and prismatic cohomology, §2.1, Remark 2.3.
Catalogue: nt-def-rank-1-element-of-a-ring. -/
theorem isRankOne_X : (polyDelta p).IsRankOne Polynomial.X :=
  isRankOne_of_frobenius_eq p _ (poly_torsionFree p) _ (frobenius_X p)

/-- The Frobenius `X_i ↦ X_i^p + p X_{i+1}` of `ℚ[X_0, X_1, …]`. -/
noncomputable def phiRat : MvPolynomial ℕ ℚ → MvPolynomial ℕ ℚ :=
  ⇑(aeval fun j => (X j ^ p + C (p : ℚ) * X (j + 1) : MvPolynomial ℕ ℚ))

/-- `J_0 = X_0`.

See more: Bhatt–Scholze, Prisms and prismatic cohomology, §2.1, Remark 2.13.
Catalogue: nt-con-joyal-s-n-operations. -/
theorem joyalPolyRat_zero : joyalPolyRat p 0 = X 0 := by
  rw [joyalPolyRat, xInTermsOfW_zero, bind₁_X_right]; rfl

/-- `J_1 = X_1`, i.e. `δ_1 = δ`.

See more: Bhatt–Scholze, Prisms and prismatic cohomology, §2.1, Remark 2.13.
Catalogue: nt-con-joyal-s-n-operations. -/
theorem joyalPolyRat_one : joyalPolyRat p 1 = X 1 := by
  have e : joyalPolyRat p = fun n => bind₁ (fun i => (phiRat p)^[i] (X 0)) (xInTermsOfW p ℚ n) :=
    rfl
  have key : bind₁ (joyalPolyRat p) (wittPolynomial p ℚ 1) = X 0 ^ p + C (p : ℚ) * X 1 := by
    rw [e, ← bind₁_bind₁, bind₁_xInTermsOfW_wittPolynomial, bind₁_X_right]
    simp [phiRat]
  rw [wittPolynomial_one, map_add, map_mul, bind₁_C_right, bind₁_X_right, map_pow,
    bind₁_X_right, joyalPolyRat_zero] at key
  have hp0 : (C (p : ℚ) : MvPolynomial ℕ ℚ) ≠ 0 := by simp [hp.out.ne_zero]
  exact mul_left_cancel₀ hp0 (by linear_combination key)

/-- The coefficients of `joyalPoly p n` are the numerators of those of
`joyalPolyRat p n`. -/
theorem coeff_joyalPoly (n : ℕ) (m : ℕ →₀ ℕ) :
    coeff m (joyalPoly p n) = (coeff m (joyalPolyRat p n)).num :=
  rfl

/-- The integral Joyal polynomial `J_0` is `X_0` in `ℤ[X_0, X_1, …]`.

See more: Bhatt–Scholze, Prisms and prismatic cohomology, §2.1, Remark 2.13.
Catalogue: nt-con-joyal-s-n-operations. -/
theorem joyalPoly_zero : joyalPoly p 0 = X 0 := by
  ext m
  rw [coeff_joyalPoly, joyalPolyRat_zero, coeff_X, coeff_X]
  split_ifs <;> rfl

/-- The integral Joyal polynomial `J_1` is `X_1` in `ℤ[X_0, X_1, …]`.

See more: Bhatt–Scholze, Prisms and prismatic cohomology, §2.1, Remark 2.13.
Catalogue: nt-con-joyal-s-n-operations. -/
theorem joyalPoly_one : joyalPoly p 1 = X 1 := by
  ext m
  rw [coeff_joyalPoly, joyalPolyRat_one, coeff_X, coeff_X]
  split_ifs <;> rfl

/-- Joyal's `δ_0` is the identity.

See more: Bhatt–Scholze, Prisms and prismatic cohomology, §2.1, Remark 2.13.
Catalogue: nt-con-joyal-s-n-operations. -/
theorem joyalOp_zero {R : Type*} [CommRing R] (D : DeltaStructure p R) (x : R) :
    D.joyalOp 0 x = x := by
  rw [joyalOp, joyalPoly_zero, aeval_X]
  rfl

/-- Joyal's `δ_1` is `δ`.

See more: Bhatt–Scholze, Prisms and prismatic cohomology, §2.1, Remark 2.13.
Catalogue: nt-con-joyal-s-n-operations. -/
theorem joyalOp_one {R : Type*} [CommRing R] (D : DeltaStructure p R) (x : R) :
    D.joyalOp 1 x = D.delta x := by
  rw [joyalOp, joyalPoly_one, aeval_X]
  rfl

/-- Test (Remark 2.7): the first two Witt coordinates of `w_R(x)` are `(x, δ(x))`.

See more: Bhatt–Scholze, Prisms and prismatic cohomology, §2.1, Remark 2.7.
Catalogue: nt-con-canonical-map-w-r-r-w-r-for-a-ring-r. -/
theorem toWitt_coeff_zero_one {R : Type*} [CommRing R] (D : DeltaStructure p R) (x : R) :
    (D.toWitt x).coeff 0 = x ∧ (D.toWitt x).coeff 1 = D.delta x := by
  rw [toWitt, WittVector.coeff_mk]
  exact ⟨joyalOp_zero p D x, joyalOp_one p D x⟩

/-- Characterisation: the ghost component `0` of `w_R(x)` is `x`.

See more: Bhatt–Scholze, Prisms and prismatic cohomology, §2.1, Remark 2.7.
Catalogue: nt-con-canonical-map-w-r-r-w-r-for-a-ring-r. -/
theorem ghostComponent_zero_toWitt {R : Type*} [CommRing R] (D : DeltaStructure p R) (x : R) :
    WittVector.ghostComponent 0 (D.toWitt x) = x := by
  rw [WittVector.ghostComponent_apply, wittPolynomial_zero, aeval_X]
  exact (toWitt_coeff_zero_one p D x).1

/-- Characterisation: the ghost component `1` of `w_R(x)` is the Frobenius lift `φ(x)`.

See more: Bhatt–Scholze, Prisms and prismatic cohomology, §2.1, Remark 2.7.
Catalogue: nt-con-canonical-map-w-r-r-w-r-for-a-ring-r. -/
theorem ghostComponent_one_toWitt {R : Type*} [CommRing R] (D : DeltaStructure p R) (x : R) :
    WittVector.ghostComponent 1 (D.toWitt x) = D.frobenius x := by
  obtain ⟨h0, h1⟩ := toWitt_coeff_zero_one p D x
  rw [WittVector.ghostComponent_apply, wittPolynomial_one]
  simp [h0, h1, frobenius, add_comm]

omit hp in
/-- `ℤ` (with any δ-structure) is the free δ-ring on the empty set, i.e. initial.

See more: Bhatt–Scholze, Prisms and prismatic cohomology, §2.1, Notation 2.8.
Catalogue: nt-not-notation-and-for-free-and-quotient-rings. -/
theorem int_isFree (D : DeltaStructure p ℤ) : D.IsFree (Empty.elim : Empty → ℤ) := by
  intro T _ E f
  refine ⟨⟨Int.castRingHom T, fun x => (delta_intCast p D E x).symm⟩,
    funext fun e => e.elim, ?_⟩
  rintro ⟨g, hg⟩ -
  have : g = Int.castRingHom T := RingHom.ext_int _ _
  subst this; rfl

/-- The zero δ-structure on the zero ring. -/
def unitDelta : DeltaStructure p Unit where
  delta _ := 0
  delta_zero := rfl
  delta_one := rfl
  delta_mul _ _ := Subsingleton.elim _ _
  delta_add _ _ := Subsingleton.elim _ _

/-- Degenerate: on the zero ring, `w_R` is the unique map `R → W(R)`.

See more: Bhatt–Scholze, Prisms and prismatic cohomology, §2.1, Remark 2.7.
Catalogue: nt-con-canonical-map-w-r-r-w-r-for-a-ring-r. -/
theorem toWitt_unitDelta (f : Unit → WittVector p Unit) : (unitDelta p).toWitt = f :=
  funext fun _ => WittVector.ext fun _ => Subsingleton.elim _ _

/-- Non-instance: the zero ring is not the free δ-ring on the empty set (it maps to nothing).

See more: Bhatt–Scholze, Prisms and prismatic cohomology, §2.1, Notation 2.8.
Catalogue: nt-not-notation-and-for-free-and-quotient-rings. -/
theorem unit_not_isFree : ¬ (unitDelta p).IsFree (Empty.elim : Empty → Unit) := by
  intro h
  obtain ⟨g, -, -⟩ := h ℤ (intDelta p) Empty.elim
  have h1 := g.toRingHom.map_one
  rw [show (1 : Unit) = 0 from Subsingleton.elim _ _, map_zero] at h1
  exact zero_ne_one h1

omit hp in
/-- Degenerate: killing `1` in a δ-ring gives the zero ring.

See more: Bhatt–Scholze, Prisms and prismatic cohomology, §2.1, Notation 2.8.
Catalogue: nt-not-notation-and-for-free-and-quotient-rings. -/
theorem isQuotient_one {A Q : Type*} [CommRing A] [CommRing Q] {D : DeltaStructure p A}
    {E : DeltaStructure p Q} (q : D.Hom E) (hq : IsQuotient q {1}) (a b : Q) : a = b := by
  have h : (1 : Q) = 0 := by simpa using hq.1 1 (Set.mem_singleton 1)
  exact @Subsingleton.elim _ (subsingleton_of_zero_eq_one h.symm) a b

omit hp in
/-- Characterisation: a δ-quotient map is an epimorphism of δ-rings.

See more: Bhatt–Scholze, Prisms and prismatic cohomology, §2.1, Notation 2.8.
Catalogue: nt-not-notation-and-for-free-and-quotient-rings. -/
theorem isQuotient_hom_ext {A : Type*} {Q T : Type u} [CommRing A] [CommRing Q] [CommRing T]
    {D : DeltaStructure p A} {E : DeltaStructure p Q} (q : D.Hom E) (s : Set A)
    (hq : IsQuotient q s) (G : DeltaStructure p T) (h₁ h₂ : E.Hom G)
    (h : ∀ a, h₁.toRingHom (q.toRingHom a) = h₂.toRingHom (q.toRingHom a)) : h₁ = h₂ := by
  let g : D.Hom G := ⟨h₁.toRingHom.comp q.toRingHom, fun x => by
    have e1 : q.toRingHom (D.delta x) = E.delta (q.toRingHom x) := q.map_delta' x
    have e2 : h₁.toRingHom (E.delta (q.toRingHom x)) = G.delta (h₁.toRingHom (q.toRingHom x)) :=
      h₁.map_delta' _
    show h₁.toRingHom (q.toRingHom (D.delta x)) = G.delta (h₁.toRingHom (q.toRingHom x))
    rw [e1, e2]⟩
  obtain ⟨k, -, hk⟩ := hq.2 T G g fun a ha => by
    show h₁.toRingHom (q.toRingHom a) = 0
    rw [hq.1 a ha, map_zero]
  exact (hk h₁ fun _ => rfl).trans (hk h₂ fun a => (h a).symm).symm

omit hp in
/-- The identity δ-map of `(A, D)` is the δ-quotient of `A` by `∅`.

See more: Bhatt–Scholze, Prisms and prismatic cohomology, §2.1, Notation 2.8.
Catalogue: nt-not-notation-and-for-free-and-quotient-rings. -/
theorem isQuotient_id_empty {A : Type*} [CommRing A] (D : DeltaStructure p A) :
    IsQuotient (⟨RingHom.id A, fun _ => rfl⟩ : D.Hom D) (∅ : Set A) := by
  refine ⟨fun a ha => ha.elim, fun T _ G g _ => ⟨g, fun a => rfl, ?_⟩⟩
  rintro ⟨h, hh⟩ e
  obtain ⟨g, hg⟩ := g
  have : h = g := RingHom.ext e
  subst this; rfl

omit hp in
/-- The map `ℤ → 0` to the zero δ-ring is the δ-quotient of `ℤ` by `{1}`.

See more: Bhatt–Scholze, Prisms and prismatic cohomology, §2.1, Notation 2.8.
Catalogue: nt-not-notation-and-for-free-and-quotient-rings. -/
theorem isQuotient_int_unit (D : DeltaStructure p ℤ) :
    IsQuotient (⟨⟨⟨⟨fun _ => (), rfl⟩, fun _ _ => rfl⟩, rfl, fun _ _ => rfl⟩,
      fun _ => rfl⟩ : D.Hom (unitDelta p)) ({1} : Set ℤ) := by
  refine ⟨fun _ _ => rfl, fun T _ G g hg => ?_⟩
  have h10 : (1 : T) = 0 := by simpa using hg 1 rfl
  have : Subsingleton T := subsingleton_of_zero_eq_one h10.symm
  refine ⟨⟨⟨⟨⟨fun _ => 0, Subsingleton.elim _ _⟩, fun _ _ => Subsingleton.elim _ _⟩, rfl,
    fun _ _ => Subsingleton.elim _ _⟩, fun _ => Subsingleton.elim _ _⟩,
    fun _ => Subsingleton.elim _ _, fun h _ => ?_⟩
  obtain ⟨h, hh⟩ := h
  congr 1; ext x; exact Subsingleton.elim _ _

end DeltaStructure
