/-
Tests for `IsSkewFieldOfFractions`.
-/
import Canon.RingTheory.SkewFieldOfFractions
import Canon.RingTheory.OreDomain
import Canon.Lemmas.RingTheory.OreDomain
import Canon.Lemmas.QuantumTorus.FractionField
import Mathlib.Algebra.Order.Ring.Int
import Mathlib.Data.Real.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.NumberTheory.Real.Irrational

/-!
# Tests for skew fields of fractions

Examples: the rationals over the integers, fields of fractions of commutative domains, a division
ring over itself, the rational quaternions over the Lipschitz quaternions, and the skew field of
fractions of a quantum torus. The reals and the field with two elements are not skew fields of
fractions of the integers, and the free algebra on two generators has none.

Properties: a ring has a skew field of fractions exactly when it is a domain with common right
multiples; equality, sum and product of fractions; the fractions with denominators in a suitable
multiplicative set form a subring, the localisation; the universal property, from which the skew
field of fractions is unique up to a unique isomorphism and injective homomorphisms extend to
skew fields of fractions; common left multiples do not give one: the skew polynomial ring
`𝔽₂(T)[X; Frobenius]` has no skew field of fractions although its opposite ring has one.
-/

namespace SkewFieldOfFractionsSanity

open scoped Quaternion

universe u

/-! ### Examples -/

/-- The rational numbers are a skew field of fractions of the integers. -/
theorem isSkewFieldOfFractions_intCast_rat : IsSkewFieldOfFractions (Int.castRingHom ℚ) := by
  refine ⟨Int.cast_injective, fun x => ⟨x.num, x.den, by exact_mod_cast x.den_ne_zero, ?_⟩⟩
  rw [← div_eq_mul_inv]
  exact (Rat.num_div_den x).symm

/-- The field of fractions of a commutative domain is a skew field of fractions of it. -/
theorem isSkewFieldOfFractions_algebraMap_fractionRing (S : Type*) [CommRing S] [IsDomain S] :
    IsSkewFieldOfFractions (algebraMap S (FractionRing S)) :=
  IsSkewFieldOfFractions.of_isFractionRing S (FractionRing S)

/-- A division ring is a skew field of fractions of itself. -/
theorem isSkewFieldOfFractions_id (D : Type*) [DivisionRing D] :
    IsSkewFieldOfFractions (RingHom.id D) :=
  IsSkewFieldOfFractions.id D

/-- The rational quaternions are a skew field of fractions of the Lipschitz quaternions, a
noncommutative example: every rational quaternion is an integral quaternion divided by a
positive integer. -/
theorem exists_isSkewFieldOfFractions_quaternion_int_rat :
    ∃ φ : ℍ[ℤ] →+* ℍ[ℚ], (∀ q : ℍ[ℤ], φ q = ⟨q.re, q.imI, q.imJ, q.imK⟩) ∧
      IsSkewFieldOfFractions φ := by
  have key : ∀ f : ℍ[ℤ] → ℍ[ℚ], (∀ q, (f q).re = q.re) → (∀ q, (f q).imI = q.imI) →
      (∀ q, (f q).imJ = q.imJ) → (∀ q, (f q).imK = q.imK) →
      ∃ φ : ℍ[ℤ] →+* ℍ[ℚ], ∀ q, φ q = f q := by
    intro f h1 h2 h3 h4
    exact ⟨{ toFun := f
             map_one' := by ext <;> simp [h1, h2, h3, h4]
             map_mul' := fun a b => by ext <;> simp [h1, h2, h3, h4]
             map_zero' := by ext <;> simp [h1, h2, h3, h4]
             map_add' := fun a b => by ext <;> simp [h1, h2, h3, h4] }, fun q => rfl⟩
  obtain ⟨φ, hφ⟩ := key (fun q => ⟨q.re, q.imI, q.imJ, q.imK⟩) (fun q => rfl) (fun q => rfl)
    (fun q => rfl) (fun q => rfl)
  have h1 : ∀ q, (φ q).re = q.re := fun q => by rw [hφ]
  have h2 : ∀ q, (φ q).imI = q.imI := fun q => by rw [hφ]
  have h3 : ∀ q, (φ q).imJ = q.imJ := fun q => by rw [hφ]
  have h4 : ∀ q, (φ q).imK = q.imK := fun q => by rw [hφ]
  refine ⟨φ, hφ, fun a b hab => ?_, fun x => ?_⟩
  · ext
    · exact Int.cast_injective (α := ℚ) (by rw [← h1, ← h1, hab])
    · exact Int.cast_injective (α := ℚ) (by rw [← h2, ← h2, hab])
    · exact Int.cast_injective (α := ℚ) (by rw [← h3, ← h3, hab])
    · exact Int.cast_injective (α := ℚ) (by rw [← h4, ← h4, hab])
  · obtain ⟨n, hn⟩ : ∃ n : ℤ, n = x.re.den * x.imI.den * x.imJ.den * x.imK.den := ⟨_, rfl⟩
    have hn0 : n ≠ 0 := by
      rw [hn]
      exact_mod_cast mul_ne_zero (mul_ne_zero (mul_ne_zero x.re.den_ne_zero x.imI.den_ne_zero)
        x.imJ.den_ne_zero) x.imK.den_ne_zero
    have hnq : (n : ℚ) ≠ 0 := by exact_mod_cast hn0
    have key2 : ∀ q : ℚ, ∀ m : ℤ, (m : ℚ) * q.den = n →
        (n : ℚ) * q = ((q.num * m : ℤ) : ℚ) := by
      intro q m hm
      rw [Int.cast_mul, ← hm, mul_assoc, mul_comm (q.den : ℚ) q, Rat.mul_den_eq_num, mul_comm]
    obtain ⟨a, ha1, ha2, ha3, ha4⟩ : ∃ a : ℍ[ℤ],
        a.re = x.re.num * (x.imI.den * x.imJ.den * x.imK.den) ∧
        a.imI = x.imI.num * (x.re.den * x.imJ.den * x.imK.den) ∧
        a.imJ = x.imJ.num * (x.re.den * x.imI.den * x.imK.den) ∧
        a.imK = x.imK.num * (x.re.den * x.imI.den * x.imJ.den) :=
      ⟨⟨_, _, _, _⟩, rfl, rfl, rfl, rfl⟩
    refine ⟨a, (n : ℍ[ℤ]), fun h0 => hn0 (by simpa using congrArg QuaternionAlgebra.re h0), ?_⟩
    have hφn : φ (n : ℍ[ℤ]) = ((n : ℚ) : ℍ[ℚ]) := by
      ext <;> simp
    have hφn0 : φ (n : ℍ[ℤ]) ≠ 0 := by
      rw [hφn]
      intro h0
      exact hnq (by simpa using congrArg QuaternionAlgebra.re h0)
    rw [eq_mul_inv_iff_mul_eq₀ hφn0, hφn]
    refine (Quaternion.mul_coe_eq_smul (n : ℚ) x).trans ?_
    ext
    · rw [Quaternion.re_smul, h1, ha1]
      exact key2 x.re _ (by rw [hn]; push_cast; ring)
    · rw [Quaternion.imI_smul, h2, ha2]
      exact key2 x.imI _ (by rw [hn]; push_cast; ring)
    · rw [Quaternion.imJ_smul, h3, ha3]
      exact key2 x.imJ _ (by rw [hn]; push_cast; ring)
    · rw [Quaternion.imK_smul, h4, ha4]
      exact key2 x.imK _ (by rw [hn]; push_cast; ring)

/-- The skew field of fractions of a quantum torus over a commutative domain, with the embedding
of the quantum torus, is a skew field of fractions of the quantum torus. -/
theorem isSkewFieldOfFractions_quantumTorus {R : Type*} [CommRing R] [IsDomain R] (q : Rˣ)
    {Λ : Type*} [AddCommGroup Λ] [UniqueSums Λ] (ω : Λ →+ Λ →+ ℤ) :
    IsSkewFieldOfFractions (Skein.QuantumTorus.toFractionField q ω :
      Skein.QuantumTorus R q ω →+* Skein.QuantumTorus.FractionField R q ω) :=
  ⟨Skein.QuantumTorus.toFractionField_injective,
    fun x => Skein.QuantumTorus.FractionField.exists_eq_mul_inv x⟩

/-! ### Non-examples -/

/-- The real numbers are not a skew field of fractions of the integers: the square root of two
is not a fraction of integers. -/
theorem not_isSkewFieldOfFractions_intCast_real :
    ¬ IsSkewFieldOfFractions (Int.castRingHom ℝ) := by
  intro h
  obtain ⟨a, b, -, hx⟩ := h.2 (Real.sqrt 2)
  refine irrational_sqrt_two ⟨(a : ℚ) * (b : ℚ)⁻¹, ?_⟩
  rw [hx]
  push_cast
  rfl

/-- The field with two elements is not a skew field of fractions of the integers: reduction
modulo two is not injective. -/
theorem not_isSkewFieldOfFractions_intCast_zmod_two :
    ¬ IsSkewFieldOfFractions (Int.castRingHom (ZMod 2)) := by
  intro h
  have h2 : (2 : ℤ) = 0 := h.1 (by decide)
  omega

/-- The free algebra on two generators, a domain, has no skew field of fractions. -/
theorem not_exists_isSkewFieldOfFractions_freeAlgebra :
    ¬ ∃ (K : Type) (_ : DivisionRing K) (φ : FreeAlgebra ℚ (Fin 2) →+* K),
      IsSkewFieldOfFractions φ := by
  rintro ⟨K, _, φ, h⟩
  exact not_rightOreCondition_freeAlgebra h.rightOreCondition

/-! ### Existence and uniqueness -/

/-- A ring with a skew field of fractions is a domain in which nonzero elements have nonzero
common right multiples. -/
theorem isDomain_and_rightOreCondition_of_isSkewFieldOfFractions {A K : Type*} [Ring A]
    [DivisionRing K] (φ : A →+* K) (h : IsSkewFieldOfFractions φ) :
    IsDomain A ∧ RightOreCondition A :=
  ⟨h.isDomain, h.rightOreCondition⟩

/-- A ring has a skew field of fractions exactly when it is a domain in which nonzero elements
have nonzero common right multiples. -/
theorem exists_isSkewFieldOfFractions_iff_isDomain_and_rightOreCondition (A : Type u)
    [Ring A] :
    (∃ (K : Type u) (_ : DivisionRing K) (φ : A →+* K), IsSkewFieldOfFractions φ) ↔
      IsDomain A ∧ RightOreCondition A :=
  exists_isSkewFieldOfFractions_iff

/-- A ring has a skew field of fractions exactly when it is an Ore domain. -/
theorem exists_isSkewFieldOfFractions_iff_isOreDomain' (A : Type u) [Ring A] :
    (∃ (K : Type u) (_ : DivisionRing K) (φ : A →+* K), IsSkewFieldOfFractions φ) ↔
      IsOreDomain A :=
  exists_isSkewFieldOfFractions_iff_isOreDomain

/-- Every Ore domain has a skew field of fractions. -/
theorem exists_isSkewFieldOfFractions_of_isOreDomain (A : Type u) [Ring A] (h : IsOreDomain A) :
    ∃ (K : Type u) (_ : DivisionRing K) (φ : A →+* K), IsSkewFieldOfFractions φ :=
  h.exists_isSkewFieldOfFractions

/-- Two skew fields of fractions of a ring are isomorphic, by an isomorphism compatible with
the maps from the ring. -/
theorem exists_ringEquiv_of_isSkewFieldOfFractions {A K K' : Type*} [Ring A] [DivisionRing K]
    [DivisionRing K'] (φ : A →+* K) (φ' : A →+* K') (h : IsSkewFieldOfFractions φ)
    (h' : IsSkewFieldOfFractions φ') : ∃ e : K ≃+* K', ∀ a : A, e (φ a) = φ' a :=
  h.exists_ringEquiv h'

/-- A ring homomorphism from a skew field of fractions of `A` to a division ring is determined
by its values on `A`. -/
theorem ringHom_ext_of_isSkewFieldOfFractions {A K T : Type*} [Ring A] [DivisionRing K]
    [DivisionRing T] (φ : A →+* K) (h : IsSkewFieldOfFractions φ) (f g : K →+* T)
    (hfg : ∀ a, f (φ a) = g (φ a)) : f = g :=
  h.ringHom_ext hfg

/-- Fractions with the denominator on the right need common right multiples: the skew
polynomial ring `𝔽₂(T)[X; Frobenius]`, a domain with common left multiples, has no skew field
of fractions, although its opposite ring has one. -/
theorem exists_isSkewFieldOfFractions_op_not_exists_isSkewFieldOfFractions :
    ∃ _ : MulSemiringAction (Multiplicative ℕ) (RatFunc (ZMod 2)),
      (∀ a : RatFunc (ZMod 2), Multiplicative.ofAdd 1 • a = a ^ 2) ∧
      IsDomain (SkewPolynomial (RatFunc (ZMod 2))) ∧
      (∃ (K : Type) (_ : DivisionRing K) (φ : (SkewPolynomial (RatFunc (ZMod 2)))ᵐᵒᵖ →+* K),
        IsSkewFieldOfFractions φ) ∧
      ¬ ∃ (K : Type) (_ : DivisionRing K) (φ : SkewPolynomial (RatFunc (ZMod 2)) →+* K),
        IsSkewFieldOfFractions φ := by
  obtain ⟨act, hact, hd, ho, hn⟩ := exists_isOreDomain_op_not_isOreDomain_skewPolynomial
  exact ⟨act, hact, hd, exists_isSkewFieldOfFractions_iff_isOreDomain.2 ho,
    fun h => hn (exists_isSkewFieldOfFractions_iff_isOreDomain.1 h)⟩

/-! ### Fractions -/

/-- Two fractions `a b⁻¹` and `c d⁻¹` are equal exactly when `a f = c g` and `b f = d g` for some
nonzero `f`, `g`. -/
theorem mul_inv_eq_mul_inv_iff {A K : Type*} [Ring A] [DivisionRing K] (φ : A →+* K)
    (h : IsSkewFieldOfFractions φ) (a b c d : A) (hb : b ≠ 0) (hd : d ≠ 0) :
    φ a * (φ b)⁻¹ = φ c * (φ d)⁻¹ ↔
      ∃ f g : A, f ≠ 0 ∧ g ≠ 0 ∧ a * f = c * g ∧ b * f = d * g :=
  h.mul_inv_eq_mul_inv_iff hb hd

/-- The sum of two fractions with the common denominator `g = b e = d f`:
`a b⁻¹ + c d⁻¹ = (a e + c f) g⁻¹`. -/
theorem mul_inv_add_mul_inv {A K : Type*} [Ring A] [DivisionRing K] (φ : A →+* K)
    (h : IsSkewFieldOfFractions φ) (a b c d e f g : A) (hg : g ≠ 0) (hbe : b * e = g)
    (hdf : d * f = g) :
    φ a * (φ b)⁻¹ + φ c * (φ d)⁻¹ = φ (a * e + c * f) * (φ g)⁻¹ :=
  h.mul_inv_add_mul_inv a c hg hbe hdf

/-- The product of two fractions: if `c f = b e` then `a b⁻¹ · c d⁻¹ = (a e) (d f)⁻¹`. -/
theorem mul_inv_mul_mul_inv {A K : Type*} [Ring A] [DivisionRing K] (φ : A →+* K)
    (h : IsSkewFieldOfFractions φ) (a b c d e f : A) (hb : b ≠ 0) (hf : f ≠ 0)
    (hcf : c * f = b * e) :
    φ a * (φ b)⁻¹ * (φ c * (φ d)⁻¹) = φ (a * e) * (φ (d * f))⁻¹ :=
  h.mul_inv_mul_mul_inv a hb hf hcf

/-- The localisation at a set of denominators. Let `D` be a submonoid of nonzero elements of `A`
with `a * d ∈ d * A` for all `a` in `A` and `d` in `D`, which holds when `d * A = A * d`. The
right fractions with denominators in `D` form a subring of a skew field of fractions of `A`; it
contains `A` and the inverses of the elements of `D`. -/
theorem exists_subring_eq_fractions_of_isSkewFieldOfFractions {A K : Type*} [Ring A]
    [DivisionRing K] (φ : A →+* K) (h : IsSkewFieldOfFractions φ) (D : Submonoid A)
    (hD0 : (0 : A) ∉ D) (hD : ∀ d ∈ D, ∀ a : A, ∃ b : A, a * d = d * b) :
    ∃ S : Subring K, (S : Set K) = {x | ∃ a : A, ∃ d ∈ D, x = φ a * (φ d)⁻¹} ∧
      (∀ a : A, φ a ∈ S) ∧ ∀ d ∈ D, (φ d)⁻¹ ∈ S :=
  h.exists_subring_eq_fractions D hD0 hD

/-! ### The universal property -/

/-- An injective ring homomorphism from `A` to a division ring extends uniquely to a skew field
of fractions of `A`. -/
theorem existsUnique_ringHom_of_injective {A K T : Type*} [Ring A] [DivisionRing K]
    [DivisionRing T] (φ : A →+* K) (h : IsSkewFieldOfFractions φ) (f : A →+* T)
    (hf : Function.Injective f) : ∃! F : K →+* T, ∀ a, F (φ a) = f a :=
  h.exists_unique_ringHom f hf

/-- An injective ring homomorphism `A → B` extends uniquely to skew fields of fractions of `A`
and of `B`. -/
theorem existsUnique_ringHom_of_isSkewFieldOfFractions {A B K K' : Type*} [Ring A] [Ring B]
    [DivisionRing K] [DivisionRing K'] (φ : A →+* K) (φ' : B →+* K')
    (h : IsSkewFieldOfFractions φ) (h' : IsSkewFieldOfFractions φ') (ψ : A →+* B)
    (hψ : Function.Injective ψ) : ∃! Ψ : K →+* K', ∀ a, Ψ (φ a) = φ' (ψ a) :=
  h.exists_unique_ringHom_comp h' ψ hψ

end SkewFieldOfFractionsSanity
