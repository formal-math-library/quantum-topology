import Canon.Other.Proofs.Lemmas.Skein.SkeinModule.KnotSphereValue
import Canon.Other.Proofs.Lemmas.Skein.PretzelTwoThree.CoreReadout

/-!
# The meridian relation read off the two cores

Two families of skeins that a readout sends to the meridian curves outside and inside the cores
satisfy the recursions of the meridian lattice. If the curve `0` beside inner cores is up to
framing a meridian beside the cores, its value in the three-sphere removes the factor of framing,
and the readout sends the meridian relations to zero.

## Main definitions

* `Canon.PretzelTwoThree.IsMeridianLattice`

## Main results

* `Canon.PretzelTwoThree.coreReadout_meridianRelation`
-/

noncomputable section

open Polynomial
open Canon.Polynomial Canon.Skein
open scoped Manifold ContDiff

namespace Canon.PretzelTwoThree

variable {n : ℤ} {S : Type*} [CommRing S] {B : Sˣ} {R : Type*} [CommRing R] {φ : S →+* R}
  {M : Type*} [AddCommGroup M] [Module R M]

/-- The families `F` of curves outside the cores and `G` inside them follow the meridian lattice
under the readout, with `x` the value of a meridian. -/
structure IsMeridianLattice (Φ : SkeinModule (modelKnot n).complementOrientation S B →ₛₗ[φ] M)
    (x : R) (F G : ℤ → ℕ → ℕ → SkeinModule (modelKnot n).complementOrientation S B) : Prop where
  outer : ∀ k a b, Φ (F k a (b + 1)) =
    (↑(Units.map φ.toMonoidHom B)⁻¹ : R) ^ 2 • Φ (F (k + 1) a b) +
      (↑(Units.map φ.toMonoidHom B) : R) ^ 2 • Φ (F (k - 1) a b) +
        coreReadout Φ (monomialPair R a b * pairValue x k)
  inner : ∀ k a b, Φ (G k a (b + 1)) =
    (↑(Units.map φ.toMonoidHom B) : R) ^ 2 • Φ (G (k + 1) a b) +
      (↑(Units.map φ.toMonoidHom B)⁻¹ : R) ^ 2 • Φ (G (k - 1) a b) +
        coreReadout Φ (monomialPair R a b * pairValue x k)
  eq_of_no_core : ∀ k a, Φ (G k a 0) = Φ (F k a 0)
  negThree : ∀ a b, Φ (F (-3) a b) =
    coreReadout Φ (monomialPair R a b * meridianValue (Units.map φ.toMonoidHom B) x (-3))
  negTwo : ∀ a b, Φ (F (-2) a b) =
    coreReadout Φ (monomialPair R a b * meridianValue (Units.map φ.toMonoidHom B) x (-2))

variable {Φ : SkeinModule (modelKnot n).complementOrientation S B →ₛₗ[φ] M} {x : R}
  {F G : ℤ → ℕ → ℕ → SkeinModule (modelKnot n).complementOrientation S B}

/-- Inside the cores a meridian curve is read as its value beside the monomial. -/
theorem IsMeridianLattice.readout_inner (h : IsMeridianLattice Φ x F G) (k : ℤ) (a b : ℕ) :
    Φ (G k a b) =
      coreReadout Φ (C (X ^ a) * meridianBeside (Units.map φ.toMonoidHom B) x k b) :=
  eq_meridianBeside (coreReadout Φ) (fun k a b => Φ (G k a b)) h.inner
    (fun k a => (h.eq_of_no_core k a).trans
      (eq_mul_meridianValue (coreReadout Φ) (fun k a b => Φ (F k a b)) h.outer h.negThree h.negTwo
        k a 0)) k a b

/-- The meridian relations are read as zero. -/
theorem coreReadout_meridianRelation [IsDomain S] (h : IsMeridianLattice Φ x F G)
    (h₀ : IsMeridianLattice ((modelKnot n).sphereValue B) (-(B : S) ^ 2 - (↑B⁻¹ : S) ^ 2) F G)
    (hX : ∀ L U, (modelKnot n).IsMeridianExtension L U →
      Φ (SkeinModule.mk _ S B U) = x • Φ (SkeinModule.mk _ S B L))
    (hB : ∀ k : ℤ, B ^ k = 1 → k = 0) (h₂ : -(B : S) ^ 2 - (↑B⁻¹ : S) ^ 2 ≠ 0)
    (hglue : ∀ a b, ∃ L U, (modelKnot n).IsMeridianExtension L U ∧
      SkeinModule.mk _ S B L = coreClass n S B a b ∧
      Skein.IsFramingMultiple (modelKnot n).complementOrientation S B
        (G 0 a b) (SkeinModule.mk _ S B U)) (a b : ℕ) :
    coreReadout Φ (C (X ^ a) * meridianRelation (Units.map φ.toMonoidHom B) x b) = 0 := by
  obtain ⟨L, U, hU, hL, hm⟩ := hglue a b
  have hid : Units.map (RingHom.id S).toMonoidHom B = B := Units.ext rfl
  have hU' : (modelKnot n).sphereValue B (SkeinModule.mk _ S B U) =
      (-(B : S) ^ 2 - (↑B⁻¹ : S) ^ 2) ^ (a + b + 1) := by
    rw [Knot.sphereValue_meridianExtension hU, hL, sphereValue_coreClass, ← pow_succ']
  have hG : (modelKnot n).sphereValue B (G 0 a b) =
      (-(B : S) ^ 2 - (↑B⁻¹ : S) ^ 2) ^ (a + b + 1) := by
    rw [h₀.readout_inner, hid, coreReadout_sphereValue, map_mul, map_pow C, map_pow,
        loopEvaluation_C_X,
      loopEvaluation_meridianBeside, ← pow_add, add_assoc]
  have e := Knot.eq_of_isFramingMultiple_of_sphereValue hB hm (hG.trans hU'.symm)
    (hU' ▸ pow_ne_zero _ h₂)
  rw [meridianRelation, mul_sub, map_sub, ← h.readout_inner, e, hX L U hU, hL, mul_left_comm,
    coreReadout_C_mul, ← monomialPair, coreReadout_monomialPair, sub_self]

end Canon.PretzelTwoThree

end
