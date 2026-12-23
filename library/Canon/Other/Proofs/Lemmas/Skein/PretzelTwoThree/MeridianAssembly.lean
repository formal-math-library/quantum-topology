import Canon.Other.Proofs.Lemmas.Knot.PretzelTwoThree.MeridianLattice.BaseValues
import Canon.Other.Proofs.Lemmas.Skein.FourPuncturedSphere.TwistLattice
import Canon.Other.Proofs.Lemmas.Skein.PretzelTwoThree.MeridianReadout

/-!
# The lattice of meridian curves in the collar

The twisted loops of the marked plane go to a sequence of curves on a level, and their products
with the words in the two cores to families of skeins of the complement, outside and inside the
cores. The products with the loop round the band are the recursions of the meridian lattice, as
the peripheral terms are read as cores and meridians.

## Main definitions

* `Canon.PretzelTwoThree.bandWord`
* `Canon.PretzelTwoThree.meridianOuter`, `Canon.PretzelTwoThree.meridianInner`

## Main results

* `Canon.PretzelTwoThree.readout_parityConst_mul_bandWord`
* `Canon.PretzelTwoThree.isMeridianLattice_collar`
* `Canon.PretzelTwoThree.coreReadout_meridianRelation_collar`
-/

noncomputable section

open Polynomial
open Canon.Polynomial Canon.Skein
open Canon.Skein.FourPuncturedSphere
    (pairLoop holeLoop outerLoop twistedLoop parityConst baseTriangle
  commute_holeLoop commute_outerLoop twistedLoop_mul_pairLoop pairLoop_mul_twistedLoop)
open scoped Manifold ContDiff

namespace Canon.PretzelTwoThree

variable (n : ℤ) (S : Type*) [CommRing S] (B : Sˣ)

/-- `b` loops round the band times `a` loops round the middle point, in the marked plane. -/
def bandWord (a b : ℕ) : SkeinAlgebra Skein.FourPuncturedSphere.orientation S B :=
  (pairLoop 1).skein _ S B ^ b * (holeLoop 1).skein _ S B ^ a

/-- The meridian curve `k` outside a word of cores. -/
def meridianOuter (k : ℤ) (a b : ℕ) : SkeinModule (modelKnot n).complementOrientation S B :=
  collarClass n S B (levelHom S B (twistedLoop S B (k + 2) * bandWord S B a b))

/-- The meridian curve `k` inside a word of cores. -/
def meridianInner (k : ℤ) (a b : ℕ) : SkeinModule (modelKnot n).complementOrientation S B :=
  collarClass n S B (levelHom S B (bandWord S B a b * twistedLoop S B (k + 2)))

variable {S B}

theorem bandWord_succ_left (a b : ℕ) :
    bandWord S B (a + 1) b = bandWord S B a b * (holeLoop 1).skein _ S B := by
  rw [bandWord, bandWord, pow_succ, mul_assoc]

theorem bandWord_succ_right (a b : ℕ) :
    bandWord S B a (b + 1) = (pairLoop 1).skein _ S B * bandWord S B a b ∧
      bandWord S B a (b + 1) = bandWord S B a b * (pairLoop 1).skein _ S B := by
  refine ⟨by rw [bandWord, bandWord, pow_succ', mul_assoc], ?_⟩
  rw [bandWord, bandWord, pow_succ, mul_assoc, mul_assoc,
    ((commute_holeLoop S B 1 ((pairLoop 1).skein _ S B)).pow_left a).eq]

theorem levelHom_bandWord (a b : ℕ) : levelHom S B (bandWord S B a b) = coreWord S B a b :=
  levelHom_coreProduct a b

variable {n} {R : Type*} [CommRing R] {φ : S →+* R} {M : Type*} [AddCommGroup M] [Module R M]
  {Φ : SkeinModule (modelKnot n).complementOrientation S B →ₛₗ[φ] M} {x : R}
  (hX : ∀ L U, (modelKnot n).IsMeridianExtension L U →
    Φ (SkeinModule.mk _ S B U) = x • Φ (SkeinModule.mk _ S B L))

include hX in
/-- A peripheral term beside a word is read as cores and meridians. -/
theorem readout_parityConst_mul_bandWord (k : ℤ) (a b : ℕ) :
    Φ (collarClass n S B (levelHom S B (parityConst S B (k + 2) * bandWord S B a b))) =
      coreReadout Φ (monomialPair R a b * pairValue x k) := by
  set y := coreSkein S B (w := 0) (.inl rfl) with hy
  have hw : ∀ a b, coreWord S B (a + 1) b = y * coreWord S B a b := fun a b => by
    have h := congrArg (levelHom S B) ((bandWord_succ_left (S := S) (B := B) a b).trans
      (commute_holeLoop S B 1 (bandWord S B a b)).symm.eq)
    rw [map_mul, levelHom_bandWord, levelHom_bandWord, levelHom_holeLoop_middle] at h
    exact h
  have ho : levelHom S B (outerLoop.skein _ S B) = y := levelHom_outerLoop
  have h1 : levelHom S B ((holeLoop 1).skein _ S B) = y := levelHom_holeLoop_middle
  have h0 := levelHom_holeLoop_side (R := S) (A := B) (show (0 : Fin 3) ≠ 1 by decide)
  have h2 := levelHom_holeLoop_side (R := S) (A := B) (show (2 : Fin 3) ≠ 1 by decide)
  by_cases hk : Even k
  · have hk' : Even (k + 2) := by simpa [parity_simps] using hk
    simp only [parityConst, if_pos hk', pairValue, if_pos hk, baseTriangle, add_mul,
      map_add, map_mul (levelHom S B), levelHom_bandWord, ho, h1, h0, h2]
    rw [mul_assoc y, ← hw, ← hw, collarClass_coreWord, readout_sides_mul_coreWord hX,
      mul_add, map_add, mul_comm (monomialPair R a b), coreReadout_C_mul, coreReadout_monomialPair,
      mul_comm (monomialPair R a b), pow_two (X : R[X]), map_mul C, mul_assoc, C_X_mul_monomialPair,
      C_X_mul_monomialPair,
      coreReadout_monomialPair, add_comm]
  · have hk' : ¬Even (k + 2) := by simpa [parity_simps] using hk
    have hc : levelHom S B (outerLoop.skein _ S B * (holeLoop 2).skein _ S B) =
        levelHom S B ((holeLoop 2).skein _ S B * outerLoop.skein _ S B) :=
      congrArg _ (commute_outerLoop S B _).eq
    simp only [map_mul (levelHom S B), ho, h2] at hc
    simp only [parityConst, if_neg hk', pairValue, if_neg hk, baseTriangle, add_mul,
      map_add, map_mul (levelHom S B), levelHom_bandWord, ho, h1, h0, h2]
    rw [hc, mul_assoc, mul_assoc, ← hw, readout_side_mul_coreWord hX (i := 2) (by decide),
      readout_side_mul_coreWord hX (i := 0) (by decide), ← add_smul, ← two_mul, map_mul C,
      mul_left_comm,
      coreReadout_C_mul, mul_comm (monomialPair R a b), C_X_mul_monomialPair,
      coreReadout_monomialPair]

include hX in
/-- The meridian curves in the collar follow the lattice, once the two curves at its bottom have
their values. -/
theorem isMeridianLattice_collar (hbase : HasGraphBases n S B)
    (h3 : ∀ a b, meridianOuter n S B (-3) a b =
      (-(B : S) ^ 2 - (↑B⁻¹ : S) ^ 2) • coreClass n S B a b)
    (h2 : ∀ a b, meridianOuter n S B (-2) a b =
      (-(B : S) ^ 3) • graphStackClass n S B 1 (-2) 1 a b) :
    IsMeridianLattice Φ x (meridianOuter n S B) (meridianInner n S B) := by
  have hc : ∀ (k : ℤ) (a b : ℕ), bandWord S B a b * parityConst S B k =
      parityConst S B k * bandWord S B a b := fun k a b => by
    simp only [parityConst, baseTriangle]
    split_ifs <;>
      exact (((commute_outerLoop S B _).mul_left (commute_holeLoop S B _ _)).add_left
        ((commute_holeLoop S B _ _).mul_left (commute_holeLoop S B _ _))).symm.eq
  have hcoe : ∀ c : S, φ c * φ c = φ c ^ 2 := fun c => (sq _).symm
  refine ⟨fun k a b => ?_, fun k a b => ?_, fun k a => ?_, fun a b => ?_, fun a b => ?_⟩
  · rw [meridianOuter, (bandWord_succ_right a b).1, ← mul_assoc, twistedLoop_mul_pairLoop,
      add_mul, add_mul, smul_mul_assoc, smul_mul_assoc]
    simp only [map_add, map_smul, map_smulₛₗ]
    rw [readout_parityConst_mul_bandWord hX, map_mul φ, map_mul φ, hcoe, hcoe, Units.coe_map,
      Units.coe_map_inv, add_comm (φ (B : S) ^ 2 • _)]
    simp only [meridianOuter, show k + 2 - 1 = k - 1 + 2 by ring,
      show k + 2 + 1 = k + 1 + 2 by ring]
    rfl
  · rw [meridianInner, (bandWord_succ_right a b).2, mul_assoc, pairLoop_mul_twistedLoop,
      mul_add, mul_add, mul_smul_comm, mul_smul_comm, hc]
    simp only [map_add, map_smul, map_smulₛₗ]
    rw [readout_parityConst_mul_bandWord hX, map_mul φ, map_mul φ, hcoe, hcoe, Units.coe_map,
      Units.coe_map_inv]
    simp only [meridianInner, show k + 2 - 1 = k - 1 + 2 by ring,
      show k + 2 + 1 = k + 1 + 2 by ring]
    rfl
  · rw [meridianInner, meridianOuter, bandWord, pow_zero, one_mul,
      ((commute_holeLoop S B 1 (twistedLoop S B (k + 2))).pow_left a).eq]
  · rw [h3, map_smulₛₗ, show meridianValue (Units.map φ.toMonoidHom B) x (-3) =
      loopValue (Units.map φ.toMonoidHom B) from rfl, loopValue, mul_comm, coreReadout_C_mul,
      coreReadout_monomialPair]
    simp
  · have hg : graphValue (Units.map φ.toMonoidHom B) x (-2) 1 =
        C (C (↑(Units.map φ.toMonoidHom B)⁻¹ * x)) * C X +
          C (C (↑(Units.map φ.toMonoidHom B) : R)) * X := by
      set A := Units.map φ.toMonoidHom B
      have hu : C (C (↑A⁻¹ : R)) * C (C (A : R)) = (1 : R[X][X]) := by simp [← map_mul]
      have h0 := graphValue_succ (A := A) (x := x) 0 1
      have h1 := graphValue_succ (A := A) (x := x) (-1) 1
      norm_num at h0 h1
      have g0 : graphValue A x 0 1 = C (C (-(A : R) ^ 3)) * X := by
        simp [graphValue, latticeSeq_zero, latticeSeq_one]
      have g1 : graphValue A x 1 1 =
          C (C (-(A : R) ^ 4)) * (C X * X) + C (C (-(A : R) ^ 2 * x)) := by
        simp [graphValue, latticeSeq_one]
      simp only [map_mul, map_neg, map_pow] at g0 g1 ⊢
      rw [g0, g1] at h0
      rw [g0] at h1
      have hm : graphValue A x (-1) 1 = C (C x) := by
        linear_combination (-C (C (↑A⁻¹ : R))) * h0 +
          (-(graphValue A x (-1) 1) + C (C x) * (C (C (↑A⁻¹ : R)) * C (C (A : R)) + 1) +
            C (C (↑A⁻¹ : R)) * C (C (A : R)) * C (C (A : R)) ^ 2 * (C X * X)) * hu
      rw [hm] at h1
      linear_combination (-C (C (↑A⁻¹ : R))) * h1 +
        (-(graphValue A x (-2) 1) +
          C (C (A : R)) * X * (C (C (↑A⁻¹ : R)) * C (C (A : R)) + 1)) * hu
    rw [h2, map_smulₛₗ, hbase.readout_outer Φ hX, hg, ← map_smul]
    congr 1
    rw [show meridianValue (Units.map φ.toMonoidHom B) x (-2) =
      C (C (-(↑(Units.map φ.toMonoidHom B) : R) ^ 4)) * X +
        C (C (-(↑(Units.map φ.toMonoidHom B) : R) ^ 2 * x) * X) from rfl, Algebra.smul_def,
      show algebraMap R R[X][X] (φ (-(B : S) ^ 3)) =
        C (C (-(↑(Units.map φ.toMonoidHom B) : R) ^ 3)) by simp [Polynomial.algebraMap_apply]]
    have hu : C (C (↑(Units.map φ.toMonoidHom B)⁻¹ : R)) *
        C (C (↑(Units.map φ.toMonoidHom B) : R)) = (1 : R[X][X]) := by simp [← map_mul]
    simp only [map_mul, map_neg, map_pow]
    linear_combination (-(C (C (↑(Units.map φ.toMonoidHom B) : R))) ^ 2 * C (C x) * C X *
      monomialPair R a b) * hu

/-- The meridian relations vanish in any readout. -/
theorem coreReadout_meridianRelation_collar [IsDomain S]
    (hX : ∀ L U, (modelKnot n).IsMeridianExtension L U →
      Φ (SkeinModule.mk _ S B U) = x • Φ (SkeinModule.mk _ S B L))
    (hB : ∀ k : ℤ, B ^ k = 1 → k = 0) (hd : -(B : S) ^ 2 - (↑B⁻¹ : S) ^ 2 ≠ 0)
    (hbase : HasGraphBases n S B) (a b : ℕ) :
    coreReadout Φ (C (X ^ a) * meridianRelation (Units.map φ.toMonoidHom B) x b) = 0 :=
  coreReadout_meridianRelation
    (isMeridianLattice_collar hX hbase (collarClass_diagonal_mul_cores hB hd)
      (collarClass_untwisted_mul_cores hB hd hbase))
    (isMeridianLattice_collar (fun _ _ h => Knot.sphereValue_meridianExtension h) hbase
      (collarClass_diagonal_mul_cores hB hd) (collarClass_untwisted_mul_cores hB hd hbase))
    hX hB hd exists_isMeridianExtension_cores_mul_twice a b

end Canon.PretzelTwoThree

end
