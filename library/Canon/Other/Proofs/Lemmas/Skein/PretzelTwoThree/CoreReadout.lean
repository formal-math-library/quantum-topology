import Canon.Other.Proofs.Lemmas.Knot.PretzelTwoThree.CoreMonomial
import Canon.Other.Proofs.Lemmas.Knot.PretzelTwoThree.GraphLattice
import Canon.Other.Proofs.Lemmas.Knot.PretzelTwoThree.StackValue
import Canon.Other.Proofs.Lemmas.Skein.PretzelTwoThree.LatticeEvaluation
import Canon.Other.Proofs.Lemmas.Skein.TwicePuncturedDisc.ArcDegree
import Mathlib.Algebra.Polynomial.Basic

/-!
# Reading skeins of the pretzel model off the two cores

A semilinear map out of the skein module of the complement that multiplies the class of a meridian
extension by a scalar `x` sends every graph curve beside a stack of cores to the value of the
lattice, read on the monomials in the two cores, once it does so for the four curves at the bottom
of the lattice.

## Main definitions

* `Canon.PretzelTwoThree.coreClass`: the skein of a monomial in the two cores.
* `Canon.PretzelTwoThree.coreReadout`: its image, extended linearly to `R[X][X]`.
* `Canon.PretzelTwoThree.HasGraphBases`: the four curves at the bottom of the lattice.

## Main results

* `Canon.PretzelTwoThree.sphereValue_coreClass`
* `Canon.PretzelTwoThree.HasGraphBases.readout_inner`
-/

noncomputable section

open Polynomial
open Canon.Polynomial Canon.Skein Canon.Skein.TwicePuncturedDisc
open scoped Manifold ContDiff

namespace Canon.PretzelTwoThree

variable (n : ℤ) (S : Type*) [CommRing S] (B : Sˣ)

/-- The skein of `a` left cores and `b` outer ones in the complement of the model knot. -/
def coreClass (a b : ℕ) : SkeinModule (modelKnot n).complementOrientation S B :=
  SkeinModule.map S B (contMDiff_handlebodyEmbedding n) (injective_handlebodyEmbedding n)
    (isOrientationPreserving_handlebodyEmbedding n) (loopMonomial S B ![a, 0, b])

/-- A stack at the top is the monomial in the two cores. -/
theorem straightClass_stack_eq_coreClass {σ : ℤ} (hσ : σ = 1 ∨ σ = -1) (a b : ℕ) :
    straightClass n S B (coreStack (stackTime σ) a b) = coreClass n S B a b :=
  straightClass_coreStack (injective_stackTime hσ)
    (fun k => ⟨by linarith [(stackTime_mem hσ k).1], (stackTime_mem hσ k).2⟩) a b S B

/-- The graph curves with at most one turn at each angle, outside stacks of cores: a disc, the two
cores with one kink, and both cores or a meridian. -/
structure HasGraphBases : Prop where
  disc : ∀ a b, graphStackClass n S B 1 0 0 a b =
    (-(B : S) ^ 2 - (↑B⁻¹ : S) ^ 2) • coreClass n S B a b
  left : ∀ a b, graphStackClass n S B 1 1 0 a b = (-(B : S) ^ 3) • coreClass n S B (a + 1) b
  right : ∀ a b, graphStackClass n S B 1 0 1 a b = (-(B : S) ^ 3) • coreClass n S B a (b + 1)
  both : ∀ a b, ∃ L U, (modelKnot n).IsMeridianExtension L U ∧
    SkeinModule.mk _ S B L = coreClass n S B a b ∧
    graphStackClass n S B 1 1 1 a b = (-(B : S) ^ 4) • coreClass n S B (a + 1) (b + 1) +
      (-(B : S) ^ 2) • SkeinModule.mk _ S B U

variable {n S B} {R : Type*} [CommRing R] {φ : S →+* R} {M : Type*} [AddCommGroup M] [Module R M]
  (Φ : SkeinModule (modelKnot n).complementOrientation S B →ₛₗ[φ] M)

/-- The linear map that sends `y ^ a * z ^ b` to the image of `a` left and `b` outer cores. -/
def coreReadout : R[X][X] →ₗ[R] M :=
  lsum fun b => lsum fun a => LinearMap.toSpanSingleton R M (Φ (coreClass n S B a b))

@[simp] theorem coreReadout_monomialPair (a b : ℕ) :
    coreReadout Φ (monomialPair R a b) = Φ (coreClass n S B a b) := by
  rw [monomialPair, C_mul_X_pow_eq_monomial, ← monomial_one_right_eq_X_pow, coreReadout]
  simp [lsum_apply, sum_monomial_index]

private theorem graphValue_bases (A : Rˣ) (x : R) :
    graphValue A x 0 0 = loopValue A ∧ graphValue A x 1 0 = C (C (-(A : R) ^ 3)) * C X ∧
      graphValue A x 0 1 = C (C (-(A : R) ^ 3)) * X ∧
      graphValue A x 1 1 = C (C (-(A : R) ^ 4)) * (C X * X) + C (C (-(A : R) ^ 2 * x)) := by
  simp [graphValue, latticeSeq_zero, latticeSeq_one]

theorem coreReadout_C_mul (c : R) (p : R[X][X]) :
    coreReadout Φ (C (C c) * p) = c • coreReadout Φ p := by
  rw [← map_smul, Algebra.smul_def]
  rfl

/-- The cores have the values of trivial loops in the three-sphere. -/
theorem sphereValue_coreClass (n : ℤ) (B : Sˣ) (a b : ℕ) :
    (modelKnot n).sphereValue B (coreClass n S B a b) =
      (-(B : S) ^ 2 - (↑B⁻¹ : S) ^ 2) ^ (a + b) := by
  have hi := injective_stackTime (σ := 1) (.inl rfl)
  have hm := stackTime_mem (σ := 1) (.inl rfl)
  rw [← straightClass_stack_eq_coreClass n S B (.inl rfl : (1 : ℤ) = 1 ∨ (1 : ℤ) = -1)]
  exact sphereValue_coreStack hi
    (fun k => ⟨by linarith [(hm k).1], by linarith [(hm k).2]⟩) a b B

/-- Read in the three-sphere, both variables are trivial loops. -/
theorem coreReadout_sphereValue (n : ℤ) (B : Sˣ) (f : S[X][X]) :
    coreReadout ((modelKnot n).sphereValue B) f = loopEvaluation B f := by
  rw [eq_sum_monomialPair f]
  simp only [map_sum, map_smul]
  refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun a _ => ?_
  rw [coreReadout_monomialPair, loopEvaluation_monomialPair, sphereValue_coreClass]

variable {x : R} (hX : ∀ L U, (modelKnot n).IsMeridianExtension L U →
  Φ (SkeinModule.mk _ S B U) = x • Φ (SkeinModule.mk _ S B L))

include hX in
/-- Outside the cores a graph curve is read as the cores times its value. -/
theorem HasGraphBases.readout_outer (h : HasGraphBases n S B) (i j : ℤ) (a b : ℕ) :
    Φ (graphStackClass n S B 1 i j a b) =
      coreReadout Φ (monomialPair R a b * graphValue (Units.map φ.toMonoidHom B) x i j) := by
  refine eq_mul_graphValue (coreReadout Φ) (fun i j a b => Φ (graphStackClass n S B 1 i j a b))
    (fun i j a b => ?_) (fun i j a b => ?_) (fun a b => ?_) (fun a b => ?_) (fun a b => ?_)
    (fun a b => ?_) i j a b
  · rw [graphStackClass_succ_left B (.inl rfl), map_add, map_smulₛₗ, map_smulₛₗ, add_comm,
      Units.coe_map, Units.coe_map_inv]
    rfl
  · rw [graphStackClass_succ_right B (.inl rfl), map_add, map_smulₛₗ, map_smulₛₗ, add_comm,
      Units.coe_map, Units.coe_map_inv]
    rfl
  · rw [h.disc, map_smulₛₗ, (graphValue_bases _ x).1, loopValue, mul_comm, coreReadout_C_mul,
      coreReadout_monomialPair]
    simp
  · rw [h.left, map_smulₛₗ, (graphValue_bases _ x).2.1, mul_left_comm, coreReadout_C_mul,
      mul_comm, C_X_mul_monomialPair, coreReadout_monomialPair]
    simp
  · rw [h.right, map_smulₛₗ, (graphValue_bases _ x).2.2.1, mul_left_comm, coreReadout_C_mul,
      mul_comm, X_mul_monomialPair, coreReadout_monomialPair]
    simp
  · obtain ⟨L, U, hU, hL, e⟩ := h.both a b
    have hm : ∀ c d : R, monomialPair R a b * (C (C c) * (C X * X) + C (C d)) =
        C (C c) * monomialPair R (a + 1) (b + 1) + C (C d) * monomialPair R a b := fun c d => by
      rw [← C_X_mul_monomialPair, ← X_mul_monomialPair]
      ring
    rw [e, map_add, map_smulₛₗ, map_smulₛₗ, hX L U hU, hL, smul_smul,
      (graphValue_bases _ x).2.2.2, hm, map_add, coreReadout_C_mul, coreReadout_C_mul,
      coreReadout_monomialPair, coreReadout_monomialPair]
    simp

include hX in
/-- Inside the cores a graph curve is read as its value beside the monomial. -/
theorem HasGraphBases.readout_inner (h : HasGraphBases n S B) (i j : ℤ) (a b : ℕ) :
    Φ (graphStackClass n S B (-1) i j a b) =
      coreReadout Φ
        (graphBeside (Units.map φ.toMonoidHom B) x (i, j) (monomialPair R a b)) := by
  refine eq_graphBeside (coreReadout Φ) (fun i j a b => Φ (graphStackClass n S B (-1) i j a b))
    (fun i j a b => ?_) (fun i j a b => ?_) (fun i j => ?_) i j a b
  · rw [graphStackClass_succ_left B (.inr rfl), map_add, map_smulₛₗ, map_smulₛₗ,
      sub_neg_eq_add, ← sub_eq_add_neg, Units.coe_map, Units.coe_map_inv]
    rfl
  · rw [graphStackClass_succ_right B (.inr rfl), map_add, map_smulₛₗ, map_smulₛₗ,
      sub_neg_eq_add, ← sub_eq_add_neg, Units.coe_map, Units.coe_map_inv]
    rfl
  · rw [graphStackClass_zero_zero B (-1) 1, h.readout_outer Φ hX, monomialPair_zero, one_mul]

end Canon.PretzelTwoThree

end
