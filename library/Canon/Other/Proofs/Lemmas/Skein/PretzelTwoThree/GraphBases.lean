import Canon.Other.Proofs.Lemmas.Knot.PretzelTwoThree.CoreGraph
import Canon.Other.Proofs.Lemmas.Knot.PretzelTwoThree.MeridianGraph
import Canon.Other.Proofs.Lemmas.Skein.PretzelTwoThree.CoreReadout

/-!
# The bottom of the lattice of graph curves

If the powers of the variable are linearly independent over the integers, the values in the
three-sphere fix the framing factors of the graphs with one turn, and the crossing of the core
next to a graph gives the graph with both turns. So the four curves at the bottom of the lattice
have the classes of a disc, the cores with a kink, and both cores or a meridian.

## Main results

* `Canon.PretzelTwoThree.hasGraphBases`
-/

noncomputable section

open Function Set
open Canon.Skein Canon.Skein.TwicePuncturedDisc
open scoped Manifold ContDiff

namespace Canon.PretzelTwoThree

variable {n : ℤ} {S : Type*} [CommRing S] {B : Sˣ}

variable (hB : LinearIndependent ℤ fun k : ℤ => ((B ^ k : Sˣ) : S))
include hB

lemma trivialLoop_ne_zero : -(B : S) ^ 2 - (↑B⁻¹ : S) ^ 2 ≠ 0 := fun h => by
  have := linearIndependent_iff.1 hB (Finsupp.single 2 1 + Finsupp.single (-2) 1) (by
    simp [map_add, zpow_neg]
    linear_combination -h)
  simpa using DFunLike.congr_fun this 2

/-- Two framing factors that resolve the trivial loop are inverse kinks. -/
lemma kinks_of_trivialLoop {k l : ℤ}
    (h : (B : S) * ↑((-(B ^ 3)) ^ k) + (↑B⁻¹ : S) * ↑((-(B ^ 3)) ^ l) =
      -(B : S) ^ 2 - (↑B⁻¹ : S) ^ 2) :
    k = -1 ∧ l = 1 := by
  have hu : ∀ m : ℤ, (↑((-(B ^ 3)) ^ m) : S) =
      (((-1 : ℤˣ) ^ m : ℤˣ) : ℤ) • ((B ^ (3 * m) : Sˣ) : S) := fun m => by
    have e : -(B ^ 3) = Units.map (Int.castRingHom S).toMonoidHom (-1) * B ^ 3 :=
      Units.ext (by simp)
    rw [e, mul_zpow, ← map_zpow, ← zpow_natCast, ← zpow_mul, Units.val_mul, zsmul_eq_mul]
    rfl
  have := linearIndependent_iff.1 hB
    (Finsupp.single (3 * k + 1) (((-1 : ℤˣ) ^ k : ℤˣ) : ℤ) +
      Finsupp.single (3 * l - 1) (((-1 : ℤˣ) ^ l : ℤˣ) : ℤ) +
      (Finsupp.single 2 1 + Finsupp.single (-2) 1)) (by
    simp only [map_add, Finsupp.linearCombination_single, zpow_add, zpow_sub, zpow_one,
      Units.val_mul]
    rw [hu, hu] at h
    simp only [zsmul_eq_mul, zpow_neg, Units.val_pow_eq_pow_val, zpow_ofNat,
      ← inv_pow] at h ⊢
    push_cast
    linear_combination h)
  constructor
  · by_contra hk
    have h2 := DFunLike.congr_fun this (-2)
    simp [show 3 * k + 1 ≠ -2 by omega, show 3 * l - 1 ≠ -2 by omega] at h2
  · by_contra hl
    have h2 := DFunLike.congr_fun this 2
    simp [show 3 * k + 1 ≠ 2 by omega, show 3 * l - 1 ≠ 2 by omega] at h2

/-- Classes equal up to framing to a class with a value are fixed by the relation between them. -/
lemma eq_kink_smul {x y c : SkeinModule (modelKnot n).complementOrientation S B} [IsDomain S]
    (hx : IsFramingMultiple (modelKnot n).complementOrientation S B x c)
    (hy : IsFramingMultiple (modelKnot n).complementOrientation S B y c)
    (hc : (modelKnot n).sphereValue B c ≠ 0)
    (h : (-(B : S) ^ 2 - (↑B⁻¹ : S) ^ 2) • c = (B : S) • x + (↑B⁻¹ : S) • y) :
    y = (-(B : S) ^ 3) • c := by
  obtain ⟨k, rfl⟩ := hx
  obtain ⟨l, rfl⟩ := hy
  have e := congrArg ((modelKnot n).sphereValue B) h
  simp only [map_add, map_smul, smul_eq_mul, ← mul_assoc, ← add_mul] at e
  obtain ⟨-, rfl⟩ := kinks_of_trivialLoop hB (mul_right_cancel₀ hc e).symm
  simp

/-- The curves at the bottom of the lattice. -/
theorem hasGraphBases [IsDomain S] : HasGraphBases n S B := by
  have hc : ∀ a b, (modelKnot n).sphereValue B (coreClass n S B a b) ≠ 0 := fun a b => by
    rw [sphereValue_coreClass]
    exact pow_ne_zero _ (trivialLoop_ne_zero hB)
  have disc : ∀ a b, graphStackClass n S B 1 0 0 a b =
      (-(B : S) ^ 2 - (↑B⁻¹ : S) ^ 2) • coreClass n S B a b := fun a b => by
    rw [graphStackClass_graphZero, straightClass_stack_eq_coreClass n S B (.inl rfl)]
  have left : ∀ a b, graphStackClass n S B 1 1 0 a b =
      (-(B : S) ^ 3) • coreClass n S B (a + 1) b := fun a b => by
    refine eq_kink_smul hB ?_ ?_ (hc _ _)
      ((disc (a + 1) b).symm.trans (by simpa using graphStackClass_succ_left B (.inl rfl) 0 0 a b))
    · simpa [straightClass_stack_eq_coreClass n S B (.inl rfl : (1 : ℤ) = 1 ∨ _)] using
        isFramingMultiple_graphStackClass_neg_one_zero (n := n) B a b
    · simpa [straightClass_stack_eq_coreClass n S B (.inl rfl : (1 : ℤ) = 1 ∨ _)] using
        isFramingMultiple_graphStackClass_one_zero (n := n) B a b
  have right : ∀ a b, graphStackClass n S B 1 0 1 a b =
      (-(B : S) ^ 3) • coreClass n S B a (b + 1) := fun a b => by
    refine eq_kink_smul hB ?_ ?_ (hc _ _)
      ((disc a (b + 1)).symm.trans (by simpa using graphStackClass_succ_right B (.inl rfl) 0 0 a b))
    · simpa [straightClass_stack_eq_coreClass n S B (.inl rfl : (1 : ℤ) = 1 ∨ _)] using
        isFramingMultiple_graphStackClass_zero_neg_one (n := n) B a b
    · simpa [straightClass_stack_eq_coreClass n S B (.inl rfl : (1 : ℤ) = 1 ∨ _)] using
        isFramingMultiple_graphStackClass_zero_one (n := n) B a b
  refine ⟨disc, left, right, fun a b => ?_⟩
  obtain ⟨L, U, hU, hL, hW⟩ := exists_isMeridianExtension_graphStackClass (n := n) a b B
  refine ⟨L, U, hU, (straightClass_eq hL B).symm.trans (straightClass_stack_eq_coreClass n S B
      (.inl rfl) a b),
    ?_⟩
  have h : (-(B : S) ^ 3) • coreClass n S B (a + 1) (b + 1) =
      (B : S) • SkeinModule.mk _ S B U + (↑B⁻¹ : S) • graphStackClass n S B 1 1 1 a b := by
    rw [← right (a + 1) b, ← hW]
    simpa using graphStackClass_succ_left B (.inl rfl) 0 1 a b
  have h' := congrArg ((B : S) • ·) h
  simp only [smul_add, smul_smul, Units.mul_inv, one_smul] at h'
  rw [show -(B : S) ^ 4 = (B : S) * -(B : S) ^ 3 by ring, h', add_right_comm, ← add_smul,
    show (B : S) * B + -(B : S) ^ 2 = 0 by ring, zero_smul, zero_add]

end Canon.PretzelTwoThree

end
