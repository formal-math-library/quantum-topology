/-
Tests for the Rouquier complex of a braid.
-/
import Canon.Published3.Soergel.BraidComplex
import Canon.Soergel.RouquierEK.Sanity
import Canon.Soergel.RouquierWord.Sanity

/-!
# Tests for the Rouquier complex of a braid

The class of a braid contains the complex of each of its words; products of braids go to tensor
products, the trivial braid to the polynomial ring, and the generators and their inverses to the
two-term complexes of the crossings. The complexes of words in the normalisation of Hogancamp and
Mellit differ from these by a shift, and those in the normalisation of Elias and Khovanov by a shift
and the inversion of the letters. On two strands the trivial braid, the generator and its inverse
have different classes.
-/

namespace Published3.BraidComplexSanity

open Soergel Soergel.BimoduleComplex

variable (k : Type) [CommRing k] {n : ℕ}

/-- A complex is in the class of the braid of a word exactly if it is homotopy equivalent to the
Rouquier complex of the word. -/
theorem mk_eq_rouquierClass_iff (w : List (Fin (n - 1) × Bool)) (M : BimoduleComplex k n) :
    Quotient.mk (bimoduleHomotopySetoid k n) M =
        rouquierClass k (Braid.BraidGroup.mk n (FreeGroup.mk w)) ↔
      M.HomotopyEquivalent (rouquierEH k n w) := by
  rw [rouquierClass_mk]
  exact Quotient.eq

/-- The class of a braid contains the complex `Soergel.rouquierComplex` of each of its words. -/
theorem rouquierClass_mk_rouquierComplex (w : List (Fin (n - 1) × Bool)) :
    rouquierClass k (Braid.BraidGroup.mk n (FreeGroup.mk w)) =
      Quotient.mk _ (rouquierComplex k n w) :=
  rouquierClass_mk k w

/-- The complex of a word in the normalisation of Elias and Khovanov is in the class of the braid
with all letters inverted, up to a shift of the internal degree. -/
theorem rouquierEK_homotopyEquivalent (w : List (Fin (n - 1) × Bool)) (M : BimoduleComplex k n)
    (hM : rouquierClass k (Braid.BraidGroup.mk n (FreeGroup.mk (w.map fun x => (x.1, !x.2)))) =
      Quotient.mk _ M) :
    (rouquierEK k n w).HomotopyEquivalent
      (M.shift (w.map fun x => if x.2 then (-1 : ℤ) else 1).sum 0) :=
  ((rouquierEK_htpyEquiv_shift_rouquierEH k n w).trans
    ((htpyEquiv_iff_homotopyEquivalent.2 (Quotient.exact
      ((rouquierClass_mk k _).symm.trans hM))).shift _ _)).homotopyEquivalent

/-- The complex of a word in the normalisation of Hogancamp and Mellit is in the class of the braid,
up to a shift. -/
theorem rouquierHM_homotopyEquivalent (w : List (Fin (n - 1) × Bool)) (M : BimoduleComplex k n)
    (hM : rouquierClass k (Braid.BraidGroup.mk n (FreeGroup.mk w)) = Quotient.mk _ M) :
    (rouquierHM k n w).HomotopyEquivalent
      (M.shift (w.map fun x => if x.2 then (1 : ℤ) else -1).sum
        (-(w.map fun x => if x.2 then (1 : ℤ) else -1).sum)) :=
  ((rouquierHM_htpyEquiv_shift_rouquierEH k n w).trans
    ((htpyEquiv_iff_homotopyEquivalent.2 (Quotient.exact
      ((rouquierClass_mk k _).symm.trans hM))).shift _ _)).homotopyEquivalent

/-- The trivial braid has the class of the polynomial ring. -/
theorem rouquierClass_one :
    rouquierClass k (1 : Braid.BraidGroup n) = Quotient.mk _ (regular k n) :=
  rouquierClass_mk k []

/-- A generator has the class of `B_i → R(1)`. -/
theorem rouquierClass_generator (i : Fin (n - 1)) :
    rouquierClass k (Braid.BraidGroup.σ i) = Quotient.mk _ (positiveEH k n i) :=
  (rouquierClass_mk k [(i, true)]).trans (Quotient.sound (HtpyEquiv.rightUnit _).homotopyEquivalent)

/-- The inverse of a generator has the class of `R(-1) → B_i`. -/
theorem rouquierClass_generator_inv (i : Fin (n - 1)) :
    rouquierClass k (Braid.BraidGroup.σ i)⁻¹ = Quotient.mk _ (negativeEH k n i) :=
  (rouquierClass_mk k [(i, false)]).trans
    (Quotient.sound (HtpyEquiv.rightUnit _).homotopyEquivalent)

/-- The complex of a product of braids is the tensor product of their complexes. -/
theorem rouquierClass_mul (β β' : Braid.BraidGroup n) (M N : BimoduleComplex k n)
    (hM : rouquierClass k β = Quotient.mk _ M) (hN : rouquierClass k β' = Quotient.mk _ N) :
    rouquierClass k (β * β') = Quotient.mk _ (M.tensor N) := by
  obtain ⟨⟨w⟩, rfl⟩ := PresentedGroup.mk_surjective _ β
  obtain ⟨⟨w'⟩, rfl⟩ := PresentedGroup.mk_surjective _ β'
  have hM' := htpyEquiv_iff_homotopyEquivalent.2
    (Quotient.exact ((rouquierClass_mk k w).symm.trans hM))
  have hN' := htpyEquiv_iff_homotopyEquivalent.2
    (Quotient.exact ((rouquierClass_mk k w').symm.trans hN))
  exact (rouquierClass_mk k (w ++ w')).trans (Quotient.sound
    ((htpyEquiv_iff_homotopyEquivalent.2 (RouquierSanity.rouquierEH_append_homotopyEquivalent
      w w')).trans (hM'.tensor hN')).homotopyEquivalent)

/-- On two strands the trivial braid, the generator and its inverse have three different
classes. -/
theorem rouquierClass_two_strands [Nontrivial k] :
    rouquierClass k (Braid.BraidGroup.σ (n := 2) 0) ≠ rouquierClass k (1 : Braid.BraidGroup 2) ∧
      rouquierClass k (Braid.BraidGroup.σ (n := 2) 0)⁻¹ ≠
        rouquierClass k (1 : Braid.BraidGroup 2) ∧
      rouquierClass k (Braid.BraidGroup.σ (n := 2) 0) ≠
        rouquierClass k (Braid.BraidGroup.σ (n := 2) 0)⁻¹ := by
  obtain ⟨h1, h2, h3⟩ :=
    not_homotopyEquivalent_rouquierComplex_crossing k
  exact ⟨fun h => h2 (Quotient.exact h), fun h => h3 (Quotient.exact h),
    fun h => h1 (Quotient.exact h)⟩

end Published3.BraidComplexSanity
