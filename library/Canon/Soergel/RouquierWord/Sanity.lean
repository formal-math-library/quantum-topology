import Canon.Soergel.RouquierWord
import Canon.Soergel.Rouquier.Sanity
import Canon.Lemmas.Soergel.Invariance
import Canon.Lemmas.Soergel.Crossing
import Canon.Lemmas.Soergel.FullTwistTwo

/-!
# Tests for the Rouquier complex of a braid word

The complex is `Soergel.rouquierEH`, and differs from the complex `Soergel.rouquierHM` of
Hogancamp and Mellit by a shift. The tests give the complex of the empty word, the complexes
of a generator and of its inverse with their terms, degrees and differentials, the tensor
product formula for a concatenation of words, the homological degrees in which the complex lives,
the invariance under the relations of the braid group (words of one braid have homotopy equivalent
complexes; a generator cancels against its inverse), the triply graded homology of the two
crossings on two strands, which tells them apart from each other and from the polynomial ring,
and the triply graded homology of the full twist on two strands.
-/

namespace Soergel

open TensorProduct BimoduleComplex

/-! ### The link with `Soergel.rouquierEH`, the empty word and the letters -/

/-- The Rouquier complex of a braid word is the complex `Soergel.rouquierEH` of that word. -/
theorem rouquierComplex_eq_rouquierEH (k : Type) [CommRing k] (n : ℕ)
    (β : List (Fin (n - 1) × Bool)) : rouquierComplex k n β = rouquierEH k n β :=
  rfl

/-- The Rouquier complex of the empty word is the polynomial ring, in homological degree zero
with zero differential. -/
theorem rouquierComplex_nil (k : Type) [CommRing k] (n : ℕ) :
    rouquierComplex k n [] = regular k n :=
  rfl

/-- The Rouquier complex of a word beginning with a generator is `F(σ_i) ⊗ F(rest)`, where
`F(σ_i) = (B_i → R(1))`: the differential of `F(σ_i)` is the multiplication map on `B_i` and zero
on `R(1)`, and its part of bidegree `(a, b)` is the part of degree `a + 1` of `B_i` (without
shift) for `b = 0`, the polynomials of degree `a + 1` for `b = 1`, and zero otherwise. -/
theorem rouquierComplex_cons_true (k : Type) [CommRing k] (n : ℕ) (i : Fin (n - 1))
    (β : List (Fin (n - 1) × Bool)) :
    rouquierComplex k n ((i, true) :: β) = (positiveEH k n i).tensor (rouquierComplex k n β) ∧
      (∀ (t : MvPolynomial (Fin n) k ⊗[invariants k n i] MvPolynomial (Fin n) k)
        (f : MvPolynomial (Fin n) k), (positiveEH k n i).d (t, f) = (0, mulMap k n i t)) ∧
      ∀ a b : ℤ, (positiveEH k n i).piece a b =
        (if b = 0 then soergelPiece k n i (a + 1) else ⊥).prod
          (if b = 1 then polyPiece k n (a + 1) else ⊥) :=
  ⟨rfl, RouquierSanity.positiveEH_d_apply i, RouquierSanity.positiveEH_piece i⟩

/-- The Rouquier complex of a word beginning with the inverse of a generator is
`F(σ_i⁻¹) ⊗ F(rest)`, where `F(σ_i⁻¹) = (R(-1) → B_i)`: the differential sends a polynomial `f`
in `R(-1)` to `(f ⊗ 1) (x_lo ⊗ 1 - 1 ⊗ x_hi)` and vanishes on `B_i`, and the part of bidegree
`(a, b)` consists of the polynomials of degree `a - 1` for `b = -1`, of the part of degree `a + 1`
of `B_i` (without shift) for `b = 0`, and is zero otherwise. -/
theorem rouquierComplex_cons_false (k : Type) [CommRing k] (n : ℕ) (i : Fin (n - 1))
    (β : List (Fin (n - 1) × Bool)) :
    rouquierComplex k n ((i, false) :: β) = (negativeEH k n i).tensor (rouquierComplex k n β) ∧
      (∀ (f : MvPolynomial (Fin n) k)
        (t : MvPolynomial (Fin n) k ⊗[invariants k n i] MvPolynomial (Fin n) k),
        (negativeEH k n i).d (f, t) = (0, (f ⊗ₜ[invariants k n i] 1) * unitElement k n i)) ∧
      ∀ a b : ℤ, (negativeEH k n i).piece a b =
        (if b = -1 then polyPiece k n (a - 1) else ⊥).prod
          (if b = 0 then soergelPiece k n i (a + 1) else ⊥) :=
  ⟨rfl, RouquierSanity.negativeEH_d_apply i, RouquierSanity.negativeEH_piece i⟩

/-- The two differentials of the letters compose to the root: the differential of `F(σ_i⁻¹)`
sends `f` to `(f ⊗ 1) (x_lo ⊗ 1 - 1 ⊗ x_hi)`, and the differential of `F(σ_i)` sends this element
of `B_i` to `f * (x_lo - x_hi)`. -/
theorem rouquierComplex_letters_d (k : Type) [CommRing k] (n : ℕ) (i : Fin (n - 1))
    (f g : MvPolynomial (Fin n) k)
    (t : MvPolynomial (Fin n) k ⊗[invariants k n i] MvPolynomial (Fin n) k) :
    rouquierComplex k n [(i, true)] = (positiveEH k n i).tensor (regular k n) ∧
      rouquierComplex k n [(i, false)] = (negativeEH k n i).tensor (regular k n) ∧
      (positiveEH k n i).d (((negativeEH k n i).d (f, t)).2, g) =
        (0, f * (MvPolynomial.X (lo n i) - MvPolynomial.X (hi n i))) :=
  ⟨rfl, rfl, RouquierSanity.positiveEH_d_negativeEH_d i f g t⟩

/-! ### The link with the normalisation of Hogancamp and Mellit -/

/-- The complex `Soergel.rouquierHM` of a braid word, in the normalisation of Hogancamp and
Mellit, is the Rouquier complex of that word shifted by `(Q T⁻¹)^e`, up to homotopy equivalence,
where `e` is the number of generators in the word minus the number of inverses of generators. -/
theorem rouquierHM_homotopyEquivalent_shift_rouquierComplex (k : Type) [CommRing k] (n : ℕ)
    (β : List (Fin (n - 1) × Bool)) :
    (rouquierHM k n β).HomotopyEquivalent
      ((rouquierComplex k n β).shift (β.map fun x => if x.2 then (1 : ℤ) else -1).sum
        (-(β.map fun x => if x.2 then (1 : ℤ) else -1).sum)) :=
  (rouquierHM_htpyEquiv_shift_rouquierEH k n β).homotopyEquivalent

/-- The shift is needed: for the crossing `σ_1` on two strands the Rouquier complex is not
homotopy equivalent to the complex `Soergel.rouquierHM`, whose triply graded homology has rank
one in the tridegree `Q^0 A^0 T^0`, where that of the Rouquier complex vanishes. -/
theorem not_homotopyEquivalent_rouquierComplex_rouquierHM (k : Type) [CommRing k]
    [Nontrivial k] :
    Module.finrank k (HHH (rouquierHM k 2 [(0, true)]) 0 0 0) = 1 ∧
      Module.finrank k (HHH (rouquierComplex k 2 [(0, true)]) 0 0 0) = 0 ∧
      ¬ (rouquierComplex k 2 [(0, true)]).HomotopyEquivalent (rouquierHM k 2 [(0, true)]) := by
  have h1 : Module.finrank k (HHH (rouquierHM k 2 [(0, true)]) 0 0 0) = 1 := by
    rw [Crossing.finrank_HHH_rouquierHM_crossing k 0 0 0]
    norm_num
  have h0 : Module.finrank k (HHH (rouquierComplex k 2 [(0, true)]) 0 0 0) = 0 := by
    rw [show rouquierComplex k 2 [(0, true)] = rouquierEH k 2 [(0, true)] from rfl,
      Crossing.finrank_HHH_rouquierEH_crossing k 0 0 0]
    norm_num
  refine ⟨h1, h0, fun h => ?_⟩
  have h2 := h.finrank_HHH_eq 0 0 0
  rw [h1, h0] at h2
  exact absurd h2 (by norm_num)

/-! ### Concatenation, boundedness and the relations of the braid group -/

/-- The Rouquier complex of a concatenation of two words is the tensor product of their Rouquier
complexes, up to homotopy equivalence: `F(β β') = F(β) F(β')`. -/
theorem rouquierComplex_append_homotopyEquivalent (k : Type) [CommRing k] (n : ℕ)
    (β β' : List (Fin (n - 1) × Bool)) :
    (rouquierComplex k n (β ++ β')).HomotopyEquivalent
      ((rouquierComplex k n β).tensor (rouquierComplex k n β')) :=
  RouquierSanity.rouquierEH_append_homotopyEquivalent β β'

/-- The Rouquier complex of a word is bounded: it vanishes in homological degrees above the
number of generators in the word and below minus the number of inverses of generators. -/
theorem rouquierComplex_piece_eq_bot (k : Type) [CommRing k] (n : ℕ)
    (β : List (Fin (n - 1) × Bool)) (a b : ℤ)
    (hb : ((β.countP fun x => x.2 : ℕ) : ℤ) < b ∨ b < -((β.countP fun x => !x.2 : ℕ) : ℤ)) :
    (rouquierComplex k n β).piece a b = ⊥ := by
  rcases hb with hb | hb
  · exact RouquierSanity.rouquierEH_piece_eq_bot_of_lt β a b hb
  · exact RouquierSanity.rouquierEH_piece_eq_bot_of_gt β a b hb

/-- Rouquier's theorem: two words that represent the same element of the braid group have
homotopy equivalent Rouquier complexes. -/
theorem rouquierComplex_homotopyEquivalent_of_mk_eq (k : Type) [CommRing k] (n : ℕ)
    (β β' : List (Fin (n - 1) × Bool))
    (h : Braid.BraidGroup.mk n (FreeGroup.mk β) = Braid.BraidGroup.mk n (FreeGroup.mk β')) :
    (rouquierComplex k n β).HomotopyEquivalent (rouquierComplex k n β') :=
  homotopyEquivalent_rouquierEH_of_mk_eq k n β β' h

/-- A generator cancels against its inverse: the Rouquier complex of the word `σ_i σ_i⁻¹` is
homotopy equivalent to the polynomial ring. -/
theorem rouquierComplex_true_false_homotopyEquivalent (k : Type) [CommRing k] (n : ℕ)
    (i : Fin (n - 1)) :
    (rouquierComplex k n [(i, true), (i, false)]).HomotopyEquivalent (regular k n) :=
  RouquierSanity.rouquierEH_true_false_homotopyEquivalent i

/-! ### Triply graded homology on two strands -/

/-- The triply graded homology of the Rouquier complexes of the two crossings on two strands:
for `σ_1` it has rank one in homological degree one, Hochschild degrees zero and one and the odd
internal degrees `a ≥ -1 - 2 j`; for `σ_1⁻¹` it has rank one in homological degree zero,
Hochschild degrees one and two and the odd internal degrees `a ≥ -1 - 2 j`; both vanish in all
other tridegrees. -/
theorem finrank_HHH_rouquierComplex_crossing (k : Type) [CommRing k] [Nontrivial k]
    (a j b : ℤ) :
    Module.finrank k (HHH (rouquierComplex k 2 [(0, true)]) a j b) =
        (if b = 1 ∧ (j = 0 ∨ j = 1) ∧ 0 ≤ a + 1 + 2 * j ∧ Odd a then 1 else 0) ∧
      Module.finrank k (HHH (rouquierComplex k 2 [(0, false)]) a j b) =
        (if b = 0 ∧ (j = 1 ∨ j = 2) ∧ 0 ≤ a + 1 + 2 * j ∧ Odd a then 1 else 0) :=
  ⟨Crossing.finrank_HHH_rouquierEH_crossing k a j b,
    Crossing.finrank_HHH_rouquierEH_inverse_crossing k a j b⟩

/-- The Rouquier complexes of a generator and of its inverse are not homotopy equivalent, and
neither is homotopy equivalent to the polynomial ring: the triply graded homologies differ in
the tridegrees `Q⁻¹ T`, `Q⁻³ A` and `1`. -/
theorem not_homotopyEquivalent_rouquierComplex_crossing (k : Type) [CommRing k] [Nontrivial k] :
    ¬ (rouquierComplex k 2 [(0, true)]).HomotopyEquivalent (rouquierComplex k 2 [(0, false)]) ∧
      ¬ (rouquierComplex k 2 [(0, true)]).HomotopyEquivalent (regular k 2) ∧
      ¬ (rouquierComplex k 2 [(0, false)]).HomotopyEquivalent (regular k 2) := by
  refine ⟨fun h => ?_, fun h => ?_, fun h => ?_⟩
  · have h0 := h.finrank_HHH_eq (-1) 0 1
    rw [(finrank_HHH_rouquierComplex_crossing k (-1) 0 1).1,
      (finrank_HHH_rouquierComplex_crossing k (-1) 0 1).2] at h0
    norm_num at h0
  · have h0 := h.finrank_HHH_eq 0 0 0
    rw [(finrank_HHH_rouquierComplex_crossing k 0 0 0).1, HHH.finrank_regular_eq] at h0
    norm_num [Nat.multichoose] at h0
  · have h0 := h.finrank_HHH_eq 0 0 0
    rw [(finrank_HHH_rouquierComplex_crossing k 0 0 0).2, HHH.finrank_regular_eq] at h0
    norm_num [Nat.multichoose] at h0

/-- The full twist on two strands: for every braid word `β` of `σ_1²`, whose closure is the Hopf
link, the triply graded homology of the Rouquier complex over the rationals sits in the
homological degrees `0` and `2`, with the ranks of `t (1 + a) / (1 - q)` in degree `2` and of
`q (1 + a)² / (1 - q)² + a (1 + a) / (1 - q)` in degree `0`, in the variables `q = Q²`,
`a = A Q⁻²`, `t = T² Q⁻²`. -/
theorem finrank_HHH_rouquierComplex_fullTwist_two (β : List (Fin (2 - 1) × Bool))
    (hβ : Braid.BraidGroup.mk 2 (FreeGroup.mk β) = Braid.garside 2 ^ 2) (i j b : ℤ) :
    Module.finrank ℚ (HHH (rouquierComplex ℚ 2 β) i j b) =
      if b = 2 then
        if (j = 0 ∨ j = 1) ∧ 0 ≤ i + 2 + 2 * j ∧ Even i then 1 else 0
      else if b = 0 then
        (if 0 ≤ j ∧ 0 ≤ i - 2 + 2 * j ∧ Even i then
          Nat.choose 2 j.toNat * Nat.multichoose 2 ((i - 2 + 2 * j) / 2).toNat else 0) +
          if (j = 1 ∨ j = 2) ∧ 0 ≤ i + 2 * j ∧ Even i then 1 else 0
      else 0 :=
  RouquierSanity.finrank_HHH_rouquierEH_fullTwist_two β hβ i j b

end Soergel
