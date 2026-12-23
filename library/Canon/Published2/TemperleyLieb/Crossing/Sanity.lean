import Canon.Published2.TemperleyLieb.Crossing
import Canon.TemperleyLieb.Encircle.Sanity
import Canon.TemperleyLieb.Presented.Sanity
import Canon.Lemmas.TemperleyLieb.MarkovProperty
import Canon.Skein.Braid.Representation

/-!
# Tests for the crossing in the Temperley–Lieb algebra

Values: the coefficients of the two diagrams; a crossing next to an arc; the Markov trace of the
crossing of two strands, which is the Kauffman bracket of a circle with one kink; for `A = 2` over
the rational numbers a crossing is not its own inverse.
Properties: the three Reidemeister relations; the crossings are the images of the generators of the
braid group under the official representation `TemperleyLieb.braidRep`.
-/

namespace Published2.TemperleyLiebCrossingSanity

open Published2.TemperleyLieb TemperleyLiebB

universe u

variable {k : Type u} [CommRing k] (A : kˣ) {n : ℕ}

/-- The crossing is `A` times the unit plus `A⁻¹` times the generator. -/
theorem crossing_eq (i : ℕ) (h : i + 1 < n) :
    crossing A i h = (A : k) • (1 : TL k (bracketLoop A) n) +
      ((A⁻¹ : kˣ) : k) • TL.gen k (bracketLoop A) i h :=
  rfl

/-- The first Reidemeister relation: a crossing next to an arc that joins its strands is the arc
times `-A⁻³`. -/
theorem crossing_mul_gen (i : ℕ) (h : i + 1 < n) :
    crossing A i h * TL.gen k (bracketLoop A) i h =
      (-((A⁻¹ : kˣ) : k) ^ 3) • TL.gen k (bracketLoop A) i h :=
  EncircleSanity.bracketCrossing_mul_gen A i h

/-- The second Reidemeister relation: the crossing resolved in the other way is the inverse. -/
theorem crossing_mul_inverse (i : ℕ) (h : i + 1 < n) :
    crossing A i h * (((A⁻¹ : kˣ) : k) • (1 : TL k (bracketLoop A) n) +
      (A : k) • TL.gen k (bracketLoop A) i h) = 1 :=
  EncircleSanity.bracketCrossing_mul_mirror A i h

/-- The third Reidemeister relation. -/
theorem crossing_braid (i : ℕ) (h : i + 2 < n) :
    crossing A i (Nat.lt_of_succ_lt h) * crossing A (i + 1) h *
        crossing A i (Nat.lt_of_succ_lt h) =
      crossing A (i + 1) h * crossing A i (Nat.lt_of_succ_lt h) * crossing A (i + 1) h :=
  EncircleSanity.bracketCrossing_braid A i h

/-- Crossings of disjoint pairs of strands commute. -/
theorem crossing_comm (i j : ℕ) (hj : j + 1 < n) (hij : i + 1 < j) :
    crossing A i (by omega) * crossing A j hj = crossing A j hj * crossing A i (by omega) := by
  have h : Commute (TL.gen k (bracketLoop A) i (by omega)) (TL.gen k (bracketLoop A) j hj) :=
    TL.gen_mul_gen_comm i j hj hij
  exact (((Commute.one_left _).smul_left _).add_left (((Commute.one_right _).smul_right _).add_right
    (h.smul_right _) |>.smul_left _)).eq

/-- **The crossings are the images of the generators of the braid group**: the Temperley–Lieb
representation of the braid group, composed with the isomorphism from the presented algebra to the
algebra of diagrams, sends each generator to the crossing at its place. -/
theorem exists_braidRep_eq_crossing (n : ℕ) :
    ∃ φ : _root_.TemperleyLieb k (bracketLoop A) n ≃ₐ[k] TL k (bracketLoop A) n,
      (∀ i : Fin (n - 1), φ (_root_.TemperleyLieb.e k (bracketLoop A) n i) =
        TL.gen k (bracketLoop A) i (Nat.add_lt_of_lt_sub i.2)) ∧
      ∀ i : Fin (n - 1), φ (_root_.TemperleyLieb.braidRep n A (BraidGroup.sigma i)).val =
        crossing A i (Nat.add_lt_of_lt_sub i.2) := by
  obtain ⟨f, hf⟩ := PresentedSanity.exists_algEquiv_diagram k (bracketLoop A) n
  obtain ⟨g, hg⟩ := PresentedSanity.exists_algEquiv_temperleyLieb k (bracketLoop A) n
  have h : ∀ i : Fin (n - 1), (g.symm.trans f) (_root_.TemperleyLieb.e k (bracketLoop A) n i) =
      TL.gen k (bracketLoop A) i (Nat.add_lt_of_lt_sub i.2) := fun i => by
    rw [AlgEquiv.trans_apply, ← hg, AlgEquiv.symm_apply_apply, hf]
  refine ⟨g.symm.trans f, h, fun i => ?_⟩
  have hσ : _root_.TemperleyLieb.braidRep n A (BraidGroup.sigma i) =
      _root_.TemperleyLieb.braidGenerator n A i := PresentedGroup.toGroup.of _
  have hv : (_root_.TemperleyLieb.braidGenerator n A i).val =
      ((A : k) • (1 : _root_.TemperleyLieb k (bracketLoop A) n) +
        ((A⁻¹ : kˣ) : k) • _root_.TemperleyLieb.e k (bracketLoop A) n i :) := rfl
  rw [hσ, hv, map_add, map_smul, map_smul, map_one, h]
  rfl

/-- The trace closure of the crossing of two strands is a circle with one kink, and its Kauffman
bracket is `-A³` times the value of a circle. -/
theorem markovTrace_crossing :
    markovTrace k (bracketLoop A) 2 (crossing A 0 (by decide)) = -(A : k) ^ 3 * bracketLoop A := by
  have h := markovTrace_addStrand_mul_gen (δ := bracketLoop A) 0 (1 : TL k (bracketLoop A) 1)
  rw [TL.addStrand_one, one_mul, markovTrace_one] at h
  have hA : (A : k) * ((A⁻¹ : kˣ) : k) = 1 := A.mul_inv
  have hδ : bracketLoop A = -(A : k) ^ 2 - ((A⁻¹ : kˣ) : k) ^ 2 := rfl
  rw [crossing_eq, map_add, map_smul, map_smul, markovTrace_one, h, pow_one, smul_eq_mul,
    smul_eq_mul]
  linear_combination (A : k) * bracketLoop A * hδ - ((A⁻¹ : kˣ) : k) * bracketLoop A * hA

/-- For `A = 2` over the rational numbers a crossing is not its own inverse. -/
theorem crossing_mul_crossing_ne :
    crossing (Units.mk0 (2 : ℚ) two_ne_zero) (n := 2) 0 (by decide) *
      crossing (Units.mk0 (2 : ℚ) two_ne_zero) 0 (by decide) ≠ 1 := by
  intro h
  have h1 := congrArg (TL.eps ℚ _ 2) h
  rw [TL.eps_mul, crossing, EncircleSanity.eps_bracketCrossing, TL.eps_one, Units.val_mk0] at h1
  norm_num at h1

end Published2.TemperleyLiebCrossingSanity
