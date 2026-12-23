import Canon.Published3.LinkPoly.RegularIsotopyInvariant
import Canon.LinkPoly.KauffmanRelations
import Canon.LinkPoly.Kauffman
import Canon.Lemmas.LinkPoly.KauffmanWitness
import Canon.Lemmas.LinkPoly.NormalisedBracket

/-!
# Tests for the invariants of regular isotopy

* The normalised Kauffman bracket is one, with the curl factor `-A ^ 3`; so is every function with
  Kauffman's relations, which are this notion together with the skein relation.
* For the factor `1` they are the functions invariant under all Reidemeister moves.
* A constant function other than zero is one for the factor `1` alone; the number of crossings is
  none.
* The value on a diagram with a curl, and on one with two opposite curls.
-/

namespace Published3.RegularIsotopyInvariantTest

open Diagram LinkPoly KauffmanWitness

variable {R : Type*} [CommRing R] {a : Rˣ} {z : R} {f : PD → R}

/-- Kauffman's relations of regular isotopy are this notion together with the skein relation. -/
theorem satisfiesKauffmanRelations_iff :
    SatisfiesKauffmanRelations a z f ↔ IsRegularIsotopyInvariant a f ∧
      ∀ Dp Dm D0 Di : PD, PD.IsKauffmanQuadruple Dp Dm D0 Di → f Dp + f Dm = z * (f D0 + f Di) :=
  ⟨fun h => ⟨⟨fun D D' => h.1 D D' D.planar.out D'.planar.out,
      fun D D' => h.2.1 D D' D.planar.out D'.planar.out,
      fun D D' => h.2.2.1 D D' D.planar.out D'.planar.out⟩,
    fun Dp Dm D0 Di => h.2.2.2 Dp Dm D0 Di Dp.planar.out Dm.planar.out D0.planar.out
      Di.planar.out⟩,
    fun h => ⟨fun D D' _ _ => h.1.1 D D', fun D D' _ _ => h.1.2.1 D D',
      fun D D' _ _ => h.1.2.2 D D', fun Dp Dm D0 Di _ _ _ _ => h.2 Dp Dm D0 Di⟩⟩

/-- Kauffman's two-variable invariant of unoriented diagrams is an example. -/
theorem of_isKauffmanLambda (h : IsKauffmanLambda a z f) : IsRegularIsotopyInvariant a f :=
  (satisfiesKauffmanRelations_iff.1 ⟨h.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2⟩).1

/-- So is its Dubrovnik form. -/
theorem of_isDubrovnik (h : IsDubrovnik a z f) : IsRegularIsotopyInvariant a f :=
  ⟨fun D D' => h.1 D D' D.planar.out D'.planar.out,
    fun D D' => h.2.2.2.1 D D' D.planar.out D'.planar.out,
    fun D D' => h.2.2.2.2.1 D D' D.planar.out D'.planar.out⟩

/-- The Kauffman bracket with the value `1` on a circle is an example, with the factor `-A³`. -/
theorem normBracket {R : Type} [CommRing R] (A : Rˣ) :
    IsRegularIsotopyInvariant (-A ^ 3) (LinkPoly.normBracket A) :=
  ⟨fun _ _ h => normBracket_eq_of_moves A h,
    fun _ _ h => (normBracket_of_addsCurl_true A h).trans
      (by rw [Units.val_neg, Units.val_pow_eq_pow_val]),
    fun _ _ h => (normBracket_of_addsCurl_false A h).trans (by rw [val_inv_neg_pow_three])⟩

/-- For the factor `1` these are the functions invariant under all Reidemeister moves. -/
theorem factor_one_iff : IsRegularIsotopyInvariant (1 : Rˣ) f ↔
    ∀ D D' : PD, D.Iso D' ∨ D.IsReidemeisterMove D' → f D = f D' := by
  constructor
  · rintro ⟨h1, h2, h3⟩ D D' (h | (⟨b, h⟩ | ⟨b, h⟩) | h | h)
    · exact h1 D D' (.inl h)
    · cases b
      · simpa using (h3 D D' h).symm
      · simpa using (h2 D D' h).symm
    · cases b
      · simpa using h3 D' D h
      · simpa using h2 D' D h
    · exact h1 D D' (.inr (.inl h))
    · exact h1 D D' (.inr (.inr h))
  · refine fun h => ⟨fun D D' h' => h D D' ?_, fun D D' h' => ?_, fun D D' h' => ?_⟩
    · rcases h' with h' | h' | h'
      exacts [.inl h', .inr (.inr (.inl h')), .inr (.inr (.inr h'))]
    · rw [Units.val_one, one_mul, h D D' (.inr (.inl (.inl ⟨_, h'⟩)))]
    · rw [inv_one, Units.val_one, one_mul, h D D' (.inr (.inl (.inl ⟨_, h'⟩)))]

/-- The diagram of the unknot with one positive curl has `a` times the value of the circle. -/
theorem apply_kink (h : IsRegularIsotopyInvariant a f) : f kink = a * f unknot :=
  h.2.1 unknot kink addsCurl_unknot_kink

/-- The diagram of the unknot with one negative curl has `a⁻¹` times the value of the circle. -/
theorem apply_kinkNeg (h : IsRegularIsotopyInvariant a f) :
    f kinkNeg = (a⁻¹ : Rˣ) * f unknot :=
  h.2.2 unknot kinkNeg addsCurl_unknot_kinkNeg

/-- The constant function with the value `1` has the curl factor `1` and no other. -/
theorem const_one_iff : IsRegularIsotopyInvariant a (fun _ => (1 : R)) ↔ a = 1 := by
  refine ⟨fun h => Units.ext ?_, fun h => ?_⟩
  · simpa using (apply_kink h).symm
  · rw [h, factor_one_iff]
    exact fun _ _ _ => rfl

/-- The number of crossings is no such invariant, whatever the factor: a curl adds a crossing to
the circle, which has none. -/
theorem not_numCrossings (a : ℤˣ) :
    ¬ IsRegularIsotopyInvariant a (fun D => (D.numCrossings : ℤ)) := by
  intro h
  have h1 := apply_kink h
  simp [kink, unknot, unlink] at h1

/-- Products of invariants are invariants, with the product of the factors. -/
theorem mul {b : Rˣ} {g : PD → R} (hf : IsRegularIsotopyInvariant a f)
    (hg : IsRegularIsotopyInvariant b g) :
    IsRegularIsotopyInvariant (a * b) (fun D => f D * g D) := by
  refine ⟨fun D D' h => ?_, fun D D' h => ?_, fun D D' h => ?_⟩
  · dsimp only
    rw [hf.1 D D' h, hg.1 D D' h]
  · dsimp only
    rw [hf.2.1 D D' h, hg.2.1 D D' h, Units.val_mul, mul_mul_mul_comm]
  · dsimp only
    rw [hf.2.2 D D' h, hg.2.2 D D' h, mul_inv, Units.val_mul, mul_mul_mul_comm]

end Published3.RegularIsotopyInvariantTest
