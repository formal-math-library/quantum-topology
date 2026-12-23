/-
Tests for the modules of primitive Vassiliev invariants.
-/
import Canon.Vassiliev.PrimitiveInvariants
import Canon.Vassiliev.Symbol.Sanity
import Canon.Lemmas.Knot.ConnectedSumExistence
import Canon.Lemmas.Vassiliev.DegreeTwoAdditive

/-!
# Tests for primitive Vassiliev invariants

* A primitive invariant vanishes on the trivial knot, lies in `V_n`, and stays primitive when the
  bound on the order grows; there is none but zero of order at most one.
* An example of order two: the coefficient of the diagram of two crossing chords in the normalised
  Kontsevich integral, which is `1` on the left trefoil.
* What fails: the constant `1` is not primitive, and neither is the square of that invariant,
  although both are Vassiliev invariants.
-/

noncomputable section

open scoped Manifold

namespace Vassiliev

namespace PrimitiveInvariantsSanity

open Knot ChordDiagram

/-- A primitive invariant vanishes on the trivial knot. -/
theorem apply_unknot_eq_zero {R : Type*} [CommRing R] {n : ℕ}
    {v : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1 → R}
    (hv : v ∈ primitiveInvariantsOfOrderLE R n) : v unknot = 0 := by
  have h := hv.2 _ _ _ (isConnectedSum_unknot_right unknot)
  simpa using h

/-- Primitive invariants of order at most `n` lie in `V_n`. -/
theorem primitiveInvariantsOfOrderLE_le (R : Type*) [CommRing R] (n : ℕ) :
    primitiveInvariantsOfOrderLE R n ≤ invariantsOfOrderLE R 1 n :=
  fun _ hv => hv.1

/-- The modules of primitive invariants increase with the bound on the order, and a member of
`V_m` that is primitive of some higher order is primitive of order at most `m`. -/
theorem primitiveInvariantsOfOrderLE_eq_inf (R : Type*) [CommRing R] {m n : ℕ} (h : m ≤ n) :
    primitiveInvariantsOfOrderLE R m
      = primitiveInvariantsOfOrderLE R n ⊓ invariantsOfOrderLE R 1 m := by
  ext v
  exact ⟨fun hv => ⟨⟨Sanity.invariantsOfOrderLE_mono h hv.1, hv.2⟩, hv.1⟩,
    fun hv => ⟨hv.2, hv.1.2⟩⟩

/-- The only primitive invariant of order at most one is zero. -/
theorem primitiveInvariantsOfOrderLE_one (R : Type*) [CommRing R] :
    primitiveInvariantsOfOrderLE R 1 = ⊥ := by
  refine (Submodule.eq_bot_iff _).2 fun v hv => ?_
  have h1 : v ∈ invariantsOfOrderLE R 1 1 := hv.1
  rw [Sanity.invariantsOfOrderLE_one_eq_zero] at h1
  obtain ⟨c, rfl⟩ := (Sanity.mem_invariantsOfOrderLE_zero_iff v).1 h1
  have hc : c = 0 := apply_unknot_eq_zero hv
  subst hc
  rfl

/-- The constant invariant `1` is of order zero and is not primitive. -/
theorem one_not_mem_primitiveInvariantsOfOrderLE (n : ℕ) :
    (fun _ => (1 : ℚ)) ∉ primitiveInvariantsOfOrderLE ℚ n :=
  fun h => one_ne_zero (apply_unknot_eq_zero (v := fun _ => (1 : ℚ)) h)

/-- An example: the coefficient of the diagram of two crossing chords in the normalised
Kontsevich integral is a primitive invariant of order at most two with the value `1` on the left
trefoil. -/
theorem exists_mem_primitiveInvariantsOfOrderLE_two :
    ∃ v ∈ primitiveInvariantsOfOrderLE ℂ 2, v leftTrefoil = 1 := by
  obtain ⟨v, hv, hadd, h1⟩ := exists_mem_invariantsOfOrderLE_two_additive
  exact ⟨v, ⟨hv, hadd⟩, h1⟩

/-- The square of a primitive invariant with the value `1` on the left trefoil is a Vassiliev
invariant and is not primitive: on the sum of two trefoils it is `4`, not `2`. -/
theorem exists_sq_not_mem_primitiveInvariantsOfOrderLE :
    ∃ v ∈ invariantsOfOrderLE ℂ 1 4, v unknot = 0 ∧ v ∉ primitiveInvariantsOfOrderLE ℂ 4 := by
  obtain ⟨v, hv, h1⟩ := exists_mem_primitiveInvariantsOfOrderLE_two
  refine ⟨v * v, Sanity.mul_mem_invariantsOfOrderLE hv.1 hv.1,
    by simp [apply_unknot_eq_zero hv], fun h => ?_⟩
  obtain ⟨K, hK⟩ := exists_isConnectedSum leftTrefoil leftTrefoil
  have h2 := h.2 _ _ _ hK
  simp only [Pi.mul_apply, hv.2 _ _ _ hK, h1] at h2
  norm_num at h2

end PrimitiveInvariantsSanity

end Vassiliev

end
