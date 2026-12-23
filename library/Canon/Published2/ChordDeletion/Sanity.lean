/-
Tests for the chord deletion operators.
-/
import Canon.Lemmas.Links2.ChordDeletion
import Canon.Published2.ChordDeletion

/-!
# Tests for the chord deletion operators

* The values on a chord diagram, read off from any of its Gauss codes.
* Examples on one circle and on two circles.
* Omitting `m` chords lowers the number of chords by `m`. Omitting no chord is the identity,
  omitting one chord is a derivation on one circle, and the powers of this derivation omit several
  chords.
* The operators are read off from the coproduct, and the deframing projector is a combination of
  them.
-/

namespace Published2.ChordDeletion.Sanity

open ChordDiagram
open scoped TensorProduct

variable (R : Type*) [CommRing R]

/-- The sum of a chord diagram is read off from any of its Gauss codes `w`: it is the sum, over the
sets `J` of letters that miss `m` letters, of the classes of the diagrams in which only the letters
in `J` are kept. -/
theorem deletionSum_of_mk {k : ℕ} (m : ℕ) {w : Fin k → List ℕ} (hw : IsCode w) :
    deletionSum R m (OnCircles.mk w hw) =
      ∑ J ∈ (flat w).toFinset.powerset with ((flat w).toFinset \ J).card = m,
        Space.of R (OnCircles.mk (fun c => (w c).filter (· ∈ J)) (hw.restrict J)) :=
  deletionSum_mk R m hw

/-- The operator is the one that the sums induce: they respect the four-term relations. -/
theorem chordDeletion_eq_deletionSum {k : ℕ} (m : ℕ) (D : OnCircles k) :
    chordDeletion R k m (Space.of R D) = deletionSum R m D :=
  chordDeletion_of R m D

/-- Omitting no chord changes nothing. -/
theorem chordDeletion_zero (k : ℕ) : chordDeletion R k 0 = LinearMap.id := by
  have h := chordDeletion_one_pow R (k := k) 0
  rw [pow_zero, Nat.factorial_zero, one_smul] at h
  exact h.symm

/-- Example. Nothing can be deleted from the diagram without chords. -/
theorem chordDeletion_one : chordDeletion R 1 1 1 = 0 := by
  have h := chordDeletion_one_mul R 1 1
  rw [one_mul, one_mul, mul_one] at h
  exact left_eq_add.1 h

/-- Example. The diagram `Θ` with one chord goes to the diagram without chords. -/
theorem chordDeletion_theta :
    chordDeletion R 1 1 (Space.of R (OnCircles.mk ![[0, 0]] (by decide))) = 1 := by
  have hL : (flat (![[0, 0]] : Fin 1 → List ℕ)).toFinset = {0} := by decide
  have h0 : restrict (![[0, 0]] : Fin 1 → List ℕ) (Finset.erase {0} 0) = fun _ => [] := by decide
  rw [← Space.ofWords_of_isCode R (by decide), chordDeletion_one_ofWords R (by decide), hL,
    Finset.sum_singleton, h0, Space.ofWords_of_isCode R isCode_empty, Space.one_eq_of]

/-- Example. The diagram with two crossing chords goes to `2 Θ` when one chord is omitted, and to
the diagram without chords when both are omitted. -/
theorem chordDeletion_cross :
    chordDeletion R 1 1 (Space.of R (OnCircles.mk ![[0, 1, 0, 1]] (by decide))) =
        2 • Space.of R (OnCircles.mk ![[0, 0]] (by decide)) ∧
      chordDeletion R 1 2 (Space.of R (OnCircles.mk ![[0, 1, 0, 1]] (by decide))) = 1 := by
  have hL : (flat (![[0, 1, 0, 1]] : Fin 1 → List ℕ)).toFinset = {0, 1} := by decide
  constructor
  · have h0 : restrict (![[0, 1, 0, 1]] : Fin 1 → List ℕ) (Finset.erase {0, 1} 0) = ![[1, 1]] := by
      decide
    have h1 : restrict (![[0, 1, 0, 1]] : Fin 1 → List ℕ) (Finset.erase {0, 1} 1) = ![[0, 0]] := by
      decide
    have h : OnCircles.mk (![[1, 1]] : Fin 1 → List ℕ) (by decide) =
        OnCircles.mk ![[0, 0]] (by decide) := by decide
    rw [← Space.ofWords_of_isCode R (by decide), chordDeletion_one_ofWords R (by decide), hL,
      Finset.sum_pair zero_ne_one, h0, h1, Space.ofWords_of_isCode R (by decide),
      Space.ofWords_of_isCode R (by decide), h, two_nsmul]
  · have h0 : restrict (![[0, 1, 0, 1]] : Fin 1 → List ℕ) ∅ = fun _ => [] := by decide
    have h1 : ({J ∈ Finset.powerset {0, 1} | ({0, 1} \ J).card = 2} : Finset (Finset ℕ)) = {∅} := by
      decide
    rw [← Space.ofWords_of_isCode R (by decide), chordDeletion_ofWords R 2 (by decide), hL, h1,
      Finset.sum_singleton, h0, Space.ofWords_of_isCode R isCode_empty, Space.one_eq_of]

/-- Example. On two circles a chord that joins the circles is deleted too. -/
theorem chordDeletion_joining :
    chordDeletion R 2 1 (Space.of R (OnCircles.mk ![[0, 1, 1], [0]] (by decide))) =
      Space.of R (OnCircles.mk ![[0, 0], []] (by decide)) +
        Space.of R (OnCircles.mk ![[0], [0]] (by decide)) := by
  have hL : (flat (![[0, 1, 1], [0]] : Fin 2 → List ℕ)).toFinset = {0, 1} := by decide
  have h0 : restrict (![[0, 1, 1], [0]] : Fin 2 → List ℕ) (Finset.erase {0, 1} 0) =
      ![[1, 1], []] := by decide
  have h1 : restrict (![[0, 1, 1], [0]] : Fin 2 → List ℕ) (Finset.erase {0, 1} 1) =
      ![[0], [0]] := by decide
  have h : OnCircles.mk (![[1, 1], []] : Fin 2 → List ℕ) (by decide) =
      OnCircles.mk ![[0, 0], []] (by decide) := by decide
  rw [← Space.ofWords_of_isCode R (by decide), chordDeletion_one_ofWords R (by decide), hL,
    Finset.sum_pair zero_ne_one, h0, h1, Space.ofWords_of_isCode R (by decide),
    Space.ofWords_of_isCode R (by decide), h]

/-- Property. Omitting `m` chords takes diagrams with `n + m` chords to combinations of diagrams
with `n` chords. -/
theorem chordDeletion_mem_degree {k m n : ℕ} {x : Space R k} (hx : x ∈ Space.degree R k (n + m)) :
    chordDeletion R k m x ∈ Space.degree R k n :=
  ChordDeletion.chordDeletion_mem_degree R hx

/-- Property. On one circle, omitting one chord is a derivation for the product of chord diagrams.
-/
theorem chordDeletion_one_mul (x y : Space R 1) :
    chordDeletion R 1 1 (x * y) = chordDeletion R 1 1 x * y + x * chordDeletion R 1 1 y :=
  ChordDeletion.chordDeletion_one_mul R x y

/-- Property. Omitting one chord `m` times is `m!` times the operator that omits `m` chords. -/
theorem chordDeletion_one_pow (k m : ℕ) :
    chordDeletion R k 1 ^ m = m.factorial • chordDeletion R k m :=
  ChordDeletion.chordDeletion_one_pow R m

/-- Link. The operator is the coproduct of chord diagrams followed by the functional `c` on the
second factor that is `1` on the diagrams with `m` chords and `0` on the others. -/
theorem chordDeletion_eq_comul {k m : ℕ} (c : Space R k →ₗ[R] R)
    (hc : ∀ D : OnCircles k, c (Space.of R D) = if D.order = m then 1 else 0) (x : Space R k) :
    chordDeletion R k m x =
      TensorProduct.rid R (Space R k) (LinearMap.lTensor (Space R k) c (comul R k x)) := by
  obtain rfl : c = Space.orderCount R k m :=
    Space.hom_ext fun D => (hc D).trans (Space.orderCount_of R m D).symm
  rw [chordDeletion_eq]
  rfl

/-- Link. On the diagrams with `n` chords the deframing projector is the sum over `m ≤ n` of
`(-Θ) ^ m` times the operator that omits `m` chords. -/
theorem deframingProjector_eq_sum {n : ℕ} {x : Space R 1} (hx : x ∈ Space.degree R 1 n) :
    deframingProjector R x = ∑ m ∈ Finset.range (n + 1),
      (-Space.of R (OnCircles.mk ![[0, 0]] (by decide))) ^ m * chordDeletion R 1 m x :=
  ChordDeletion.deframingProjector_eq_sum R hx

end Published2.ChordDeletion.Sanity
