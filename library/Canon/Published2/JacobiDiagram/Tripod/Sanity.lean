import Canon.Published2.JacobiDiagram.Tripod
import Canon.Jacobi.VogelRing
import Canon.Lemmas.Jacobi.EpsilonWeight

/-!
# Tests for the tripod

The edges of the tripod, its class under the permutations of the legs, all graphs with one
trivalent vertex and three legs at it, and the tripod as the unit of Vogel's `Λ`.
-/

namespace Published2.JacobiDiagram.TripodSanity

open Jacobi Equiv

/-- The tripod is the tripod of the library. -/
theorem tripod_eq : tripod = Diagram.tripod := rfl

/-- The half-edge `i` at the vertex of the tripod is joined to the leg `i`. -/
theorem pair_tripod (i : Fin 3) : tripod.pair (Sum.inl (0, i)) = Sum.inr i := rfl

/-- The leg `i` of the tripod is joined to the half-edge `i` at the vertex. -/
theorem pair_tripod_leg (i : Fin 3) : tripod.pair (Sum.inr i) = Sum.inl (0, i) := rfl

/-- The tripod is connected. -/
theorem tripod_connected : tripod.Connected := Diagram.tripod_connected

/-- The tripod is the only graph with one trivalent vertex whose half-edges are joined, in their
cyclic order, to the legs `0`, `1`, `2`. -/
theorem eq_tripod (D : Diagram (Fin 1) (Fin 3))
    (hD : ∀ i : Fin 3, D.pair (Sum.inl (0, i)) = Sum.inr i) : D = tripod := by
  ext x
  rcases x with ⟨v, i⟩ | l
  · rw [Subsingleton.elim v 0, hD, pair_tripod]
  · rw [pair_tripod_leg, ← hD l, D.pair_pair]

/-- A graph with one trivalent vertex whose half-edges are joined to the three legs by the
permutation `σ` has the class of the tripod, multiplied by the sign of `σ`. -/
theorem cls_eq_sign_smul (R : Type*) [CommRing R] (σ : Perm (Fin 3)) (D : Diagram (Fin 1) (Fin 3))
    (hD : ∀ i : Fin 3, D.pair (Sum.inl (0, i)) = Sum.inr (σ i)) :
    D.cls R = Perm.sign σ • (tripodClass R : Space R (Fin 3)) := by
  have h : D = tripod.relabelLegs σ := by
    ext x
    rcases x with ⟨v, i⟩ | l
    · rw [Subsingleton.elim v 0, hD, Diagram.relabelLegs_pair_inl, pair_tripod]
      rfl
    · obtain ⟨i, rfl⟩ := σ.surjective l
      rw [Diagram.relabelLegs_pair_inr, pair_tripod_leg, ← hD i, D.pair_pair]
      rfl
  rw [h, tripod_eq, Diagram.tripod_relabelLegs, Diagram.cls_conj_slotPerm, Perm.sign_inv,
    Units.smul_def]
  rfl

/-- The graph with the other cyclic order at its vertex has the opposite class. -/
theorem cls_eq_neg (R : Type*) [CommRing R] (D : Diagram (Fin 1) (Fin 3))
    (hD : ∀ i : Fin 3, D.pair (Sum.inl (0, i)) = Sum.inr (-i)) :
    D.cls R = -(tripodClass R : Space R (Fin 3)) := by
  have h := cls_eq_sign_smul R (swap 1 2) D fun i => by rw [hD]; congr 1; revert i; decide
  rwa [Perm.sign_swap (by decide), Units.neg_smul, one_smul] at h

/-- The class of the tripod is not zero. -/
theorem tripodClass_ne_zero (R : Type*) [CommRing R] [Nontrivial R] : tripodClass R ≠ 0 :=
  fun h => cls_tripod_ne_zero R (congrArg Subtype.val h)

/-- The weight system of the cross product on `ℝ³` has the value `1` at the tripod with the
colours `0`, `1`, `2` on its legs. -/
theorem epsilonWeight_tripodClass :
    Space.epsilonWeight ℚ (fun i : Fin 3 => i) (tripodClass ℚ : Space ℚ (Fin 3)) = 1 := by
  refine (Space.epsilonWeight_cls ℚ (fun i : Fin 3 => i) Diagram.tripod).trans ?_
  rw [stateSum_epsilonInt_tripod, epsilonInt_zero_one_two, Int.cast_one]

/-- The class of the tripod is the unit of Vogel's algebra. -/
theorem tripodClass_eq_val_one : (tripodClass ℚ : Space ℚ (Fin 3)) = Lambda.val 1 := rfl

/-- An element of Vogel's algebra whose underlying class is that of the tripod is neutral for the
product. -/
theorem mul_eq_of_val_eq_tripodClass (e : Lambda)
    (he : Lambda.val e = (tripodClass ℚ : Space ℚ (Fin 3))) (x : Lambda) :
    e * x = x ∧ x * e = x := by
  obtain rfl : e = 1 := Lambda.val_injective he
  exact ⟨one_mul x, mul_one x⟩

end Published2.JacobiDiagram.TripodSanity
