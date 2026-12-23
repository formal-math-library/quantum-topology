/-
Tests for the embedding of the quantum torus of `Z_2` in `D_2 ⊗ D_2`.
-/
import Canon.QuantumGroup.ClusterRealisation.HalfTwist.Inclusion

/-!
# Tests: the images of a glued and of an unglued variable
-/

namespace QuantumGroup.ClusterRealisation.Inclusion.Sanity

open Cluster Skein

/-- The vertices of one `D_2`-quiver in the numbering of its figure, counted from `0`. -/
def discTwo : Fin 10 → DiscVertex 2 :=
  ![⟨false, .of 0 2 1 (by decide), by decide⟩, ⟨false, .of 1 2 0 (by decide), by decide⟩,
    ⟨true, .of 0 1 2 (by decide), by decide⟩, ⟨false, .of 0 1 2 (by decide), by decide⟩,
    ⟨false, .of 1 1 1 (by decide), by decide⟩, ⟨false, .of 2 1 0 (by decide), by decide⟩,
    ⟨true, .of 1 1 1 (by decide), by decide⟩, ⟨true, .of 0 2 1 (by decide), by decide⟩,
    ⟨true, .of 1 2 0 (by decide), by decide⟩, ⟨true, .of 2 1 0 (by decide), by decide⟩]

/-- The vertices of the `Z_2`-quiver by the numbers `1, …, 18` of its figure, counted from `0`. -/
def zVertex : Fin 18 → TwiceVertex 2 :=
  ![amalgMap 2 (.inl (discTwo 0)), amalgMap 2 (.inl (discTwo 1)), amalgMap 2 (.inl (discTwo 2)),
    amalgMap 2 (.inr (discTwo 1)), amalgMap 2 (.inr (discTwo 2)), amalgMap 2 (.inl (discTwo 3)),
    amalgMap 2 (.inl (discTwo 4)), amalgMap 2 (.inl (discTwo 5)), amalgMap 2 (.inl (discTwo 6)),
    amalgMap 2 (.inl (discTwo 7)), amalgMap 2 (.inr (discTwo 4)), amalgMap 2 (.inr (discTwo 5)),
    amalgMap 2 (.inr (discTwo 6)), amalgMap 2 (.inr (discTwo 7)), amalgMap 2 (.inl (discTwo 8)),
    amalgMap 2 (.inl (discTwo 9)), amalgMap 2 (.inr (discTwo 8)), amalgMap 2 (.inr (discTwo 9))]

variable {k : Type*} [Field k] (v : kˣ)

/-- The inclusion sends a glued variable to the product of the two frozen variables and any
other variable to itself in its factor. -/
theorem inclusion_values :
    inclusion v 2 (TwiceTorus.monomial v (Pi.single (zVertex 2) 1)) =
        QuantumTorus.e v _ (Pi.single (Sum.inl (discTwo 2)) 1) *
          QuantumTorus.e v _ (Pi.single (Sum.inr (discTwo 0)) 1) ∧
      inclusion v 2 (TwiceTorus.monomial v (Pi.single (zVertex 3) 1)) =
        (QuantumTorus.e v _ (Pi.single (Sum.inr (discTwo 1)) 1) : DoubleTorus k v 2) := by
  have h : quiverForm (doubleMatrix 2) (Pi.single (Sum.inl (discTwo 2)) 1)
      (Pi.single (Sum.inr (discTwo 0)) 1) = 0 := by decide +kernel
  refine ⟨?_, ?_⟩
  · refine (QuantumTorus.map_e (exponentPullback 2) _ _).trans ?_
    rw [QuantumTorus.e_mul_e, h, zpow_zero, Units.val_one, one_smul]
    congr 1
    decide +kernel
  · refine (QuantumTorus.map_e (exponentPullback 2) _ _).trans ?_
    congr 1
    decide +kernel

/-- An unglued variable of the left disc goes to itself in the left factor. -/
theorem inclusion_left :
    inclusion v 2 (TwiceTorus.monomial v (Pi.single (zVertex 1) 1)) =
      (QuantumTorus.e v _ (Pi.single (Sum.inl (discTwo 1)) 1) : DoubleTorus k v 2) := by
  refine (QuantumTorus.map_e (exponentPullback 2) _ _).trans ?_
  congr 1
  decide +kernel

/-- The inclusion is an embedding. -/
theorem inclusion_injective (n : ℕ) : Function.Injective (inclusion v n) := by
  have hs : Function.Surjective (amalgMap n) := by
    rintro ⟨a | a, ha⟩
    · exact ⟨.inl a, rfl⟩
    · exact ⟨.inr a, by simp only [amalgMap]; exact dif_neg ha⟩
  have hi := (QuantumTorus.linearIndependent_e (q := v) (ω := quiverForm (doubleMatrix n))).comp
    (exponentPullback n) hs.injective_comp_right
  rw [show QuantumTorus.e v (quiverForm (doubleMatrix n)) ∘ exponentPullback n =
    (inclusion v n).toLinearMap ∘ QuantumTorus.basis v (quiverForm (twiceMatrix n)) from
    funext fun a => ((congrArg _ (QuantumTorus.basis_apply a)).trans
      (QuantumTorus.map_e _ _ a)).symm] at hi
  exact LinearMap.injective_of_linearIndependent (QuantumTorus.basis v _).span_eq hi

end QuantumGroup.ClusterRealisation.Inclusion.Sanity
