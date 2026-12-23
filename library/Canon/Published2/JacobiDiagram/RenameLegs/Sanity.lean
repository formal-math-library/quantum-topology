import Canon.Published2.JacobiDiagram.RenameLegs
import Canon.Published2.JacobiDiagram.PermuteLegs
import Canon.FiniteTypeFoundations.JacobiCategory.DisjointUnion
import Canon.Lemmas.Jacobi.EpsilonWeight
import Canon.Lemmas.Jacobi.Vogel

/-!
# Tests for the renaming of legs and for antisymmetric diagrams

The renamed graph, the laws of an action, the coloured diagrams, the tripod, the strut, and Vogel's
`Λ`.
-/

namespace Published2.JacobiDiagram.RenameLegsSanity

open Jacobi Equiv

variable {R : Type*} [CommRing R] {L M N : Type*} [DecidableEq L] [DecidableEq M] [DecidableEq N]

/-- The class of a graph goes to the class of the graph with renamed legs. -/
theorem renameLegs_cls {V : Type*} [Fintype V] (e : L ≃ M) (D : Diagram V L) :
    renameLegs R e (D.cls R) = (D.relabelLegs e).cls R :=
  Space.relabelLegs_cls R e D

omit [DecidableEq L] [DecidableEq M] in
/-- In the renamed graph the edge of the leg `l` ends at the leg `e l`. -/
theorem pair_relabelLegs {V : Type*} (e : L ≃ M) (D : Diagram V L) {p : V × Fin 3} {l : L}
    (h : D.pair (Sum.inl p) = Sum.inr l) :
    (D.relabelLegs e).pair (Sum.inl p) = Sum.inr (e l) := by
  rw [Diagram.relabelLegs_pair_inl, h]
  rfl

/-- Renaming twice is renaming along the composite. -/
theorem renameLegs_renameLegs (e : L ≃ M) (f : M ≃ N) (x : Space R L) :
    renameLegs R f (renameLegs R e x) = renameLegs R (e.trans f) x :=
  Space.relabelLegs_relabelLegs e f x

/-- When the legs have colours instead of names, renaming the legs changes nothing. -/
theorem ofSpace_renameLegs {k : Type} [CommRing k] {C L M : Type} [Fintype L] [DecidableEq L]
    [Fintype M] [DecidableEq M] (e : L ≃ M) (c : M → C) (x : Space k L) :
    FiniteTypeFoundations.DiagramSpace.ofSpace k c (renameLegs k e x) =
      FiniteTypeFoundations.DiagramSpace.ofSpace k (c ∘ e) x :=
  FiniteTypeFoundations.DiagramSpace.ofSpace_relabelLegs e c x

/-- On the connected diagrams the permutations of the legs act by renaming. -/
theorem coe_permuteLegs (σ : Perm L) (x : connSubmodule R L) :
    (permuteLegs R L σ x : Space R L) = renameLegs R σ x := rfl

/-- The elements of Vogel's `Λ` are the antisymmetric combinations of connected diagrams with three
legs. -/
theorem mem_lambda_iff (x : Space ℚ (Fin 3)) :
    x ∈ Lambda ↔ x ∈ connSubmodule ℚ (Fin 3) ∧ IsAntisymmetric x := Iff.rfl

/-- The tripod is antisymmetric. -/
theorem isAntisymmetric_tripod : IsAntisymmetric (Diagram.tripod.cls ℚ) :=
  Diagram.tripod_cls_mem_lambda.2

/-- Exchanging two legs of the tripod changes the sign of its class. -/
theorem renameLegs_swap_tripod :
    renameLegs ℚ (swap 0 1) (Diagram.tripod.cls ℚ) = -Diagram.tripod.cls ℚ := by
  rw [isAntisymmetric_tripod, Perm.sign_swap (by decide), Units.neg_smul, one_smul]

/-- The strut: two legs joined by an edge. -/
def strut : Diagram (Fin 0) (Fin 2) where
  pair := swap (Sum.inr 0) (Sum.inr 1)
  pair_pair := by decide
  pair_ne := by decide

/-- The strut is not antisymmetric: exchanging its legs changes nothing. -/
theorem not_isAntisymmetric_strut : ¬ IsAntisymmetric (strut.cls ℚ) := by
  intro h
  have h1 : renameLegs ℚ (swap 0 1) (strut.cls ℚ) = strut.cls ℚ := by
    rw [renameLegs_cls]
    exact congrArg (Diagram.cls ℚ) (Diagram.ext (by decide))
  have h2 := h (swap 0 1)
  rw [h1, Perm.sign_swap (by decide), Units.neg_smul, one_smul] at h2
  have h3 := congrArg (Space.epsilonWeight ℚ ![0, 0]) h2
  have h4 : strut.stateSum epsilonInt ![0, 0] = 1 := by decide
  rw [map_neg, Space.epsilonWeight_cls, h4] at h3
  norm_num at h3

end Published2.JacobiDiagram.RenameLegsSanity
