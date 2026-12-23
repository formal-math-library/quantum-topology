import Canon.Published2.JacobiDiagram.Degree
import Canon.Jacobi.OpenDiagram.Degree
import Canon.Lemmas.Jacobi.Wheeling.GlueStack
import Canon.Lemmas.Jacobi.Vogel
import Mathlib.GroupTheory.Perm.Cycle.Type

/-!
# Tests for the degree and the closed components of a Jacobi diagram

The degrees of the smallest graphs, additivity, the degrees of open diagrams and of diagrams on a
skeleton, and the graphs without closed component as the graphs of open diagrams.
-/

namespace Published2.JacobiDiagram.DegreeSanity

open Jacobi

variable {V L W M : Type*}

/-- The number of vertices is even: it is twice the degree. -/
theorem two_mul_degree (Γ : Diagram V L) : 2 * degree Γ = Nat.card V + Nat.card L := by
  classical
  let := @Fintype.ofFinite V Γ.finite_vertices
  let := @Fintype.ofFinite L Γ.finite_legs
  have h := Equiv.Perm.two_dvd_card_support (σ := Γ.pair) (by
    ext x : 1
    rw [pow_two, Equiv.Perm.mul_apply, Γ.pair_pair, Equiv.Perm.one_apply])
  have hs : Γ.pair.support = Finset.univ :=
    Finset.eq_univ_of_forall fun x => Equiv.Perm.mem_support.mpr (Γ.pair_ne x)
  rw [hs, Finset.card_univ, Fintype.card_sum, Fintype.card_prod, Fintype.card_fin] at h
  rw [degree, Nat.card_eq_fintype_card, Nat.card_eq_fintype_card]
  omega

/-- The theta graph, which has no univalent vertex, has degree one. -/
theorem degree_theta : degree Diagram.theta = 1 := by
  simp [degree]

/-- The tripod has degree two. -/
theorem degree_tripod : degree Diagram.tripod = 2 := by
  simp [degree]

/-- The degree of a disjoint union is the sum of the degrees. -/
theorem degree_sum (Γ : Diagram V L) (Δ : Diagram W M) :
    degree (Γ.sum Δ) = degree Γ + degree Δ := by
  have := Γ.finite_vertices
  have := Γ.finite_legs
  have := Δ.finite_vertices
  have := Δ.finite_legs
  have h := two_mul_degree (Γ.sum Δ)
  rw [Nat.card_sum, Nat.card_sum] at h
  have hΓ := two_mul_degree Γ
  have hΔ := two_mul_degree Δ
  omega

/-- For the graph of an open Jacobi diagram the degree is that of the open diagram. -/
theorem degree_openDiagram (D : OpenDiagram V L) : degree D.toDiagram = D.degree := by
  simp only [degree, OpenDiagram.degree, Fintype.card_eq_nat_card]

/-- For a Jacobi diagram on a skeleton the degree is that of the library. -/
theorem degree_tangleDiagram {S : Type} (D : TangleDiagram S) : degree D.graph = D.degree := by
  simp only [degree, TangleDiagram.degree, Fintype.card_eq_nat_card]

/-- The graphs without closed component are the graphs of the open Jacobi diagrams. -/
theorem hasNoClosedComponent_iff (Γ : Diagram V L) :
    HasNoClosedComponent Γ ↔ ∃ D : OpenDiagram V L, D.toDiagram = Γ :=
  ⟨fun h => ⟨⟨Γ, h⟩, rfl⟩, by rintro ⟨D, rfl⟩; exact D.linked_leg⟩

/-- In a graph without closed component every vertex, trivalent or univalent, is joined to a
univalent one. -/
theorem HasNoClosedComponent.exists_linked {Γ : Diagram V L} (h : HasNoClosedComponent Γ)
    (a : V ⊕ L) : ∃ l : L, Γ.Linked a (Sum.inr l) := by
  rcases a with v | l
  · exact h v
  · exact ⟨l, Diagram.Linked.refl _ _⟩

/-- A connected graph has no closed component exactly when it has a univalent vertex. -/
theorem hasNoClosedComponent_iff_nonempty {Γ : Diagram V L} (hΓ : Γ.Connected) :
    HasNoClosedComponent Γ ↔ Nonempty L := by
  refine ⟨fun h => ?_, fun ⟨l⟩ v => ⟨l, hΓ.2 _ _⟩⟩
  obtain ⟨a⟩ := hΓ.1
  exact ⟨(HasNoClosedComponent.exists_linked h a).choose⟩

/-- The tripod has no closed component. -/
theorem hasNoClosedComponent_tripod : HasNoClosedComponent Diagram.tripod :=
  (hasNoClosedComponent_iff_nonempty Diagram.tripod_connected).mpr ⟨0⟩

/-- The theta graph is a closed component. -/
theorem not_hasNoClosedComponent_theta : ¬ HasNoClosedComponent Diagram.theta :=
  fun h => (h 0).choose.elim

/-- A disjoint union has no closed component exactly when this holds for both graphs. -/
theorem hasNoClosedComponent_sum (Γ : Diagram V L) (Δ : Diagram W M) :
    HasNoClosedComponent (Γ.sum Δ) ↔ HasNoClosedComponent Γ ∧ HasNoClosedComponent Δ :=
  Diagram.forall_exists_linked_sum_iff Γ Δ

/-- The tripod next to the theta graph has univalent vertices and a closed component. -/
theorem not_hasNoClosedComponent_tripod_sum_theta :
    ¬ HasNoClosedComponent (Diagram.tripod.sum Diagram.theta) :=
  fun h => not_hasNoClosedComponent_theta ((hasNoClosedComponent_sum _ _).mp h).2

/-- The Jacobi diagrams on a skeleton of the library have no closed component. -/
theorem hasNoClosedComponent_tangleDiagram {S : Type} (D : TangleDiagram S) :
    HasNoClosedComponent D.graph :=
  D.linked_leg

end Published2.JacobiDiagram.DegreeSanity
