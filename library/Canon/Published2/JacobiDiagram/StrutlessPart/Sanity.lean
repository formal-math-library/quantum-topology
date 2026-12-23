import Canon.Jacobi.CompletedDiffOp.Sanity
import Canon.Published2.JacobiDiagram.Degree.Sanity
import Canon.Published2.JacobiDiagram.StrutlessPart

/-!
# Tests for the strutless open Jacobi diagrams of one degree

* The strutless part of degree `d` is the intersection of the span of the strutless diagrams with
  the part of degree `d`.
* The wheel with `n` spokes lies in the strutless part of degree `n`, and the theta graph in that of
  degree one.
* The strut has degree one and does not lie in the strutless part of degree one.
-/

namespace Published2.JacobiDiagram.StrutlessPartSanity

open Jacobi FullOpenSpace

variable {R : Type*} [CommRing R]

theorem legsOnVertices_iff {V L : Type*} (D : Diagram V L) : D.LegsOnVertices ↔ IsStrutless D := by
  refine forall_congr' fun l => ?_
  rcases h : D.pair (Sum.inr l) with p | l'
  · simp
  · simp

theorem degree_eq_iff {n m d : ℕ} (D : Diagram (Fin n) (Fin m)) : degree D = d ↔ n + m = 2 * d := by
  have := DegreeSanity.two_mul_degree D
  rw [Nat.card_fin, Nat.card_fin] at this
  omega

theorem strutlessPart_eq (d : ℕ) : strutlessPart R d = strutlessSpan R ⊓ degreePart R d := by
  refine le_antisymm (Submodule.span_le.2 ?_) fun x hx => ?_
  · rintro _ ⟨n, m, D, hD, hd, rfl⟩
    exact ⟨Submodule.subset_span ⟨n, m, D, (legsOnVertices_iff D).2 hD, rfl⟩,
      Submodule.subset_span ⟨n, m, D, (degree_eq_iff D).1 hd, rfl⟩⟩
  · have h : ∀ y ∈ strutlessSpan R, degreeTerm R d y ∈ strutlessPart R d := fun y hy => by
      induction hy using Submodule.span_induction with
      | mem y hy =>
        obtain ⟨n, m, D, hD, rfl⟩ := hy
        rw [degreeTerm, lift_of]
        split_ifs with h
        · exact Submodule.subset_span
            ⟨n, m, D, (legsOnVertices_iff D).1 hD, (degree_eq_iff D).2 h, rfl⟩
        · exact zero_mem _
      | zero => rw [map_zero]; exact zero_mem _
      | add y z _ _ hy hz => rw [map_add]; exact add_mem hy hz
      | smul r y _ hy => rw [map_smul]; exact Submodule.smul_mem _ r hy
    have hx' := h x hx.1
    rwa [CompletedDiffOpSanity.degreeTerm_eq_of_mem R hx.2, if_pos rfl] at hx'

/-- The wheel with `n` spokes is strutless and has degree `n`. -/
theorem wheel_mem (n : ℕ) : of R n n (wheelGraph n) ∈ strutlessPart R n :=
  Submodule.subset_span ⟨n, n, wheelGraph n,
    (legsOnVertices_iff _).1 (CompletedDiffOpSanity.legsOnVertices_wheelGraph n),
    (degree_eq_iff _).2 (two_mul n).symm, rfl⟩

/-- The theta graph, which has no legs, is strutless and has degree one. -/
theorem theta_mem : of R 2 0 OpenGraph.theta ∈ strutlessPart R 1 :=
  Submodule.subset_span ⟨2, 0, OpenGraph.theta, fun l => l.elim0, (degree_eq_iff _).2 rfl, rfl⟩

/-- The strut has degree one, but it is no combination of strutless diagrams. -/
theorem strut_mem_notMem [Nontrivial R] :
    of R 0 2 OpenGraph.strut ∈ degreePart R 1 ∧ of R 0 2 OpenGraph.strut ∉ strutlessPart R 1 := by
  refine ⟨Submodule.subset_span ⟨0, 2, OpenGraph.strut, rfl, rfl⟩, fun h => ?_⟩
  rw [strutlessPart_eq] at h
  have := CompletedDiffOpSanity.strutCoeff_eq_zero_of_mem_strutlessSpan R h.1 0
  rw [strutCoeff_of, if_pos ⟨rfl, rfl⟩] at this
  exact one_ne_zero this

end Published2.JacobiDiagram.StrutlessPartSanity
