/-
Tests for the empty graph and the ideal of the graphs of high degree.
-/
import Canon.Jacobi.Truncation.Sanity
import Canon.Published2.TrivalentGraphs

/-!
# Tests for the empty graph and the graphs of high degree

* The empty graph is the unit of the disjoint union, and it is not zero.
* The ideal `D_{>n}` consists of the linear combinations of graphs with more than `2 * n` vertices;
  it is the kernel of the map to the truncated algebra.
* The theta graph, of degree one, lies in `D_{>0}` and over the rationals not in `D_{>1}`.
-/

noncomputable section

namespace Published2.TrivalentGraphs.Sanity

open Jacobi Jacobi.Space

variable (R : Type*) [CommRing R]

/-- Property. The empty graph is the unit of the algebra of trivalent graphs. -/
theorem emptyGraph_eq_one : emptyGraph R = 1 :=
  (TruncationSanity.one_eq_of_nil R).symm

/-- Property. A graph next to the empty graph is that graph. -/
theorem emptyGraph_mul_cls {V : Type*} [Fintype V] (D : Diagram V Empty) :
    emptyGraph R * D.cls R = D.cls R := by
  rw [emptyGraph_eq_one, one_mul]

/-- Property. The empty graph is the class of the graph on any empty set of vertices. -/
theorem emptyGraph_eq_cls {V : Type*} [Fintype V] [IsEmpty V] (D : Diagram V Empty) :
    emptyGraph R = D.cls R := by
  have h : D.relabel (Equiv.equivOfIsEmpty V (Fin 0)) = Diagram.nil (Fin 0) Empty := by
    ext x
    rcases x with ⟨v, _⟩ | l
    · exact v.elim0
    · exact l.elim
  rw [emptyGraph, ← Diagram.cls_fin, ← h, Diagram.cls_relabel]

/-- Value. The empty graph is not zero. -/
theorem emptyGraph_ne_zero [Nontrivial R] : emptyGraph R ≠ 0 :=
  emptyGraph_eq_one R ▸ TruncationSanity.one_ne_zero_test R

/-- Value. The empty graph has degree zero, and so it is not the theta graph. -/
theorem emptyGraph_ne_theta [Nontrivial R] : emptyGraph R ≠ Diagram.theta.cls R := fun h =>
  emptyGraph_ne_zero R (TruncationSanity.degreePart_disjoint R (by decide)
    (h ▸ TruncationSanity.theta_mem R) (emptyGraph_eq_one R ▸ TruncationSanity.one_mem R))

/-- Property. The ideal `D_{>n}` is the linear span of the graphs of degree greater than `n`. -/
theorem mem_degreeIdeal_iff (n : ℕ) (x : Space R Empty) :
    x ∈ degreeIdeal R n ↔ x ∈ Submodule.span R
      {y | ∃ d, n < d ∧ ∃ D : Diagram (Fin (2 * d)) Empty, y = Space.of R (2 * d) D} := by
  have h : {y : Space R Empty | ∃ m, 2 * n < m ∧ ∃ D : Diagram (Fin m) Empty, y = Space.of R m D} =
      {y | ∃ d, n < d ∧ ∃ D : Diagram (Fin (2 * d)) Empty, y = Space.of R (2 * d) D} := by
    ext y
    constructor
    · rintro ⟨m, hm, D, rfl⟩
      rcases Nat.even_or_odd' m with ⟨d, rfl | rfl⟩
      · exact ⟨d, by omega, D, rfl⟩
      · exact ((TruncationSanity.isEmpty_diagram_of_odd ⟨d, rfl⟩).false D).elim
    · rintro ⟨d, hd, D, rfl⟩
      exact ⟨2 * d, by omega, D, rfl⟩
  rw [← h]
  exact TruncationSanity.mem_vertexGT_iff R (2 * n) x

/-- Property. The ideal `D_{>n}` consists of the elements that are zero in the truncated algebra
`A(∅; R)/D_{>n}`. -/
theorem mem_degreeIdeal_iff_mk (n : ℕ) (x : Space R Empty) :
    x ∈ degreeIdeal R n ↔ Truncated.mk R n x = 0 :=
  Ideal.Quotient.eq_zero_iff_mem.symm

/-- Property. The ideals become smaller when the degree grows. -/
theorem degreeIdeal_antitone : Antitone (degreeIdeal R) := fun m n hmn x hx => by
  rw [mem_degreeIdeal_iff] at hx ⊢
  refine Submodule.span_mono ?_ hx
  rintro y ⟨d, hd, D, rfl⟩
  exact ⟨d, hmn.trans_lt hd, D, rfl⟩

/-- Value. The theta graph, with two vertices, has degree greater than zero. -/
theorem theta_mem : Diagram.theta.cls R ∈ degreeIdeal R 0 :=
  (mem_degreeIdeal_iff_mk R 0 _).2 (TruncationSanity.mk_theta_eq_zero R)

/-- Value. The square of the theta graph has degree greater than one. -/
theorem theta_sq_mem : Diagram.theta.cls R * Diagram.theta.cls R ∈ degreeIdeal R 1 :=
  (mem_degreeIdeal_iff_mk R 1 _).2 (TruncationSanity.mk_theta_sq_eq_zero R)

/-- Non-example. Over the rationals the theta graph is no combination of graphs of degree greater
than one. -/
theorem theta_notMem : Diagram.theta.cls ℚ ∉ degreeIdeal ℚ 1 := fun h =>
  TruncationSanity.mk_theta_ne_zero ((mem_degreeIdeal_iff_mk ℚ 1 _).1 h)

/-- Non-example. The empty graph lies in none of the ideals. -/
theorem emptyGraph_notMem [Nontrivial R] (n : ℕ) : emptyGraph R ∉ degreeIdeal R n := fun h =>
  TruncationSanity.mk_one_ne_zero R n (emptyGraph_eq_one R ▸ (mem_degreeIdeal_iff_mk R n _).1 h)

end Published2.TrivalentGraphs.Sanity

end
