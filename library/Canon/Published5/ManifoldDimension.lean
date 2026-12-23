import Canon.Published5.ManifoldSpectrum

/-!
# Closed manifolds of a large dimension

In a vector space `V` a closed manifold of the dimension of `V` is empty or all of `V`, and one of a
larger dimension is empty. So the first places of the sequences of spaces of manifolds are known.
-/

open Bundle Module Set Topology

namespace Published5.ManifoldSpace

variable {X F : Type} {E : X → Type} [∀ x, AddCommMonoid (E x)] [∀ x, Module ℝ (E x)]
  [TopologicalSpace (TotalSpace F E)] {d : ℕ}
  {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- A manifold of a dimension larger than that of the space around it is empty. -/
theorem eq_empty_of_lt (h : finrank ℝ V < d) (M : ManifoldSpace F E d V) : M = .empty := by
  refine eq_empty (eq_empty_of_forall_notMem fun x hx => ?_)
  obtain ⟨c, -, hc, -⟩ := M.manifold.2.2.2 x hx
  omega

/-- A closed manifold of the dimension of the space around it is empty or the whole space. -/
theorem eq_empty_or_eq_univ (h : finrank ℝ V ≤ d) (M : ManifoldSpace F E d V) :
    M.manifold.1 = ∅ ∨ M.manifold.1 = univ := by
  refine isClopen_iff.1 ⟨isClosed_of_closure_subset (by simpa using M.manifold.2.2.1), ?_⟩
  refine isOpen_iff_mem_nhds.2 fun x hx => ?_
  obtain ⟨c, f, hc, -, -, U, hU, hxU, hM⟩ := M.manifold.2.2.2 x hx
  obtain rfl : c = 0 := by omega
  filter_upwards [hU.mem_nhds hxU] with y hy
  exact (hM.ge ⟨Subsingleton.elim (f y) 0, hy⟩).1

end Published5.ManifoldSpace
